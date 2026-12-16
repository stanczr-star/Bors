import RARTOVBase

/-! Appendix C supplement for arXiv:2611.28278v1.
    Uses the existing analytic differentiation results; the strict square
    estimate is a new proof in the energy coordinate q = β ξ.
    Revision 2: addresses diagnostics from CI run #2. Candidate until CI succeeds. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
namespace RARTOV.AppendixC
open RARTOV.AppendixB
set_option maxHeartbeats 4000000

/-- The two density/pressure weights, with the common normalization and
    occupation factor omitted, in the energy variable. -/
def R (q : ℝ) : ℝ := (1 + q)^2 * sigma q
def Q (q : ℝ) : ℝ := sigma q^3 / 3

/-- Energy-coordinate version of (C.14). -/
theorem pressure_weight_deriv (q : ℝ) (hq : 0 < q) :
    HasDerivAt (fun t => (1+t)*Q t) (R q + Q q) q := by
  have hd := ((hasDerivAt_id q).const_add 1).mul
    (((hasDerivAt_sigma q hq).pow 3).div_const 3)
  convert hd using 1 <;> try rfl
  simp only [R, Q, id_eq, Pi.pow_apply]
  field_simp [ne_of_gt (sigma_pos q hq)] <;> ring

/-- Energy-coordinate version of (C.15). -/
theorem density_weight_deriv (q : ℝ) (hq : 0 < q) :
    HasDerivAt (fun t => (1+t)*R t) (3*R q + R q^2/(3*Q q)) q := by
  have hd := (((hasDerivAt_id q).const_add 1).pow 3).mul
    (hasDerivAt_sigma q hq)
  have he : (fun t => (1+t)*R t) = (fun t : ℝ => (1+t)^3*sigma t) := by
    funext t; unfold R; ring
  rw [he]
  convert hd using 1 <;> try rfl
  simp only [R, Q, id_eq, Pi.pow_apply]
  field_simp [ne_of_gt (sigma_pos q hq)] <;> ring

/-- Strict variance estimate: the weight ratio cannot be constant on the
    occupied interval. We use a continuous lower bound for the singular
    square, so strictness does not depend on equality cases of Cauchy–Schwarz. -/
theorem variance_certificate (κ χ u : ℝ) (hκ : 0 < κ) (hχ : 0 ≤ χ)
    (hu : 0 < u) (hδ : 0 < 1-κ*u) :
    let A := momentA κ χ u
    let B := momentB κ χ u
    let C := momentC κ χ u
    let V := ∫ q in (0:ℝ)..cutoff κ u,
      (energyOccupation κ χ u q / sigma q) * (1-(B/A)*sigma q^2)^2
    0 < V ∧ A*V = A*C-B^2 := by
  dsimp only
  let L := cutoff κ u
  let F := energyOccupation κ χ u
  let A := momentA κ χ u
  let B := momentB κ χ u
  let C := momentC κ χ u
  let t := B / A
  have hL : 0 < L := cutoff_pos κ u hκ hu hδ
  have hA : 0 < A := momentA_pos κ χ u hκ hχ hu hδ
  have hB : 0 < B := momentB_pos κ χ u hκ hχ hu hδ
  have ht : 0 < t := div_pos hB hA
  have hF : Continuous F := continuous_energyOccupation κ χ u (ne_of_gt hκ) hχ
  let p : ℝ → ℝ := fun q => (1-t*sigma q^2)^2
  have hp : Continuous p :=
    (continuous_const.sub (continuous_const.mul (continuous_sigma.pow 2))).pow 2
  let v : ℝ → ℝ := fun q => (F q / sigma q) * p q
  let low : ℝ → ℝ := fun q => F q * p q / (L+1)
  have hv : IntervalIntegrable v volume 0 L := by
    exact (intervalIntegrable_momentC κ χ u hκ hχ hu hδ).mul_continuousOn hp.continuousOn
  have hlow : Continuous low := (hF.mul hp).div_const _
  have hlowpos : 0 < ∫ q in (0:ℝ)..L, low q := by
    apply intervalIntegral.integral_pos hL hlow.continuousOn
    · intro q hq
      exact div_nonneg (mul_nonneg (energyOccupation_nonneg κ χ u q hκ hχ hδ hq.2) (sq_nonneg _)) (by linarith)
    · let q₁ : ℝ := L/3
      let q₂ : ℝ := 2*L/3
      have hq₁ : q₁ ∈ Ioo (0:ℝ) L := by dsimp [q₁]; constructor <;> linarith
      have hq₂ : q₂ ∈ Ioo (0:ℝ) L := by dsimp [q₂]; constructor <;> linarith
      have hn : 1-t*sigma q₁^2 ≠ 0 ∨ 1-t*sigma q₂^2 ≠ 0 := by
        by_contra hn
        push_neg at hn
        have hs₁ := sigma_sq q₁ hq₁.1.le
        have hs₂ := sigma_sq q₂ hq₂.1.le
        have hdiff : 0 < sigma q₂^2 - sigma q₁^2 := by
          rw [hs₁, hs₂]
          dsimp [q₁, q₂]
          nlinarith [sq_nonneg L]
        have hmul := mul_pos ht hdiff
        nlinarith [hn.1, hn.2]
      rcases hn with h | h
      · exact ⟨q₁, ⟨hq₁.1.le, hq₁.2.le⟩, div_pos (mul_pos (energyOccupation_pos κ χ u q₁ hκ hχ hδ hq₁.2) (sq_pos_of_ne_zero h)) (by linarith only [hL])⟩
      · exact ⟨q₂, ⟨hq₂.1.le, hq₂.2.le⟩, div_pos (mul_pos (energyOccupation_pos κ χ u q₂ hκ hχ hδ hq₂.2) (sq_pos_of_ne_zero h)) (by linarith only [hL])⟩
  have hle : (∫ q in (0:ℝ)..L, low q) ≤ ∫ q in (0:ℝ)..L, v q := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hL.le
      (hlow.intervalIntegrable (μ := volume) 0 L) hv
    intro q hq
    have hq0 : 0 < q := hq.1
    have hqL : q < L := hq.2
    have hs := sigma_pos q hq0
    have hsle : sigma q ≤ L+1 := by
      have hs2 := sigma_sq q hq.1.le
      have hh : q*(q+2) ≤ L*(L+2) := by
        have hp : 0 ≤ L+q+2 := by linarith only [hL, hq0]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hqL.le) hp]
      by_contra hn
      have hgt : L+1 < sigma q := lt_of_not_ge hn
      have hsum : 0 < sigma q + (L+1) := by linarith only [hs,hL]
      have hprod := mul_pos (sub_pos.mpr hgt) hsum
      nlinarith only [hprod, hs2, hh, hL]
    have hfq : 0 ≤ F q := energyOccupation_nonneg κ χ u q hκ hχ hδ hq.2.le
    change F q * p q / (L+1) ≤ F q / sigma q * p q
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (mul_nonneg hfq (sq_nonneg _)) hs hsle
  have hpos : 0 < ∫ q in (0:ℝ)..L, v q := lt_of_lt_of_le hlowpos hle
  refine ⟨hpos, ?_⟩
  have hiA : IntervalIntegrable (fun q => F q * sigma q ^ 3) volume 0 L :=
    (hF.mul (continuous_sigma.pow 3)).intervalIntegrable (μ := volume) 0 L
  have hiB : IntervalIntegrable (fun q => F q * sigma q) volume 0 L :=
    (hF.mul continuous_sigma).intervalIntegrable (μ := volume) 0 L
  have hiC : IntervalIntegrable (fun q => F q / sigma q) volume 0 L :=
    intervalIntegrable_momentC κ χ u hκ hχ hu hδ
  have hiBt : IntervalIntegrable (fun q => (-2*t)*(F q*sigma q)) volume 0 L :=
    hiB.const_mul (-2*t)
  have hiAt : IntervalIntegrable (fun q => t^2*(F q*sigma q^3)) volume 0 L :=
    hiA.const_mul (t^2)
  have hiCB : IntervalIntegrable (fun q => F q / sigma q + (-2*t)*(F q*sigma q)) volume 0 L :=
    hiC.add hiBt
  have he : (∫ q in (0:ℝ)..L, v q) =
      ∫ q in (0:ℝ)..L, F q / sigma q + (-2*t)*(F q*sigma q) + t^2*(F q*sigma q^3) := by
    apply intervalIntegral.integral_congr_ae
    exact Filter.Eventually.of_forall (fun q hq => by
      rw [uIoc_of_le hL.le] at hq
      dsimp [v,p]
      field_simp [ne_of_gt (sigma_pos q hq.1)] <;> ring)
  change A*(∫ q in (0:ℝ)..L, v q) = A*C-B^2
  rw [he]
  rw [intervalIntegral.integral_add hiCB hiAt]
  rw [intervalIntegral.integral_add hiC hiBt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  change A*(C+(-2*t)*B+t^2*A) = A*C-B^2
  have htA : t*A = B := by dsimp [t]; field_simp [ne_of_gt hA]
  calc
    _ = A*C-2*(t*A)*B+(t*A)^2 := by ring
    _ = A*C-B^2 := by rw [htA]; ring

theorem strict_moment_CS (κ χ u : ℝ) (hκ : 0 < κ) (hχ : 0 ≤ χ)
    (hu : 0 < u) (hδ : 0 < 1-κ*u) :
    momentB κ χ u ^ 2 < momentA κ χ u * momentC κ χ u := by
  have h := variance_certificate κ χ u hκ hχ hu hδ
  dsimp only at h
  have hh := mul_pos (momentA_pos κ χ u hκ hχ hu hδ) h.1
  rw [h.2] at hh
  exact sub_pos.mp hh

/-- Fluid form (C.9), with H derivatives defined by the proved Jacobian
    dH/du=β. Uses existing differentiation lemmas and the new strict square. -/
theorem fluid_lemma (κ χ u mf c hp : ℝ)
    (hκ : 0 < κ) (hχ : 0 ≤ χ) (hu : 0 < u) (hδ : 0 < 1-κ*u)
    (hmf : 0 < mf) (hc : 0 < c) (hhp : 0 < hp) :
    let ρ := densityEnergy κ χ u mf c hp
    let P := pressureMass κ χ u mf c hp
    let ρH := deriv (fun v => densityEnergy κ χ v mf c hp) u / beta κ u
    let PH := deriv (fun v => pressureMass κ χ v mf c hp) u / beta κ u
    0 < 3*P ∧ 3*P < ρ ∧ PH = ρ+P ∧ ρ^2 < 3*P*(ρH-3*ρ) := by
  dsimp only
  rw [(hasDerivAt_densityEnergy κ χ u mf c hp hκ hχ hu hδ).deriv,
      (hasDerivAt_pressureMass κ χ u mf c hp hκ hχ hu hδ).deriv]
  have hK := kineticConstant_pos mf c hp hmf hc hhp
  have hA := momentA_pos κ χ u hκ hχ hu hδ
  have hB := momentB_pos κ χ u hκ hχ hu hδ
  have hb : 0 < beta κ u := div_pos hκ hδ
  have hCS := strict_moment_CS κ χ u hκ hχ hu hδ
  unfold densityEnergy pressureMass
  have h1 : kineticConstant mf c hp * beta κ u * (4*momentA κ χ u/3+momentB κ χ u) / beta κ u =
      kineticConstant mf c hp * (4*momentA κ χ u/3+momentB κ χ u) := by field_simp [ne_of_gt hb]
  have h2 : kineticConstant mf c hp * beta κ u * (4*momentA κ χ u+5*momentB κ χ u+momentC κ χ u) / beta κ u =
      kineticConstant mf c hp * (4*momentA κ χ u+5*momentB κ χ u+momentC κ χ u) := by field_simp [ne_of_gt hb]
  rw [h1,h2]
  refine ⟨by positivity, ?_, by ring, ?_⟩
  · nlinarith [mul_pos hK hB]
  · apply sub_pos.mp
    have hh := mul_pos (sq_pos_of_pos hK) (sub_pos.mpr hCS)
    convert hh using 1 <;> ring

/-- Exact fluid excess (C.17), expressed after q=βξ. The integral is
    the original square with the common normalization factored out. -/
theorem fluid_excess_square (κ χ u mf c hp : ℝ)
    (hκ : 0 < κ) (hχ : 0 ≤ χ) (hu : 0 < u) (hδ : 0 < 1-κ*u)
    (hmf : 0 < mf) (hc : 0 < c) (hhp : 0 < hp) :
    let ρ := densityEnergy κ χ u mf c hp
    let P := pressureMass κ χ u mf c hp
    let D := deriv (fun v => densityEnergy κ χ v mf c hp) u / beta κ u
    D-3*ρ-ρ^2/(3*P) = kineticConstant mf c hp *
      (∫ q in (0:ℝ)..cutoff κ u, (energyOccupation κ χ u q / sigma q) *
        (1-(momentB κ χ u / momentA κ χ u)*sigma q^2)^2) := by
  dsimp only
  rw [(hasDerivAt_densityEnergy κ χ u mf c hp hκ hχ hu hδ).deriv]
  have hK := kineticConstant_pos mf c hp hmf hc hhp
  have hA := momentA_pos κ χ u hκ hχ hu hδ
  have hb : 0 < beta κ u := div_pos hκ hδ
  have hV := (variance_certificate κ χ u hκ hχ hu hδ).2
  dsimp only at hV
  have hV' : (∫ q in (0:ℝ)..cutoff κ u, (energyOccupation κ χ u q / sigma q) *
      (1-(momentB κ χ u / momentA κ χ u)*sigma q^2)^2) =
      (momentA κ χ u * momentC κ χ u - momentB κ χ u ^ 2) / momentA κ χ u := by
    apply (eq_div_iff (ne_of_gt hA)).2
    rw [mul_comm]
    exact hV
  rw [hV']
  unfold densityEnergy pressureMass
  field_simp [ne_of_gt hK, ne_of_gt hA, ne_of_gt hb] <;> ring

/-- Algebraic consequences (C.19)–(C.20), usable without kinetic moments. -/
theorem fluid_slope (ρ P D : ℝ) (hP : 0 < P) (hρ : 3*P < ρ)
    (hD : ρ^2 < 3*P*(D-3*ρ)) :
    let w := P/ρ
    let a := (ρ+P)/D
    0 < w ∧ w < 1/3 ∧ 0 < a ∧ a < 3*w*(1+w)/(1+9*w) ∧
      3*w*(1+w)/(1+9*w) < 1/3 := by
  dsimp only
  have hr : 0 < ρ := by linarith
  have hprod : 0 < 3*P*(D-3*ρ) := lt_of_le_of_lt (sq_nonneg ρ) hD
  have hdiff : 0 < D-3*ρ := (mul_pos_iff_of_pos_left (show 0 < 3*P by positivity)).mp hprod
  have hd : 0 < D := by linarith
  have hw : 0 < P/ρ := div_pos hP hr
  have hw1 : P/ρ < 1/3 := by rw [div_lt_iff₀ hr]; linarith
  have hden : 0 < ρ*(ρ+9*P) := by positivity
  have he : 3*(P/ρ)*(1+P/ρ)/(1+9*(P/ρ)) = 3*P*(ρ+P)/(ρ*(ρ+9*P)) := by
    field_simp [ne_of_gt hr, ne_of_gt (show 0 < ρ+9*P by positivity),
      ne_of_gt (show 0 < 1+9*(P/ρ) by positivity)] <;> ring
  refine ⟨hw, hw1, div_pos (add_pos hr hP) hd, ?_, ?_⟩
  · rw [he, div_lt_div_iff₀ hd hden]
    have hx : 0 < 3*P*D - ρ*(ρ+9*P) := by
      apply sub_pos.mpr
      nlinarith only [hD]
    apply sub_pos.mp
    have hp := mul_pos (add_pos hr hP) hx
    convert hp using 1 <;> ring
  · rw [div_lt_iff₀ (show 0 < 1+9*(P/ρ) by positivity)]
    have hp := mul_pos (sub_pos.mpr hw1) (show 0 < 1/3 + P/ρ by positivity)
    nlinarith only [hp]

/-- Inverse enthalpy coordinate, so derivatives can also be expressed as
    actual derivatives of functions of H rather than just a quotient. -/
def uOfH (κ H : ℝ) : ℝ := (1 - Real.exp (-H))/κ

theorem hasDerivAt_uOfH (κ H : ℝ) :
    HasDerivAt (uOfH κ) (Real.exp (-H)/κ) H := by
  have h := (Real.hasDerivAt_exp (-H)).comp H (hasDerivAt_id H).neg
  convert ((hasDerivAt_const H (1:ℝ)).sub h).div_const κ using 1
  all_goals first
    | rfl
    | (funext x; simp [uOfH, Function.comp_def, div_eq_mul_inv] <;> ring)
    | (simp [uOfH, Function.comp_def, div_eq_mul_inv] <;> ring)

theorem uOfH_physical (κ H : ℝ) (hκ : 0 < κ) (hH : 0 < H) :
    0 < uOfH κ H ∧ 0 < 1-κ*uOfH κ H := by
  have he : 1-κ*uOfH κ H = Real.exp (-H) := by
    unfold uOfH; field_simp [ne_of_gt hκ] <;> ring
  exact ⟨div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))) hκ,
    by rw [he]; exact Real.exp_pos _⟩

theorem uOfH_jacobian (κ H : ℝ) (hκ : 0 < κ) :
    Real.exp (-H)/κ = 1/beta κ (uOfH κ H) := by
  have he : 1-κ*uOfH κ H = Real.exp (-H) := by
    unfold uOfH; field_simp [ne_of_gt hκ] <;> ring
  unfold beta
  rw [he]
  field_simp [ne_of_gt hκ, ne_of_gt (Real.exp_pos (-H))]

/-- Actual enthalpy-parametrized pressure derivative, equation (C.16). -/
theorem pressure_H_derivative (κ χ H mf c hp : ℝ) (hκ : 0 < κ)
    (hχ : 0 ≤ χ) (hH : 0 < H) :
    HasDerivAt (fun h => pressureMass κ χ (uOfH κ h) mf c hp)
      (densityEnergy κ χ (uOfH κ H) mf c hp + pressureMass κ χ (uOfH κ H) mf c hp) H := by
  have hu := uOfH_physical κ H hκ hH
  have hp := hasDerivAt_pressureMass κ χ (uOfH κ H) mf c hp hκ hχ hu.1 hu.2
  have hd := hp.comp H (hasDerivAt_uOfH κ H)
  have hb : 0 < beta κ (uOfH κ H) := div_pos hκ hu.2
  convert hd using 1 <;> try rfl
  rw [uOfH_jacobian κ H hκ]
  unfold densityEnergy pressureMass
  field_simp [ne_of_gt hb] <;> ring

/-- The actual density derivative in the inverse enthalpy coordinate. -/
theorem density_H_derivative (κ χ H mf c hp : ℝ) (hκ : 0 < κ)
    (hχ : 0 ≤ χ) (hH : 0 < H) :
    HasDerivAt (fun h => densityEnergy κ χ (uOfH κ h) mf c hp)
      (kineticConstant mf c hp * (4*momentA κ χ (uOfH κ H) +
        5*momentB κ χ (uOfH κ H) + momentC κ χ (uOfH κ H))) H := by
  have hu := uOfH_physical κ H hκ hH
  have hp := hasDerivAt_densityEnergy κ χ (uOfH κ H) mf c hp hκ hχ hu.1 hu.2
  have hd := hp.comp H (hasDerivAt_uOfH κ H)
  have hb : 0 < beta κ (uOfH κ H) := div_pos hκ hu.2
  convert hd using 1 <;> try rfl
  rw [uOfH_jacobian κ H hκ]
  field_simp [ne_of_gt hb] <;> ring

end RARTOV.AppendixC

#print axioms RARTOV.AppendixC.pressure_weight_deriv
#print axioms RARTOV.AppendixC.density_weight_deriv
#print axioms RARTOV.AppendixC.strict_moment_CS
#print axioms RARTOV.AppendixC.fluid_lemma
#print axioms RARTOV.AppendixC.fluid_slope

#print axioms RARTOV.AppendixC.pressure_H_derivative

#print axioms RARTOV.AppendixC.variance_certificate
#print axioms RARTOV.AppendixC.density_H_derivative

#print axioms RARTOV.AppendixC.fluid_excess_square
#print axioms RARTOV.AppendixB.hasDerivAt_densityEnergy
#print axioms RARTOV.AppendixB.hasDerivAt_pressureMass
#print axioms RARTOV.AppendixB.kinetic_EOS_field_domination
