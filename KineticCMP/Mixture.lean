import KineticCMP.Filled

/-!
# The strict filled-ball bound for the RAR integrals

The measure with density -∂q f gives the layers of the occupation.
Instead of differentiating the inverse moment curve, take a supporting
line of the concave function I at the desired squared speed v. The
resulting gap dominates d T(q) (speed(q) - v)², with d > 0.
-/
noncomputable section
open RARTOV.AppendixB Set MeasureTheory
open scoped Interval Topology

namespace KineticCMP.Sharp

variable {κ χ u v : ℝ}

private def layer (κ χ u q : ℝ) : ℝ := -occupationQDeriv κ χ u q

private theorem layer_cont (hχ : 0 ≤ χ) : Continuous (layer κ χ u) :=
  (continuous_occupationQDeriv κ χ u hχ).neg

private theorem layer_pos (hκ : 0 < κ) (hχ : 0 ≤ χ) (hu : u ∈ kineticDomain κ)
    (q : ℝ) : 0 < layer κ χ u q := by
  have hd : 0 < 1 / κ - u :=
    sub_pos.mpr ((lt_div_iff₀ hκ).mpr (by linarith [hu.2]))
  unfold layer occupationQDeriv occupationSlope
  rw [neg_mul, neg_neg]
  positivity

private theorem layers (hκ : 0 < κ) (hχ : 0 ≤ χ) (hu : u ∈ kineticDomain κ)
    {g g' : ℝ → ℝ} (gc : Continuous g) (gz : g 0 = 0)
    (gd : ∀ q : ℝ, 0 < q → HasDerivAt g (g' q) q)
    (gi : IntervalIntegrable g' volume 0 (cutoff κ u)) :
    (∫ q in (0:ℝ)..cutoff κ u, layer κ χ u q * g q) =
      ∫ q in (0:ℝ)..cutoff κ u, energyOccupation κ χ u q * g' q := by
  have hc := cutoff_pos κ u hκ hu.1 hu.2
  have hf := continuous_energyOccupation κ χ u hκ.ne' hχ
  have hp := continuous_occupationQDeriv κ χ u hχ
  have he := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    hf.continuousOn gc.continuousOn
    (fun q _ => hasDerivAt_energyOccupation_q κ χ u q hκ.ne' hχ)
    (fun q hq => gd q (by rw [min_eq_left hc.le] at hq; exact hq.1))
    (hp.intervalIntegrable (μ := volume) 0 (cutoff κ u)) gi
  change (∫ q in (0:ℝ)..cutoff κ u,
    occupationQDeriv κ χ u q * g q + energyOccupation κ χ u q * g' q) = _ at he
  have ip : IntervalIntegrable (fun q => occupationQDeriv κ χ u q * g q) volume 0 (cutoff κ u) :=
    (hp.mul gc).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ip
    (gi.continuousOn_mul hf.continuousOn), gz, energyOccupation_at_cutoff κ χ u
    hκ.ne' hu.2.ne', zero_mul, mul_zero, sub_zero] at he
  simp only [layer, neg_mul, intervalIntegral.integral_neg]
  linarith only [he]

private theorem layer_moments (hκ : 0 < κ) (hχ : 0 ≤ χ) (hu : u ∈ kineticDomain κ) :
    let A := momentA κ χ u
    let B := momentB κ χ u
    let C := momentC κ χ u
    let b := cutoff κ u
    let f := layer κ χ u
    (∫ q in (0:ℝ)..b, f q * S q) = 4*A+3*B ∧
    (∫ q in (0:ℝ)..b, f q * T q) = 4*A+5*B+C ∧
    (∫ q in (0:ℝ)..b, f q * D q) = A+B := by
  dsimp only
  have hL := cutoff_pos κ u hκ hu.1 hu.2
  have hf := continuous_energyOccupation κ χ u hκ.ne' hχ
  have ia : IntervalIntegrable (fun q => sigma q ^ 3) volume 0 (cutoff κ u) :=
    (continuous_sigma.pow 3).intervalIntegrable _ _
  have ib := continuous_sigma.intervalIntegrable (μ := volume) 0 (cutoff κ u)
  have ic := intervalIntegrable_inv_sigma (cutoff κ u) hL.le
  have ia' := ia.continuousOn_mul hf.continuousOn
  have ib' := ib.continuousOn_mul hf.continuousOn
  have ic' := intervalIntegrable_momentC κ χ u hκ hχ hu.1 hu.2
  have hs : (∫ q in (0:ℝ)..cutoff κ u, layer κ χ u q * S q) =
      4*momentA κ χ u + 3*momentB κ χ u := by
    rw [layers hκ hχ hu S_cont (by simp [S, transportWeight, sigma])
      hasDerivAt_transportWeight_three ((ia.const_mul 4).add (ib.const_mul 3))]
    have he : (fun q => energyOccupation κ χ u q * (4*sigma q^3 + 3*sigma q)) =
        fun q => 4*(energyOccupation κ χ u q * sigma q^3) +
          3*(energyOccupation κ χ u q * sigma q) := by funext q; ring
    rw [he, intervalIntegral.integral_add (ia'.const_mul 4) (ib'.const_mul 3),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  refine ⟨hs, ?_, ?_⟩
  · have hl : Continuous (layer κ χ u) := layer_cont hχ
    have hex : (fun q => layer κ χ u q * T q) = fun q =>
        layer κ χ u q * S q + layer κ χ u q * transportWeight 1 q := by
      funext q; unfold T; ring
    have is : IntervalIntegrable (fun q => layer κ χ u q * S q) volume 0 (cutoff κ u) :=
      (hl.mul S_cont).intervalIntegrable _ _
    have iw : IntervalIntegrable (fun q => layer κ χ u q * transportWeight 1 q) volume 0 (cutoff κ u) :=
      (hl.mul (continuous_transportWeight 1)).intervalIntegrable _ _
    rw [hex, intervalIntegral.integral_add is iw, hs,
      layers hκ hχ hu (continuous_transportWeight 1) (by simp [transportWeight, sigma])
        hasDerivAt_transportWeight_one ((ib.const_mul 2).add ic)]
    have he : (fun q => energyOccupation κ χ u q * (2*sigma q + 1/sigma q)) =
        fun q => 2*(energyOccupation κ χ u q * sigma q) +
          energyOccupation κ χ u q / sigma q := by funext q; simp only [div_eq_mul_inv]; ring
    rw [he, intervalIntegral.integral_add (ib'.const_mul 2) ic',
      intervalIntegral.integral_const_mul]
    unfold momentB momentC; ring
  · rw [layers hκ hχ hu D_cont (by simp [D]) (fun q _ => D_deriv q) (ia.add ib)]
    simp only [mul_add]
    exact intervalIntegral.integral_add ia' ib'

private def gap (v d q : ℝ) := d*v^2*T q + (I v-d*v)*S q - D q

private theorem gap_lower {d q : ℝ} (hq : 0 < q)
    (ht : ∀ z ∈ Icc (0:ℝ) 1, I z ≤ I v - d*(z-v)) :
    d * T q * (speed q - v)^2 ≤ gap v d q := by
  have h := mul_le_mul_of_nonneg_left (ht _ (Ioo_subset_Icc_self (speed_mem hq))) (S_pos hq).le
  unfold gap
  rw [D_eq_SI hq, S_eq_speed_T hq.le]
  rw [S_eq_speed_T hq.le] at h
  linarith only [h]

private theorem gap_integral {d : ℝ}
    (hκ : 0 < κ) (hχ : 0 ≤ χ) (hu : u ∈ kineticDomain κ)
    (hd : 0 < d) (ht : ∀ z ∈ Icc (0:ℝ) 1, I z ≤ I v - d*(z-v)) :
    0 < d*v^2*(4*momentA κ χ u + 5*momentB κ χ u + momentC κ χ u) +
        (I v-d*v)*(4*momentA κ χ u + 3*momentB κ χ u) - (momentA κ χ u + momentB κ χ u) := by
  let L := cutoff κ u
  have hp : 0 < L := cutoff_pos κ u hκ hu.1 hu.2
  have hc : Continuous (layer κ χ u) := layer_cont hχ
  have hg : Continuous (gap v d) :=
    ((continuous_const.mul T_cont).add (continuous_const.mul S_cont)).sub D_cont
  have hi : 0 < ∫ q in (0:ℝ)..L, layer κ χ u q * gap v d q := by
    apply intervalIntegral.integral_pos hp (hc.mul hg).continuousOn
    · intro q hq
      apply mul_nonneg (layer_pos hκ hχ hu q).le
      have h := hq.1
      exact le_trans (mul_nonneg (mul_pos hd (T_pos h)).le (sq_nonneg _)) (gap_lower h ht)
    · have hq : ∃ q ∈ Ioc (0:ℝ) L, speed q ≠ v := by
        by_cases he : speed L = v
        · have hh : 0 < L/2 := by linarith
          refine ⟨L/2, ⟨hh, by linarith⟩, ?_⟩
          rw [← he]
          exact (speed_strictMono (show L/2 ∈ Ici (0:ℝ) from hh.le) hp.le (by linarith)).ne
        · exact ⟨L, ⟨hp, le_rfl⟩, he⟩
      obtain ⟨q,hq,hn⟩ := hq
      exact ⟨q, ⟨hq.1.le, hq.2⟩, mul_pos (layer_pos hκ hχ hu q)
        (lt_of_lt_of_le (mul_pos (mul_pos hd (T_pos hq.1))
          (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))) (gap_lower hq.1 ht))⟩
  obtain ⟨hs,hT,hD⟩ := layer_moments hκ hχ hu
  have he : (fun q => layer κ χ u q * gap v d q) = fun q =>
      d*v^2*(layer κ χ u q*T q) + (I v-d*v)*(layer κ χ u q*S q) -
        layer κ χ u q*D q := by funext q; unfold gap; ring
  have il (f : ℝ → ℝ) (cf : Continuous f) :
      IntervalIntegrable (fun q => layer κ χ u q * f q) volume 0 L :=
    (hc.mul cf).intervalIntegrable _ _
  have it := (il T T_cont).const_mul (d*v^2)
  have is := (il S S_cont).const_mul (I v-d*v)
  have iadd : IntervalIntegrable (fun q =>
      d*v^2*(layer κ χ u q*T q) + (I v-d*v)*(layer κ χ u q*S q)) volume 0 L := it.add is
  rw [he, intervalIntegral.integral_sub iadd (il D D_cont),
    intervalIntegral.integral_add it is, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hi
  unfold L at hi
  rwa [hT, hs, hD] at hi

/-- The strict upper bound concerns the exact kinetic integrals. -/
theorem slope_lt_ball (hκ : 0 < κ) (hχ : 0 ≤ χ) (hu : u ∈ kineticDomain κ)
    (hv : v ∈ Ioo (0:ℝ) 1) (hw : Q v = 3 + 3 * kineticW κ χ u) :
    kineticSlope κ χ u < v/3 := by
  have hA := momentA_pos κ χ u hκ hχ hu.1 hu.2
  have hB := momentB_pos κ χ u hκ hχ hu.1 hu.2
  have hC := momentC_nonneg κ χ u hκ hχ hu.1 hu.2
  have hI := I_pos (Ioo_subset_Icc_self hv)
  have hm : I v * (4*momentA κ χ u + 3*momentB κ χ u) =
      momentA κ χ u + momentB κ χ u := by
    unfold Q kineticW at hw
    field_simp at hw
    linarith only [hw]
  obtain ⟨d,hd,ht⟩ := I_tangent hv
  have hg := gap_integral hκ hχ hu hd ht
  have hs : 0 < v * (4*momentA κ χ u + 5*momentB κ χ u + momentC κ χ u) -
      (4*momentA κ χ u + 3*momentB κ χ u) := by
    apply pos_of_mul_pos_right _ (mul_pos hd hv.1).le
    linarith only [hg,hm]
  unfold kineticSlope
  rw [div_lt_iff₀ (by positivity)]
  linarith only [hs]

end KineticCMP.Sharp
