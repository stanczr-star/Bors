import KineticCMP.Radial

/-!
# Finite extent of the positive RAR branch

A dyadic mean-value estimate gives the lower bound on the cutoff in
Section 7 up to a constant. The strict density wedge then replaces the
integration of a differential inequality for the reciprocal mass.
-/

noncomputable section
namespace KineticCMP.RAR
open Set Filter RARTOV RARTOV.AppendixB
open scoped Topology
set_option maxHeartbeats 1000000

variable {κ χ mf G c hp R : ℝ} {m u : ℝ → ℝ}

/-- The exact kinetic density has a positive lower power bound throughout
the range allowed by the given central cutoff. -/
theorem density_power_lower {v₀ : ℝ} (hκ : 0 < κ) (hχ : 0 ≤ χ) (hmf : 0 < mf)
    (hc : 0 < c) (hhp : 0 < hp) (h₀ : v₀ ∈ kineticDomain κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v ∈ Ioc 0 v₀,
      C * v ^ (5/2 : ℝ) ≤ densityEnergy κ χ v mf c hp := by
  let f := fun v : ℝ => densityEnergy κ χ v mf c hp / v ^ (5/2 : ℝ)
  let A := rho0 κ χ mf c hp / 2
  have ha := rho0_pos κ χ mf c hp hκ hχ hmf hc hhp
  have hlim : ∀ᶠ v in 𝓝[>] (0:ℝ), A < f v :=
    (tendsto_densityEnergy_low κ χ mf c hp hκ hχ hhp.ne').eventually
      (lt_mem_nhds (half_lt_self ha))
  obtain ⟨ε, hε, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hlim
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min (show 0 < ε from hε) h₀.1)
  have he := (lt_min_iff.mp hδ').1
  have hv := (lt_min_iff.mp hδ').2
  have hdom : ∀ v ∈ Icc δ v₀, v ∈ kineticDomain κ := by
    intro v h
    exact ⟨hδ.trans_le h.1, h₀.2.trans_le (sub_le_sub_left
      (mul_le_mul_of_nonneg_left h.2 hκ.le) _)⟩
  have hc' : ContinuousOn f (Icc δ v₀) := by
    intro v h
    have d := hdom v h
    exact ((hasDerivAt_densityEnergy κ χ v mf c hp hκ hχ d.1 d.2).continuousAt.div
      (Real.continuousAt_rpow_const v (5/2) (Or.inl d.1.ne'))
      (Real.rpow_pos_of_pos d.1 _).ne').continuousWithinAt
  obtain ⟨z, hz, hzmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hv.le) hc'
  have hz0 : 0 < f z := div_pos
    (densityEnergy_pos κ χ z mf c hp hκ hχ (hdom z hz) hmf hc hhp)
    (Real.rpow_pos_of_pos (hdom z hz).1 _)
  refine ⟨min A (f z), lt_min (half_pos ha) hz0, ?_⟩
  intro v h
  apply (le_div_iff₀ (Real.rpow_pos_of_pos h.1 (5/2))).mp
  rcases lt_or_ge v δ with hlt | hge
  · exact (min_le_left _ _).trans (show A < f v from hsmall ⟨h.1, hlt.trans he⟩).le
  · exact (min_le_right _ _).trans (hzmin ⟨hge, h.2⟩)

namespace Branch

variable (p : Branch κ χ mf G c hp R m u)
include p

theorem mass_strictMono : StrictMonoOn m (Ioo 0 R) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact fun r hr => (p.dm r hr).continuousAt.continuousWithinAt
  intro r hr
  have h : r ∈ Ioo 0 R := interior_subset hr
  rw [(p.dm r h).deriv]
  have hd := densityEnergy_pos κ χ _ mf c hp p.hκ p.hχ (p.hu r h) p.hmf p.hc p.hhp
  have := h.1
  positivity

/-- Apply the mean value theorem between r and 2r. The TOV force there
is at least G m(r) / (4 c² r² β(u(0))). -/
theorem mass_upper {r : ℝ} (hr : 0 < r) (h2 : 2*r < R) :
    m r < (4*c^2*beta κ (u 0)/G) * r * u r := by
  have hh : r < 2*r := by linarith
  have hr' : r ∈ Ioo 0 R := ⟨hr, hh.trans h2⟩
  have sub : Icc r (2*r) ⊆ Ioo 0 R := fun t ht =>
    ⟨hr.trans_le ht.1, ht.2.trans_lt h2⟩
  obtain ⟨t, ht, eq⟩ := exists_deriv_eq_slope u hh
    (fun z hz => (p.du z (sub hz)).continuousAt.continuousWithinAt)
    (fun z hz => (p.du z (sub (Ioo_subset_Icc_self hz))).differentiableAt.differentiableWithinAt)
  have ht' := sub (Ioo_subset_Icc_self ht)
  have ht0 := ht'.1
  have hG := p.hG
  have hc := p.hc
  have hκ := p.hκ
  have hβ : 0 < beta κ (u t) := div_pos hκ (p.hu t ht').2
  have hβ₀ : 0 < beta κ (u 0) := div_pos hκ p.huc.2
  have hβle : beta κ (u t) ≤ beta κ (u 0) :=
    div_le_div_of_nonneg_left hκ.le p.huc.2
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (p.potential_lt t ht').le hκ.le) _)
  have hm := p.mass_pos t ⟨ht0, ht'.2.le⟩ (p.dm t ht').continuousAt
  have hp' := pressureMass_pos κ χ _ mf c hp hκ p.hχ (p.hu t ht') p.hmf hc p.hhp
  have hx : 0 < compactnessRatio G c t (m t) := by unfold compactnessRatio; positivity
  have hx1 := sub_pos.mpr (p.margin t ht')
  have hnum : G*m r ≤ G*(m t + 4*Real.pi*t^3*pressureMass κ χ (u t) mf c hp) :=
    mul_le_mul_of_nonneg_left
      ((p.mass_strictMono hr' ht' ht.1).le.trans (le_add_of_nonneg_right (by positivity))) hG.le
  have hden : c^2*t^2*beta κ (u t)*(1-compactnessRatio G c t (m t)) ≤
      c^2*(2*r)^2*beta κ (u 0) := by
    apply (mul_le_of_le_one_right (by positivity : 0 ≤ c^2*t^2*beta κ (u t))
      (sub_le_self 1 hx.le)).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le ht.2.le 2)
      (by positivity)) hβle hβ.le (by positivity)
  have hforce := div_le_div₀ (by positivity) hnum (by positivity) hden
  rw [(p.du t ht').deriv, show 2*r-r = r by ring, neg_mul, neg_div] at eq
  have hu2 := (p.hu (2*r) ⟨hr.trans hh, h2⟩).1
  have hlt : G*m r/(c^2*(2*r)^2*beta κ (u 0)) < u r/r := by
    apply hforce.trans_lt
    rw [neg_eq_iff_eq_neg.mp eq, ← neg_div, neg_sub]
    exact div_lt_div_of_pos_right (sub_lt_self _ hu2) hr
  field_simp at hlt ⊢
  linarith only [hlt]

/-- The strict density wedge bounds the mass from below by the mass of
a homogeneous ball at the local density. -/
theorem mass_lower {r : ℝ} (hr : r ∈ Ioo 0 R) :
    4*Real.pi/3 * r^3 * densityEnergy κ χ (u r) mf c hp < m r := by
  have hw := (p.radial_bounds r hr).wedge
  have := p.hG
  have := p.hc
  have := hr.1
  unfold phaseDensity compactnessRatio at hw
  field_simp at hw
  linarith only [hw]

end Branch

/-- Eliminate u by taking the square of the lower estimate and the fifth
power of the upper one. This avoids integrating a reciprocal power of m. -/
private theorem eliminate_cutoff {C D r v M : ℝ} (hC : 0 < C) (hD : 0 < D)
    (hr : 0 < r) (hv : 0 < v) (hm : 0 < M)
    (hl : C*r^3*v^(5/2:ℝ) < M) (hu : M < D*r*v) :
    r*M^3 < D^5/C^2 := by
  have hv5 : (v ^ (5/2:ℝ))^2 = v^5 := by
    rw [← Real.rpow_mul_natCast hv.le, show (5/2:ℝ)*(↑(2:ℕ)) = ↑(5:ℕ) by norm_num,
      Real.rpow_natCast]
  rw [lt_div_iff₀ (by positivity : 0 < C^2)]
  apply (mul_lt_mul_iff_left₀ (by positivity : 0 < M^2)).mp
  calc
    _ = C^2*r*M^5 := by ring
    _ < C^2*r*(D*r*v)^5 :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hu hm.le (by norm_num)) (by positivity)
    _ = D^5*(C*r^3*v^(5/2:ℝ))^2 := by rw [mul_pow (C*r^3), hv5]; ring
    _ < D^5*M^2 :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hl (by positivity) (by norm_num)) (by positivity)

/-- The ceiling depends only on the EOS parameters and central cutoff.
It applies uniformly to every restriction of the same regular branch. -/
theorem Branch.mass_radius_ceiling (p : Branch κ χ mf G c hp R m u) :
    ∃ L : ℝ, 0 < L ∧ ∀ {S : ℝ}, Branch κ χ mf G c hp S m u →
      ∀ r : ℝ, 0 < r → 2*r < S → r * (m r)^3 < L := by
  obtain ⟨C,hC,hρ⟩ := density_power_lower p.hκ p.hχ p.hmf p.hc p.hhp p.huc
  have hb : 0 < beta κ (u 0) := div_pos p.hκ p.huc.2
  have := p.hc
  have := p.hG
  let A := 4*Real.pi/3 * C
  let D := 4*c^2*beta κ (u 0)/G
  have hA : 0 < A := by unfold A; positivity
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D^5/A^2, by positivity, ?_⟩
  intro S q r hr h2
  have hr' : r ∈ Ioo 0 S := ⟨hr, by linarith⟩
  have hv := (q.hu r hr').1
  have hm := q.mass_pos r ⟨hr, hr'.2.le⟩ (q.dm r hr').continuousAt
  refine eliminate_cutoff hA hD hr hv hm ?_ (q.mass_upper hr h2)
  calc
    _ = (4*Real.pi/3 * r^3) * (C * (u r)^(5/2:ℝ)) := by unfold A; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hρ _ ⟨hv, (q.potential_lt r hr').le⟩) (by positivity)
    _ < _ := q.mass_lower hr'

/-- No positive regular RAR solution can persist out to infinite radius.
No asymptotic or bounded-mass hypothesis is required. -/
theorem no_infinite_branch (p : ∀ R : ℝ, 0 < R → Branch κ χ mf G c hp R m u) : False := by
  have q := p 2 (by norm_num)
  have hm := q.mass_pos 1 (by norm_num) (q.dm 1 (by norm_num)).continuousAt
  obtain ⟨L, _, ceiling⟩ := q.mass_radius_ceiling
  obtain ⟨r, hr⟩ := exists_gt (max 1 (L / (m 1)^3))
  obtain ⟨hr1, hL⟩ := max_lt_iff.mp hr
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have b := p (3*r) (by positivity)
  have hmr := b.mass_strictMono (show (1:ℝ) ∈ Ioo 0 (3*r) from ⟨zero_lt_one, by linarith⟩)
    ⟨hr0, by linarith⟩ hr1
  have hbound := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hmr.le 3) hr0.le).trans_lt
    (ceiling b r hr0 (by linarith))
  exact hbound.not_ge ((div_lt_iff₀ (by positivity : 0 < (m 1)^3)).mp hL).le

end KineticCMP.RAR
