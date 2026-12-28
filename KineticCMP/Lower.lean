import RARTOVBase

/-!
# Strict increase of the RAR pressure ratio

Weight the kinetic measure by one power of σ. Then A/B is the mean of
σ² and its derivative is a covariance. We integrate the two-copy formula
directly after clearing the occupation denominators. In this form the
integrand is continuous even at the cutoff where the occupation vanishes.
-/
noncomputable section

open Set Filter MeasureTheory RARTOV.AppendixB
open scoped Topology Interval

namespace KineticCMP.Sharp

set_option maxHeartbeats 800000

/-- A linear combination used twice in the two-copy covariance calculation. -/
private def mix (F G T : ℝ → ℝ) (a b c d y : ℝ) : ℝ :=
  a * F y - b * (F y * T y) - c * G y + d * (G y * T y)

private theorem mix_cont {F G T : ℝ → ℝ} (hf : Continuous F)
    (hg : Continuous G) (ht : Continuous T) (a b c d : ℝ) :
    Continuous (mix F G T a b c d) :=
  (((continuous_const.mul hf).sub (continuous_const.mul (hf.mul ht))).sub
    (continuous_const.mul hg)).add (continuous_const.mul (hg.mul ht))

private theorem mix_int {F G T : ℝ → ℝ} (hf : Continuous F)
    (hg : Continuous G) (ht : Continuous T) (L a b c d : ℝ) :
    (∫ y in (0:ℝ)..L, mix F G T a b c d y) =
      a * (∫ y in (0:ℝ)..L, F y) - b * (∫ y in (0:ℝ)..L, F y * T y) -
      c * (∫ y in (0:ℝ)..L, G y) + d * (∫ y in (0:ℝ)..L, G y * T y) := by
  have ha := (hf.intervalIntegrable (μ := volume) 0 L).const_mul a
  have hb := ((hf.mul ht).intervalIntegrable (μ := volume) 0 L).const_mul b
  have hc := (hg.intervalIntegrable (μ := volume) 0 L).const_mul c
  have hd := ((hg.mul ht).intervalIntegrable (μ := volume) 0 L).const_mul d
  simp only [Pi.mul_apply] at hb hd
  unfold mix
  rw [intervalIntegral.integral_add ((ha.sub hb).sub hc) hd,
      intervalIntegral.integral_sub (ha.sub hb) hc,
      intervalIntegral.integral_sub ha hb]
  simp only [intervalIntegral.integral_const_mul]

private theorem covariance {L : ℝ} (hL : 0 < L)
    {F G T : ℝ → ℝ} (hf : Continuous F) (hg : Continuous G) (ht : Continuous T)
    (hord : ∀ x y, 0 < x → x < y → y ≤ L → G x * F y < F x * G y ∧ T x < T y) :
    (∫ q in (0:ℝ)..L, F q * T q) * (∫ q in (0:ℝ)..L, G q) <
    (∫ q in (0:ℝ)..L, F q) * (∫ q in (0:ℝ)..L, G q * T q) := by
  let A := ∫ q in (0:ℝ)..L, F q * T q
  let B := ∫ q in (0:ℝ)..L, F q
  let C := ∫ q in (0:ℝ)..L, G q * T q
  let D := ∫ q in (0:ℝ)..L, G q
  have hsymm (x y : ℝ) :
      mix F G T (G x * T x) (G x) (F x * T x) (F x) y =
        (G x * F y - F x * G y) * (T x - T y) := by unfold mix; ring
  have hpos (x : ℝ) (hx : x ∈ Ioc (0:ℝ) L) : 0 < mix F G T C D A B x := by
    have hrep : mix F G T C D A B x =
        ∫ y in (0:ℝ)..L, mix F G T (G x * T x) (G x) (F x * T x) (F x) y := by
      rw [mix_int hf hg ht]
      unfold mix A B C D
      ring
    rw [hrep]
    apply intervalIntegral.integral_pos hL (mix_cont hf hg ht _ _ _ _).continuousOn
    · intro y hy
      rw [hsymm]
      rcases lt_trichotomy x y with h | rfl | h
      · obtain ⟨hm,hs⟩ := hord x y hx.1 h hy.2
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hm.le) (sub_nonpos.mpr hs.le)
      · simp
      · obtain ⟨hm,hs⟩ := hord y x hy.1 h hx.2
        rw [mul_comm (G y), mul_comm (F y)] at hm
        exact mul_nonneg (sub_nonneg.mpr hm.le) (sub_nonneg.mpr hs.le)
    · obtain ⟨y,hy,hxy⟩ := exists_between hx.1
      refine ⟨y, ⟨hy.le, hxy.le.trans hx.2⟩, ?_⟩
      rw [hsymm]
      obtain ⟨hm,hs⟩ := hord y x hy hxy hx.2
      rw [mul_comm (G y), mul_comm (F y)] at hm
      exact mul_pos (sub_pos.mpr hm) (sub_pos.mpr hs)
  have hp := intervalIntegral.integral_pos hL (mix_cont hf hg ht C D A B).continuousOn
    (fun x hx => (hpos x hx).le) ⟨L, ⟨hL.le, le_rfl⟩, hpos L ⟨hL, le_rfl⟩⟩
  rw [mix_int hf hg ht] at hp
  change 0 < C * B - D * A - A * D + B * C at hp
  change A * D < B * C
  linarith only [hp]

/-- Comparison of logarithmic derivatives with positive denominators
cleared. The simple difference factor is (Y-X)(1+χXY). -/
private theorem occ_order {χ x y : ℝ} (hχ : 0 ≤ χ) (hxy : x < y) :
    occupationSlope χ x * occupationProfile χ y <
    occupationProfile χ x * occupationSlope χ y := by
  have hdx := occupation_den_pos χ x hχ
  have hdy := occupation_den_pos χ y hχ
  have hp := (mul_pos
    (sub_pos.mpr (Real.exp_lt_exp.mpr hxy))
    (show 0 < 1+χ * Real.exp x * Real.exp y by positivity))
  unfold occupationSlope occupationProfile
  field_simp
  linarith only [hp]

private def response (κ χ u q : ℝ) : ℝ :=
  (q + 1) * occupationSlope χ (q / κ - (q + 1) * u)

variable {κ χ u : ℝ}

private theorem likelihood_order (hκ : 0 < κ) (hχ : 0 ≤ χ)
    (hu : u ∈ kineticDomain κ) {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (hy : y ≤ cutoff κ u) :
    response κ χ u x * energyOccupation κ χ u y <
      energyOccupation κ χ u x * response κ χ u y := by
  have hxy' : x / κ - (x + 1) * u < y / κ - (y + 1) * u := by
    rw [energyOccupation_argument κ u x hκ.ne' hu.2.ne',
        energyOccupation_argument κ u y hκ.ne' hu.2.ne']
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
      (sub_lt_sub_right hxy _) hu.2) hκ
  have hly : 0 ≤ occupationProfile χ (y / κ - (y + 1) * u) := by
    rw [← energyOccupation_affine κ χ u y hκ.ne']
    exact energyOccupation_nonneg κ χ u y hκ hχ hu.2 hy
  have hpx : 0 ≤ occupationSlope χ (x / κ - (x + 1) * u) := by
    unfold occupationSlope
    positivity
  rw [energyOccupation_affine κ χ u x hκ.ne', energyOccupation_affine κ χ u y hκ.ne']
  unfold response
  rw [mul_assoc, mul_left_comm (occupationProfile χ _)]
  exact (mul_le_mul_of_nonneg_right (add_le_add_left hxy.le _) (mul_nonneg hpx hly)).trans_lt
    (mul_lt_mul_of_pos_left (occ_order hχ hxy') (by linarith))

/-- The covariance is the numerator of the derivative of A/B after
division by the positive Jacobian β. -/
private theorem moment_order (hκ : 0 < κ) (hχ : 0 ≤ χ) (hu : u ∈ kineticDomain κ) :
    let A := momentA κ χ u
    let B := momentB κ χ u
    let C := momentC κ χ u
    A * (2 * B + C) < B * (4 * A + 3 * B) := by
  let L := cutoff κ u
  let f := energyOccupation κ χ u
  let g := response κ χ u
  let F q := f q * sigma q
  let G q := g q * sigma q
  let T q := sigma q ^ 2
  have hf : Continuous f := continuous_energyOccupation κ χ u hκ.ne' hχ
  have hg : Continuous g := (continuous_id.add continuous_const).mul
    ((continuous_occupationSlope χ hχ).comp
      ((continuous_id.div_const κ).sub ((continuous_id.add continuous_const).mul continuous_const)))
  have hord (x y : ℝ) (hx : 0 < x) (hxy : x < y) (hy : y ≤ L) :
      G x * F y < F x * G y ∧ T x < T y := by
    have hy' := hx.trans hxy
    constructor
    · have h : g x * f y < f x * g y := likelihood_order hκ hχ hu hx hxy hy
      have hh := mul_lt_mul_of_pos_right h (mul_pos (sigma_pos x hx) (sigma_pos y hy'))
      unfold F G
      linarith only [hh]
    · unfold T
      rw [sigma_sq x hx.le, sigma_sq y hy'.le]
      exact mul_lt_mul_of_pos_of_nonneg' hxy (by linarith) (by linarith) hy'.le
  have hc := covariance (cutoff_pos κ u hκ hu.1 hu.2)
    (hf.mul continuous_sigma) (hg.mul continuous_sigma) (continuous_sigma.pow 2) hord
  have hA : (∫ q in (0:ℝ)..L, F q * T q) = momentA κ χ u := by
    unfold F T f momentA L
    apply intervalIntegral.integral_congr
    intro q _
    dsimp only
    ring
  have hB : (∫ q in (0:ℝ)..L, F q) = momentB κ χ u := rfl
  have hC : (∫ q in (0:ℝ)..L, G q * T q) =
      beta κ u * (4 * momentA κ χ u + 3 * momentB κ χ u) := by
    have h := (hasDerivAt_sigmaMoment_transport 3 κ χ u hκ hχ hu.1 hu.2).unique
      (hasDerivAt_momentA κ χ u hκ hχ hu.1 hu.2)
    rw [← h]
    unfold G T g response L
    apply intervalIntegral.integral_congr
    intro q _
    dsimp only
    ring
  have hD : (∫ q in (0:ℝ)..L, G q) = beta κ u * (2 * momentB κ χ u + momentC κ χ u) := by
    have h := hasDerivAt_sigmaMoment_transport 1 κ χ u hκ hχ hu.1 hu.2
    have he : sigmaMoment 1 κ χ = momentB κ χ := by funext v; simp [sigmaMoment, momentB]
    rw [he] at h
    simpa only [pow_one, G, g, L, response] using h.unique (hasDerivAt_momentB κ χ u hκ hχ hu.1 hu.2)
  change (∫ q in (0:ℝ)..L, F q * T q) * (∫ q in (0:ℝ)..L, G q) <
    (∫ q in (0:ℝ)..L, F q) * (∫ q in (0:ℝ)..L, G q * T q) at hc
  rw [hA, hB, hC, hD] at hc
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ beta κ u from (div_pos hκ hu.2).le)
  linarith only [hc]

/-- First inequality in the sharp slope chain, for the kinetic integrals. -/
theorem kineticW_lt_slope (hκ : 0 < κ) (hχ : 0 ≤ χ) (hu : u ∈ kineticDomain κ) :
    kineticW κ χ u < kineticSlope κ χ u := by
  have hA := momentA_pos κ χ u hκ hχ hu.1 hu.2
  have hB := momentB_pos κ χ u hκ hχ hu.1 hu.2
  have hC := momentC_nonneg κ χ u hκ hχ hu.1 hu.2
  have h := moment_order hκ hχ hu
  dsimp only at h
  unfold kineticW kineticSlope
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]

private theorem ratio_increases (hκ : 0 < κ) (hχ : 0 ≤ χ)
    (hu : u ∈ kineticDomain κ) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (kineticW κ χ) d u := by
  have hA := momentA_pos κ χ u hκ hχ hu.1 hu.2
  have hB := momentB_pos κ χ u hκ hχ hu.1 hu.2
  have hden : 0 < 3 * (momentA κ χ u + momentB κ χ u) := by positivity
  have da := hasDerivAt_momentA κ χ u hκ hχ hu.1 hu.2
  have db := hasDerivAt_momentB κ χ u hκ hχ hu.1 hu.2
  have dw := da.div ((da.add db).const_mul 3) hden.ne'
  refine ⟨_, ?_, dw⟩
  simp only [Pi.add_apply]
  apply div_pos _ (sq_pos_of_pos hden)
  have hc := moment_order hκ hχ hu
  dsimp only at hc
  have hh := mul_lt_mul_of_pos_left hc (show 0 < beta κ u from div_pos hκ hu.2)
  linarith only [hh]

theorem kineticW_cont (hκ : 0 < κ) (hχ : 0 ≤ χ) :
    ContinuousOn (kineticW κ χ) (kineticDomain κ) := by
  intro u hu
  obtain ⟨_,_,hd⟩ := ratio_increases hκ hχ hu
  exact hd.continuousAt.continuousWithinAt

private theorem domain_eq (hκ : 0 < κ) :
    kineticDomain κ = Ioo 0 (1/κ) := by
  ext v
  simp only [kineticDomain, mem_ofPred_eq, mem_Ioo, sub_pos, lt_div_iff₀ hκ, mul_comm v κ]

theorem kineticW_strictMono (hκ : 0 < κ) (hχ : 0 ≤ χ) :
    StrictMonoOn (kineticW κ χ) (kineticDomain κ) := by
  have hcv : Convex ℝ (kineticDomain κ) := by rw [domain_eq hκ]; exact convex_Ioo _ _
  apply strictMonoOn_of_deriv_pos hcv (kineticW_cont hκ hχ)
  intro v hv
  obtain ⟨d,hpos,hd⟩ := ratio_increases hκ hχ (interior_subset hv)
  rwa [hd.deriv]

/-- Every admissible pressure ratio specifies a unique kinetic cutoff. -/
theorem kineticW_param {w : ℝ} (hκ : 0 < κ) (hχ : 0 ≤ χ) (hw : w ∈ Ioo (0:ℝ) (1/3)) :
    ∃! v, v ∈ kineticDomain κ ∧ kineticW κ χ v = w := by
  have low : Tendsto (kineticW κ χ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := (tendsto_kineticW_over_u κ χ hκ hχ).mul
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact div_mul_cancel₀ _ (show 0 < x from hx).ne'
  have hcv : Convex ℝ (kineticDomain κ) := by rw [domain_eq hκ]; exact convex_Ioo _ _
  have hκ' : 0 < 1 / κ := one_div_pos.mpr hκ
  have hsurj : Ioo (0:ℝ) (1/3) ⊆ kineticW κ χ '' kineticDomain κ := by
    refine hcv.isPreconnected.intermediate_value_Ioo ?_ ?_ (kineticW_cont hκ hχ)
      low (tendsto_kineticW_relativistic κ χ hκ hχ)
    · rw [domain_eq hκ]
      exact le_principal_iff.mpr (Ioo_mem_nhdsGT hκ')
    · rw [domain_eq hκ]
      exact le_principal_iff.mpr (Ioo_mem_nhdsLT hκ')
  obtain ⟨v,hv,he⟩ := hsurj hw
  exact ⟨v, ⟨hv,he⟩, fun _ hz =>
    (kineticW_strictMono hκ hχ).injOn hz.1 hv (hz.2.trans he.symm)⟩

end KineticCMP.Sharp
