import AppendixC
import KineticCMP.Sonic

/-!
# Differentiable vacuum limits for the cutoff RAR law

The singular third moment C is written as √u times a weighted integral J.
The fixed t^(-1/2) weight is integrable. The two-variable factor and its
u-derivative are continuous through zero. This proves the derivative limit
without differentiating an asymptotic equivalence.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology Interval
open RARTOV.AppendixB RARTOV.AppendixC

namespace KineticCMP.RAR

set_option maxHeartbeats 1400000

/-- Differentiate a fixed-weight integral on the unit interval. The parameter
derivative is uniformly bounded on a compact rectangle before multiplying by
the integrable weight. -/
private theorem weighted_derivative (w : ℝ → ℝ) (F D : ℝ → ℝ → ℝ) (u ε : ℝ)
    (hε : 0 < ε) (hw : IntervalIntegrable w volume 0 1)
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc (u - ε) (u + ε) ×ˢ Icc 0 1))
    (hD : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2) (Icc (u - ε) (u + ε) ×ˢ Icc 0 1))
    (hd : ∀ v ∈ Icc (u - ε) (u + ε), ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun v => F v t) (D v t) v) :
    HasDerivAt (fun v => ∫ t in (0 : ℝ)..1, w t * F v t)
      (∫ t in (0 : ℝ)..1, w t * D u t) u := by
  have hvmem : ∀ v ∈ Metric.ball u ε, v ∈ Icc (u - ε) (u + ε) := by
    intro v hv
    rw [Metric.mem_ball, Real.dist_eq] at hv
    have ha := abs_lt.mp hv
    constructor <;> linarith
  have hvu : u ∈ Metric.ball u ε := Metric.mem_ball_self hε
  have hFc : ∀ v ∈ Metric.ball u ε, ContinuousOn (F v) (uIcc (0 : ℝ) 1) := by
    intro v hv
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hF.comp ((continuous_const : Continuous (fun _ : ℝ => v)).prodMk continuous_id).continuousOn
      (fun t ht => ⟨hvmem v hv, ht⟩)
  have hDc : ContinuousOn (D u) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hD.comp ((continuous_const : Continuous (fun _ : ℝ => u)).prodMk continuous_id).continuousOn
      (fun t ht => ⟨hvmem u hvu, ht⟩)
  have hc : IsCompact (Icc (u - ε) (u + ε) ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hD
  have hmeas : ∀ᶠ v in 𝓝 u,
      AEStronglyMeasurable (fun t => w t * F v t) (volume.restrict (uIoc (0 : ℝ) 1)) := by
    filter_upwards [Metric.ball_mem_nhds u hε] with v hv
    exact (hw.mul_continuousOn (hFc v hv)).def'.aestronglyMeasurable
  have hbound : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
      ∀ v ∈ Metric.ball u ε, ‖w t * D v t‖ ≤ ‖w t‖ * M := by
    filter_upwards [] with t
    intro ht v hv
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM (v, t) ⟨hvmem v hv, ⟨ht.1.le, ht.2⟩⟩) (norm_nonneg _)
  have hdiff : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 → ∀ v ∈ Metric.ball u ε,
      HasDerivAt (fun v => w t * F v t) (w t * D v t) v := by
    filter_upwards [] with t
    intro ht v hv
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    exact (hd v (hvmem v hv) t ⟨ht.1.le, ht.2⟩).const_mul (w t)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v t => w t * F v t) (F' := fun v t => w t * D v t)
    (x₀ := u) (μ := volume) (a := (0 : ℝ)) (b := 1)
    (bound := fun t => ‖w t‖ * M) (Metric.ball_mem_nhds u hε) hmeas
      (hw.mul_continuousOn (hFc u hvu))
      (hw.mul_continuousOn hDc).def'.aestronglyMeasurable hbound
      (hw.norm.mul_const M) hdiff).2

private def cf (κ χ u t : ℝ) : ℝ :=
  Real.sqrt (beta κ u) * scaledOccupation χ u t / Real.sqrt (cutoff κ u * t + 2)

private def cfD (κ χ u t : ℝ) : ℝ :=
  let z := Real.sqrt (cutoff κ u * t + 2)
  let r := Real.sqrt (beta κ u)
  ((beta κ u ^ 2 / (2 * r) * scaledOccupation χ u t + r * scaledOccupationDeriv χ u t) * z -
    r * scaledOccupation χ u t * (cutoffDeriv κ u * t / (2 * z))) / z ^ 2

private theorem cf_deriv (κ χ u t : ℝ)
    (hκ : 0 < κ) (hχ : 0 ≤ χ) (hδ : 0 < 1 - κ * u) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun v => cf κ χ v t) (cfD κ χ u t) u := by
  have hb : 0 < beta κ u := div_pos hκ hδ
  have hz : 0 < cutoff κ u * t + 2 := low_sqrt_argument_pos κ u t hδ ht
  have hnum := ((hasDerivAt_beta κ u hδ.ne').sqrt hb.ne').mul
    (hasDerivAt_scaledOccupation χ u t hχ)
  have hden := (((hasDerivAt_cutoff κ u hδ.ne').mul_const t).add_const 2).sqrt hz.ne'
  exact hnum.div hden (Real.sqrt_pos.mpr hz).ne'

private theorem cf_cont (κ χ a b : ℝ) (hκ : 0 < κ) (hχ : 0 ≤ χ)
    (hδ : ∀ v ∈ Icc a b, 0 < 1 - κ * v) :
    ContinuousOn (fun p : ℝ × ℝ => cf κ χ p.1 p.2) (Icc a b ×ˢ Icc 0 1) ∧
    ContinuousOn (fun p : ℝ × ℝ => cfD κ χ p.1 p.2) (Icc a b ×ˢ Icc 0 1) := by
  let S := (Icc a b ×ˢ Icc (0 : ℝ) 1)
  have he : ContinuousOn (fun p : ℝ × ℝ => 1 - κ * p.1) S :=
    continuousOn_const.sub (continuousOn_const.mul continuous_fst.continuousOn)
  have hb : ContinuousOn (fun p : ℝ × ℝ => beta κ p.1) S :=
    continuousOn_const.div he (fun p hp => (hδ _ hp.1).ne')
  have hl : ContinuousOn (fun p : ℝ × ℝ => cutoff κ p.1) S :=
    hb.mul continuous_fst.continuousOn
  have hld : ContinuousOn (fun p : ℝ × ℝ => cutoffDeriv κ p.1) S :=
    continuousOn_const.div (he.pow 2) (fun p hp => pow_ne_zero _ (hδ _ hp.1).ne')
  have hz : ContinuousOn (fun p : ℝ × ℝ => Real.sqrt (cutoff κ p.1 * p.2 + 2)) S :=
    ((hl.mul continuous_snd.continuousOn).add continuousOn_const).sqrt
  have hn : ∀ p ∈ S, Real.sqrt (cutoff κ p.1 * p.2 + 2) ≠ 0 :=
    fun p hp => (Real.sqrt_pos.mpr (low_sqrt_argument_pos κ _ _ (hδ _ hp.1) hp.2)).ne'
  have hf : ContinuousOn (fun p : ℝ × ℝ => scaledOccupation χ p.1 p.2) S :=
    (continuous_scaledOccupation χ hχ).continuousOn
  have hfd : ContinuousOn (fun p : ℝ × ℝ => scaledOccupationDeriv χ p.1 p.2) S :=
    (continuous_scaledOccupationDeriv χ hχ).continuousOn
  have hr : ContinuousOn (fun p : ℝ × ℝ =>
      beta κ p.1 ^ 2 / (2 * Real.sqrt (beta κ p.1))) S :=
    (hb.pow 2).div (continuousOn_const.mul hb.sqrt) (fun p hp =>
      mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (div_pos hκ (hδ _ hp.1))).ne')
  have hzd : ContinuousOn (fun p : ℝ × ℝ =>
      cutoffDeriv κ p.1 * p.2 / (2 * Real.sqrt (cutoff κ p.1 * p.2 + 2))) S :=
    (hld.mul continuous_snd.continuousOn).div (continuousOn_const.mul hz)
      (fun p hp => mul_ne_zero two_ne_zero (hn p hp))
  exact ⟨(hb.sqrt.mul hf).div hz hn,
    ((((hr.mul hf).add (hb.sqrt.mul hfd)).mul hz).sub ((hb.sqrt.mul hf).mul hzd)).div
      (hz.pow 2) (fun p hp => pow_ne_zero _ (hn p hp))⟩

private def J (κ χ u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.rpow t (-(1/2 : ℝ)) * cf κ χ u t

private def JD (κ χ u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.rpow t (-(1/2 : ℝ)) * cfD κ χ u t

private theorem J_deriv (κ χ u : ℝ) (hκ : 0 < κ) (hχ : 0 ≤ χ) (hδ : 0 < 1 - κ * u) :
    HasDerivAt (J κ χ) (JD κ χ u) u := by
  let ε := (1 - κ*u) / (2*κ)
  have hε : 0 < ε := by unfold ε; positivity
  have he : ∀ v ∈ Icc (u-ε) (u+ε), 0 < 1-κ*v := by
    intro v hv
    have hid : ε * (2*κ) = 1 - κ*u := div_mul_cancel₀ _ (by positivity)
    linarith only [hδ, hid, mul_le_mul_of_nonneg_left hv.2 hκ.le]
  have hc := cf_cont κ χ _ _ hκ hχ he
  exact weighted_derivative (fun t => Real.rpow t (-(1/2 : ℝ))) (cf κ χ) (cfD κ χ) u ε hε
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1/2 : ℝ)))
    hc.1 hc.2 (fun v hv t ht => cf_deriv κ χ v t hκ hχ (he v hv) ht)

private theorem J_ratio (κ χ u : ℝ) (hκ : 0 < κ) (hu : 0 < u) (hδ : 0 < 1-κ*u) :
    J κ χ u / u = momentC κ χ u / (u * Real.sqrt u) := by
  rw [momentC_low_ratio κ χ u hκ hu hδ]
  unfold J
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  unfold cf scaledOccupation lowCFactor cutoff
  rw [occupationProfile_factor]
  field_simp [hu.ne']

private theorem JD_lim (κ χ : ℝ) (hκ : 0 < κ) (hχ : 0 ≤ χ) :
    Tendsto (JD κ χ) (𝓝[>] (0:ℝ)) (𝓝 (smallC κ χ)) := by
  obtain ⟨ε, hε, hδ⟩ := low_parameter_rectangle κ hκ
  have hc := continuousAt_weighted_integral_unit
    (fun t => Real.rpow t (-(1 / 2 : ℝ))) (cfD κ χ) ε hε
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1/2 : ℝ)))
    (cf_cont κ χ _ _ hκ hχ hδ).2
  have hJ0 : J κ χ 0 = 0 := by simp [J, cf, scaledOccupation, occupationProfile]
  have hj : Tendsto (fun u => J κ χ u / u) (𝓝[>] (0:ℝ)) (𝓝 (JD κ χ 0)) := by
    simpa only [zero_add, hJ0, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      (J_deriv κ χ 0 hκ hχ (by simp)).tendsto_slope_zero_right
  have hj' : Tendsto (fun u => J κ χ u / u) (𝓝[>] (0:ℝ)) (𝓝 (smallC κ χ)) := by
    refine (tendsto_momentC_low κ χ hκ hχ).congr' ?_
    filter_upwards [eventually_low_parameters κ hκ] with u hu
    exact (J_ratio κ χ u hκ hu.1 hu.2).symm
  rw [← tendsto_nhds_unique hj hj']
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-- The extra derivative needed for b_H. -/
private theorem hasDerivAt_momentC (κ χ u : ℝ)
    (hκ : 0 < κ) (hχ : 0 ≤ χ) (hu : 0 < u) (hδ : 0 < 1-κ*u) :
    HasDerivAt (momentC κ χ) (Real.sqrt u *
      (momentC κ χ u / (u * Real.sqrt u) / 2 + JD κ χ u)) u := by
  have he : momentC κ χ =ᶠ[𝓝 u] (fun v => Real.sqrt v * J κ χ v) := by
    filter_upwards [(isOpen_kineticDomain κ).mem_nhds (show u ∈ kineticDomain κ from
      ⟨hu, hδ⟩)] with v hv
    have hi := J_ratio κ χ v hκ hv.1 hv.2
    have hs := (Real.sqrt_pos.mpr hv.1).ne'
    field_simp [hv.1.ne', hs] at hi
    linarith only [hi]
  apply HasDerivAt.congr_of_eventuallyEq _ he
  have hj := (Real.hasDerivAt_sqrt hu.ne').mul (J_deriv κ χ u hκ hχ hδ)
  convert hj using 1
  rw [← J_ratio κ χ u hκ hu hδ]
  have hs := (Real.sqrt_pos.mpr hu).ne'
  field_simp [hu.ne', hs]
  nlinarith only [congrArg (fun z : ℝ => z * J κ χ u) (Real.sq_sqrt hu.le)]

/-- C_u/√u tends to 3/2 times the leading coefficient of C. -/
theorem tendsto_momentC_deriv (κ χ : ℝ) (hκ : 0 < κ) (hχ : 0 ≤ χ) :
    Tendsto (fun u => deriv (momentC κ χ) u / Real.sqrt u)
      (𝓝[>] (0:ℝ)) (𝓝 (smallC κ χ / 2 + smallC κ χ)) := by
  refine (((tendsto_momentC_low κ χ hκ hχ).div_const 2).add (JD_lim κ χ hκ hχ)).congr' ?_
  filter_upwards [eventually_low_parameters κ hκ] with u hu
  rw [(hasDerivAt_momentC κ χ u hκ hχ hu.1 hu.2).deriv,
    mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hu.1).ne']

private def den (κ χ u : ℝ) : ℝ :=
  4 * momentA κ χ u + 5 * momentB κ χ u + momentC κ χ u

private def num (κ χ u : ℝ) : ℝ := momentA κ χ u + momentB κ χ u

private def bU (κ χ u : ℝ) : ℝ := 4 * num κ χ u / den κ χ u

private theorem physical (κ χ u : ℝ)
    (hκ : 0 < κ) (hχ : 0 ≤ χ) (hu : 0 < u) (hδ : 0 < 1-κ*u) :
    0 < num κ χ u ∧ 0 < den κ χ u := by
  have ha := momentA_pos κ χ u hκ hχ hu hδ
  have hb := momentB_pos κ χ u hκ hχ hu hδ
  have hc := momentC_nonneg κ χ u hκ hχ hu hδ
  unfold den num
  exact ⟨by positivity, by positivity⟩

private theorem num_deriv (κ χ u : ℝ)
    (hκ : 0 < κ) (hχ : 0 ≤ χ) (hu : 0 < u) (hδ : 0 < 1-κ*u) :
    HasDerivAt (num κ χ) (beta κ u * den κ χ u) u := by
  convert (hasDerivAt_momentA κ χ u hκ hχ hu hδ).add
    (hasDerivAt_momentB κ χ u hκ hχ hu hδ) using 1 <;> try rfl
  unfold den
  ring

private theorem den_deriv (κ χ u : ℝ)
    (hκ : 0 < κ) (hχ : 0 ≤ χ) (hu : 0 < u) (hδ : 0 < 1-κ*u) :
    HasDerivAt (den κ χ)
      (4 * (beta κ u * (4 * momentA κ χ u + 3 * momentB κ χ u)) +
       5 * (beta κ u * (2 * momentB κ χ u + momentC κ χ u)) +
       deriv (momentC κ χ) u) u := by
  exact (((hasDerivAt_momentA κ χ u hκ hχ hu hδ).const_mul 4).add
    ((hasDerivAt_momentB κ χ u hκ hχ hu hδ).const_mul 5)).add
      (hasDerivAt_momentC κ χ u hκ hχ hu hδ).differentiableAt.hasDerivAt

private theorem den_lim (κ χ : ℝ) (hκ : 0 < κ) (hχ : 0 ≤ χ) :
    Tendsto (fun u => den κ χ u / (u * Real.sqrt u))
      (𝓝[>] (0:ℝ)) (𝓝 (smallC κ χ)) := by
  have hu : Tendsto (fun u : ℝ => u) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := ((((hu.pow 2).mul (tendsto_momentA_low κ χ hκ hχ)).const_mul 4).add
    ((hu.mul (tendsto_momentB_low κ χ hκ hχ)).const_mul 5)).add
      (tendsto_momentC_low κ χ hκ hχ)
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, mul_zero, zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_low_parameters κ hκ] with u hp
  rw [lowPower_three_eq u hp.1]
  unfold den lowPower
  have hs := (Real.sqrt_pos.mpr hp.1).ne'
  field_simp [hp.1.ne', hs]

private theorem den_deriv_lim (κ χ : ℝ) (hκ : 0 < κ) (hχ : 0 ≤ χ) :
    Tendsto (fun u => deriv (den κ χ) u / Real.sqrt u)
      (𝓝[>] (0:ℝ)) (𝓝 (smallC κ χ / 2 + smallC κ χ)) := by
  have hu : Tendsto (fun u : ℝ => u) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hβ : Tendsto (beta κ) (𝓝[>] (0:ℝ)) (𝓝 κ) := by
    simpa [beta] using
      (hasDerivAt_beta κ 0 (by simp)).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have ht := ((hβ.mul ((((hu.pow 3).mul (tendsto_momentA_low κ χ hκ hχ)).const_mul 16).add
    (((hu.pow 2).mul (tendsto_momentB_low κ χ hκ hχ)).const_mul 22) |>.add
      ((hu.mul (tendsto_momentC_low κ χ hκ hχ)).const_mul 5)))).add
      (tendsto_momentC_deriv κ χ hκ hχ)
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_pow (by decide : (3 : ℕ) ≠ 0),
    zero_mul, mul_zero, zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_low_parameters κ hκ] with u hp
  rw [(den_deriv κ χ u hκ hχ hp.1 hp.2).deriv, lowPower_three_eq u hp.1]
  unfold lowPower
  have hs := (Real.sqrt_pos.mpr hp.1).ne'
  field_simp [hp.1.ne', hs]
  ring

private theorem bU_lim (κ χ : ℝ) (hκ : 0 < κ) (hχ : 0 ≤ χ) :
    Tendsto (fun u => bU κ χ u / u) (𝓝[>] (0:ℝ)) (𝓝 (8*κ/5)) := by
  have hu : Tendsto (fun u : ℝ => u) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := ((((hu.mul (tendsto_momentA_low κ χ hκ hχ)).add
    (tendsto_momentB_low κ χ hκ hχ))).div (den_lim κ χ hκ hχ)
      (by unfold smallC; positivity)).const_mul 4
  simp only [zero_mul, zero_add, smallB_div_smallC κ χ hκ hχ,
    show 4 * (2 * κ / 5) = 8 * κ / 5 by ring] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_low_parameters κ hκ] with u hp
  dsimp only [Pi.div_apply]
  rw [lowPower_three_eq u hp.1]
  unfold bU num lowPower
  have hs := (Real.sqrt_pos.mpr hp.1).ne'
  have hn := (physical κ χ u hκ hχ hp.1 hp.2).2.ne'
  field_simp [hp.1.ne', hs, hn]

/-- The coefficient of the kinetic sonic line (1.9) in enthalpy coordinates. -/
def sonicB (κ χ H : ℝ) : ℝ := bU κ χ (uOfH κ H)

/-- The pressure to energy ratio in enthalpy coordinates. -/
def sonicW (κ χ H : ℝ) : ℝ := kineticW κ χ (uOfH κ H)

theorem sonicB_eq (κ χ H : ℝ) (hκ : 0 < κ) (hχ : 0 ≤ χ) (hH : 0 < H) :
    sonicB κ χ H = 4 * kineticSlope κ χ (uOfH κ H) / (1 + sonicW κ χ H) := by
  have hu := uOfH_physical κ H hκ hH
  have ha := momentA_pos κ χ _ hκ hχ hu.1 hu.2
  have hb := momentB_pos κ χ _ hκ hχ hu.1 hu.2
  have hc := momentC_nonneg κ χ _ hκ hχ hu.1 hu.2
  unfold sonicB bU den num sonicW kineticW kineticSlope
  field_simp
  ring

private def gradB (κ χ u : ℝ) : ℝ :=
  4 - bU κ χ u / u * ((deriv (den κ χ) u / Real.sqrt u) /
    (den κ χ u / (u * Real.sqrt u))) / beta κ u

private def gradW (κ χ u : ℝ) : ℝ :=
  1 + kineticW κ χ u - 4 * (kineticW κ χ u / u) / (bU κ χ u / u)

private theorem db (κ χ H : ℝ) (hκ : 0 < κ) (hχ : 0 ≤ χ) (hH : 0 < H) :
    HasDerivAt (sonicB κ χ) (gradB κ χ (uOfH κ H)) H := by
  let u := uOfH κ H
  have hu : 0 < u ∧ 0 < 1-κ*u := uOfH_physical κ H hκ hH
  have hp := physical κ χ u hκ hχ hu.1 hu.2
  have hβ : 0 < beta κ u := div_pos hκ hu.2
  have hD := (den_deriv κ χ u hκ hχ hu.1 hu.2).differentiableAt.hasDerivAt
  have hN := num_deriv κ χ u hκ hχ hu.1 hu.2
  have he := ((hN.const_mul 4).div hD hp.2.ne').comp H (hasDerivAt_uOfH κ H)
  convert he using 1 <;> try rfl
  rw [uOfH_jacobian κ H hκ]
  change gradB κ χ u = (4 * (beta κ u * den κ χ u) * den κ χ u -
    4 * num κ χ u * deriv (den κ χ) u) / den κ χ u ^ 2 * (1/beta κ u)
  unfold gradB bU
  have hs := (Real.sqrt_pos.mpr hu.1).ne'
  field_simp [hβ.ne', hu.1.ne', hs, hp.2.ne']

private theorem dw (κ χ H : ℝ) (hκ : 0 < κ) (hχ : 0 ≤ χ) (hH : 0 < H) :
    HasDerivAt (sonicW κ χ) (gradW κ χ (uOfH κ H)) H := by
  let u := uOfH κ H
  have hu : 0 < u ∧ 0 < 1-κ*u := uOfH_physical κ H hκ hH
  have hp := physical κ χ u hκ hχ hu.1 hu.2
  have hβ : 0 < beta κ u := div_pos hκ hu.2
  have hD := (num_deriv κ χ u hκ hχ hu.1 hu.2).const_mul 3
  have hN := hasDerivAt_momentA κ χ u hκ hχ hu.1 hu.2
  have hn : 0 < 3 * num κ χ u := mul_pos (by norm_num) hp.1
  have he := (hN.div hD hn.ne').comp H (hasDerivAt_uOfH κ H)
  convert he using 1 <;> try rfl
  rw [uOfH_jacobian κ H hκ]
  change gradW κ χ u =
    (beta κ u * (4 * momentA κ χ u + 3 * momentB κ χ u) * (3 * num κ χ u) -
    momentA κ χ u * (3 * (beta κ u * den κ χ u))) / (3 * num κ χ u)^2 * (1 / beta κ u)
  unfold gradW bU kineticW
  change 1 + momentA κ χ u / (3 * num κ χ u) -
    4 * (momentA κ χ u / (3 * num κ χ u) / u) / (4 * num κ χ u / den κ χ u / u) = _
  field_simp [hβ.ne', hp.1.ne', hp.2.ne', hu.1.ne']
  unfold num
  ring

private theorem gradB_lim (κ χ : ℝ) (hκ : 0 < κ) (hχ : 0 ≤ χ) :
    Tendsto (gradB κ χ) (𝓝[>] (0:ℝ)) (𝓝 (8/5)) := by
  have hβ : Tendsto (beta κ) (𝓝[>] (0:ℝ)) (𝓝 κ) := by
    simpa [beta] using
      (hasDerivAt_beta κ 0 (by simp)).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hn : smallC κ χ ≠ 0 := by unfold smallC; positivity
  have ht := (((bU_lim κ χ hκ hχ).mul
    ((den_deriv_lim κ χ hκ hχ).div (den_lim κ χ hκ hχ) hn)).div hβ hκ.ne').const_sub 4
  convert ht using 2 <;> try rfl
  field_simp [hn, hκ.ne']
  ring

private theorem gradW_lim (κ χ : ℝ) (hκ : 0 < κ) (hχ : 0 ≤ χ) :
    Tendsto (gradW κ χ) (𝓝[>] (0:ℝ)) (𝓝 (2/7)) := by
  have hu : Tendsto (fun u : ℝ => u) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hw := tendsto_kineticW_over_u κ χ hκ hχ
  have hw0 : Tendsto (kineticW κ χ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have ht := hw.mul hu
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_low_parameters κ hκ] with u hp
    exact div_mul_cancel₀ _ hp.1.ne'
  have ht := (hw0.const_add 1).sub ((hw.const_mul 4).div
    (bU_lim κ χ hκ hχ) (by positivity))
  convert ht using 2 <;> try rfl
  field_simp [hκ.ne']
  ring

private theorem u_lim (κ : ℝ) (hκ : 0 < κ) :
    Tendsto (uOfH κ) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h := (hasDerivAt_uOfH κ 0).continuousAt.tendsto
    rw [show uOfH κ 0 = 0 by simp [uOfH] ] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with H hH
    exact (uOfH_physical κ H hκ hH).1

private theorem to_H_lim (κ c : ℝ) (f : ℝ → ℝ) (hκ : 0 < κ)
    (hf : Tendsto (fun u => f u / u) (𝓝[>] (0:ℝ)) (𝓝 (c*κ))) :
    Tendsto (fun H => f (uOfH κ H) / H) (𝓝[>] (0:ℝ)) (𝓝 c) := by
  have ht : Tendsto (fun H => uOfH κ H / H) (𝓝[>] (0:ℝ)) (𝓝 (1/κ)) := by
    have hu := (hasDerivAt_uOfH κ 0).tendsto_slope_zero_right
    simpa only [zero_add, show uOfH κ 0 = 0 by simp [uOfH], sub_zero, neg_zero,
      Real.exp_zero, smul_eq_mul, div_eq_mul_inv, mul_comm] using hu
  have hs := (hf.comp (u_lim κ hκ)).mul ht
  rw [show c * κ * (1/κ) = c by field_simp] at hs
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with H hH
  change f (uOfH κ H) / uOfH κ H * (uOfH κ H / H) = f (uOfH κ H) / H
  field_simp [(uOfH_physical κ H hκ hH).1.ne']

/-- The four dilute limits and the differentiability hypotheses hold for
the actual cutoff distribution, for every fixed κ > 0 and χ ≥ 0. -/
theorem sonicLaw (κ χ : ℝ) (hκ : 0 < κ) (hχ : 0 ≤ χ) :
    SonicLaw (sonicB κ χ) (sonicW κ χ)
      (deriv (sonicB κ χ)) (deriv (sonicW κ χ)) := by
  refine ⟨fun H hH => (db κ χ H hκ hχ hH).differentiableAt.hasDerivAt,
    fun H hH => (dw κ χ H hκ hχ hH).differentiableAt.hasDerivAt, ?_, ?_, ?_, ?_⟩
  · apply to_H_lim κ (8/5) (bU κ χ) hκ
    rw [show 8/5 * κ = 8*κ/5 by ring]
    exact bU_lim κ χ hκ hχ
  · apply to_H_lim κ (2/7) (kineticW κ χ) hκ
    rw [show 2/7 * κ = 2*κ/7 by ring]
    exact tendsto_kineticW_over_u κ χ hκ hχ
  · refine ((gradB_lim κ χ hκ hχ).comp (u_lim κ hκ)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with H hH
    exact (db κ χ H hκ hχ hH).deriv.symm
  · refine ((gradW_lim κ χ hκ hχ).comp (u_lim κ hκ)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with H hH
    exact (dw κ χ H hκ hχ hH).deriv.symm

/-- Theorem 1.5 specialized to the RAR integrals. The branch data are the
regular-centre and vacuum conditions, physical wedge and phase equations. -/
theorem sonic_crossing_RAR (κ χ : ℝ) (hκ : 0 < κ) (hχ : 0 ≤ χ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {R Hc Xv : ℝ} {x y H : ℝ → ℝ}, Hc < ε →
      SonicBranch R Hc Xv x y H (sonicB κ χ) (sonicW κ χ) →
      SonicConclusion R x y H (sonicB κ χ) (sonicW κ χ) :=
  sonic_crossing (sonicLaw κ χ hκ hχ)

end KineticCMP.RAR
