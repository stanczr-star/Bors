import AppendixC

/-!
# Cold limit with a moving cutoff

For fixed finite χ, let κ tend to zero from above. If the upper endpoint of
the energy support tends to L > 0 then all three moments converge to those of
the filled ball with endpoint L. The proof extends each integrand by zero and
uses a single fixed integrable majorant, including for the singular C moment.
-/

noncomputable section
open RARTOV.AppendixB Filter MeasureTheory Set
open scoped Topology Interval

namespace KineticCMP.Sharp

variable {χ L : ℝ} {u : ℝ → ℝ}

private theorem cold_arg (q : ℝ) (hq : q < L) (hL : 0 < L)
    (hu : ∀ᶠ κ in 𝓝[>] (0:ℝ), u κ ∈ kineticDomain κ)
    (ht : Tendsto (fun κ => cutoff κ (u κ)) (𝓝[>] (0:ℝ)) (𝓝 L)) :
    Tendsto (fun κ => energyOccupation κ χ (u κ) q) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have hp : (q - L) / (L + 1) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have he := Real.tendsto_exp_atBot.comp (Tendsto.neg_mul_atTop hp
    ((ht.const_sub q).div (ht.add_const 1) (by positivity)) tendsto_inv_nhdsGT_zero)
  have hf := (he.const_sub 1).div ((he.const_mul χ).const_add 1) (by simp)
  simp only [sub_zero, mul_zero, add_zero, div_one] at hf
  apply hf.congr'
  filter_upwards [self_mem_nhdsWithin, hu] with κ (hk : 0 < κ) hd
  rw [energyOccupation_affine κ χ (u κ) q hk.ne',
    energyOccupation_argument κ (u κ) q hk.ne' hd.2.ne']
  have heq : (cutoff κ (u κ) + 1) * (1 - κ * u κ) = 1 := by
    unfold cutoff beta
    field_simp [hd.2.ne']
    ring
  have hd' : 1 - κ * u κ = (cutoff κ (u κ) + 1)⁻¹ := eq_inv_of_mul_eq_one_right heq
  rw [hd']
  unfold occupationProfile
  simp only [Function.comp_apply, div_eq_mul_inv]
  rfl

/-- Dominated convergence for a general weight integrable at zero. -/
theorem cold_weight (g : ℝ → ℝ) (hχ : 0 ≤ χ) (hL : 0 < L)
    (hg : IntervalIntegrable g volume 0 (L+1))
    (hu : ∀ᶠ κ in 𝓝[>] (0:ℝ), u κ ∈ kineticDomain κ)
    (ht : Tendsto (fun κ => cutoff κ (u κ)) (𝓝[>] (0:ℝ)) (𝓝 L)) :
    Tendsto (fun κ => ∫ q in (0:ℝ)..cutoff κ (u κ), energyOccupation κ χ (u κ) q * g q)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ q in (0:ℝ)..L, g q)) := by
  let F (κ : ℝ) := (Ioc 0 (cutoff κ (u κ))).indicator
    (fun q => energyOccupation κ χ (u κ) q * g q)
  let bound := (Ioc 0 (L+1)).indicator (fun q => ‖g q‖)
  have hbi : Integrable bound volume :=
    hg.norm.1.integrable_indicator measurableSet_Ioc
  have small := ht.eventually (gt_mem_nhds (show L < L + 1 by linarith))
  have hFm : ∀ᶠ κ in 𝓝[>] (0:ℝ), AEStronglyMeasurable (F κ) volume := by
    filter_upwards [self_mem_nhdsWithin, small, hu] with κ (hk : 0 < κ) hs hd
    have hc := cutoff_pos κ (u κ) hk hd.1 hd.2
    have hg' := hg.mono_set (c := 0) (d := cutoff κ (u κ)) (by
      rw [uIcc_of_le hc.le, uIcc_of_le (by linarith : 0 ≤ L+1)]
      exact Icc_subset_Icc_right hs.le)
    exact ((hg'.continuousOn_mul (continuous_energyOccupation κ χ (u κ) hk.ne'
      hχ).continuousOn).1.integrable_indicator measurableSet_Ioc).aestronglyMeasurable
  have hbn : ∀ᶠ κ in 𝓝[>] (0:ℝ), ∀ᵐ q ∂volume, ‖F κ q‖ ≤ bound q := by
    filter_upwards [self_mem_nhdsWithin, small, hu] with κ (hk : 0 < κ) hs hd
    refine Eventually.of_forall fun q => ?_
    unfold F bound
    by_cases hq : q ∈ Ioc 0 (cutoff κ (u κ))
    · rw [indicator_of_mem hq, indicator_of_mem (Ioc_subset_Ioc_right hs.le hq), norm_mul,
        Real.norm_of_nonneg (energyOccupation_nonneg κ χ _ q hk hχ hd.2 hq.2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (energyOccupation_le_one κ χ _ q hχ)
    · rw [indicator_of_notMem hq, norm_zero]
      exact indicator_nonneg (fun _ _ => norm_nonneg _) _
  have hlim : ∀ᵐ q ∂volume, Tendsto (fun κ => F κ q) (𝓝[>] (0:ℝ))
      (𝓝 ((Ioc 0 L).indicator g q)) := by
    have hn : ∀ᵐ q ∂(volume : Measure ℝ), q ≠ L := by
      rw [ae_iff]
      simp
    filter_upwards [hn] with q hq
    unfold F
    by_cases h0 : 0 < q
    · rcases lt_or_gt_of_ne hq with hlt | hgt
      · rw [indicator_of_mem (show q ∈ Ioc 0 L from ⟨h0,hlt.le⟩)]
        have hh := (cold_arg (χ := χ) q hlt hL hu ht).mul_const (g q)
        rw [one_mul] at hh
        apply hh.congr'
        filter_upwards [ht.eventually (lt_mem_nhds hlt)] with κ h
        rw [indicator_of_mem (show q ∈ Ioc 0 (cutoff κ (u κ)) from ⟨h0,h.le⟩)]
      · rw [indicator_of_notMem (show q ∉ Ioc 0 L from fun h => hgt.not_ge h.2)]
        apply tendsto_const_nhds.congr'
        filter_upwards [ht.eventually (gt_mem_nhds hgt)] with κ h
        rw [indicator_of_notMem (show q ∉ Ioc 0 (cutoff κ (u κ)) from fun p => h.not_ge p.2)]
    · simp [Set.indicator, h0]
  have h := tendsto_integral_filter_of_dominated_convergence bound hFm hbn hbi hlim
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hL.le] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin, hu] with κ (hk : 0 < κ) hd
  unfold F
  rw [integral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le (cutoff_pos κ (u κ) hk hd.1 hd.2).le]

/-- Joint limits of the pressure ratio and slope. The endpoint may vary
with κ, which is essential when the pressure ratio is prescribed exactly. -/
theorem cold_ratios (hχ : 0 ≤ χ) (hL : 0 < L)
    (hu : ∀ᶠ κ in 𝓝[>] (0:ℝ), u κ ∈ kineticDomain κ)
    (ht : Tendsto (fun κ => cutoff κ (u κ)) (𝓝[>] (0:ℝ)) (𝓝 L)) :
    let A := ∫ q in (0:ℝ)..L, sigma q ^ 3
    let B := ∫ q in (0:ℝ)..L, sigma q
    let C := ∫ q in (0:ℝ)..L, (sigma q)⁻¹
    Tendsto (fun κ => kineticW κ χ (u κ)) (𝓝[>] (0:ℝ)) (𝓝 (A/(3*(A+B)))) ∧
    Tendsto (fun κ => kineticSlope κ χ (u κ)) (𝓝[>] (0:ℝ)) (𝓝 ((4*A/3+B)/(4*A+5*B+C))) := by
  intro A B C
  have ha : 0 < A := intervalIntegral.integral_pos hL (continuous_sigma.pow 3).continuousOn
    (fun q hq => (pow_pos (sigma_pos _ hq.1) _).le) ⟨L, ⟨hL.le,le_rfl⟩, pow_pos (sigma_pos L hL) _⟩
  have hb : 0 ≤ B := intervalIntegral.integral_nonneg hL.le (fun _ _ => Real.sqrt_nonneg _)
  have hc : 0 ≤ C := intervalIntegral.integral_nonneg hL.le
    (fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _))
  have ta : Tendsto (fun κ => momentA κ χ (u κ)) (𝓝[>] (0:ℝ)) (𝓝 A) :=
    cold_weight (fun q => sigma q ^ 3) hχ hL ((continuous_sigma.pow 3).intervalIntegrable _ _) hu ht
  have tb : Tendsto (fun κ => momentB κ χ (u κ)) (𝓝[>] (0:ℝ)) (𝓝 B) :=
    cold_weight sigma hχ hL (continuous_sigma.intervalIntegrable _ _) hu ht
  have tc : Tendsto (fun κ => momentC κ χ (u κ)) (𝓝[>] (0:ℝ)) (𝓝 C) := by
    have hi := intervalIntegrable_inv_sigma (L+1) (by linarith)
    simp only [one_div] at hi
    simpa only [momentC, div_eq_mul_inv] using cold_weight (fun q => (sigma q)⁻¹) hχ hL hi hu ht
  exact ⟨ta.div ((ta.add tb).const_mul 3) (by positivity),
    (((ta.const_mul 4).div_const 3).add tb).div (((ta.const_mul 4).add (tb.const_mul 5)).add tc)
      (by positivity)⟩

/-- At fixed positive support endpoint L this reparametrization is admissible. -/
def coldU (κ L : ℝ) : ℝ := L / ((L+1) * κ)

theorem coldU_spec {κ : ℝ} (hk : 0 < κ) (hL : 0 < L) :
    coldU κ L ∈ kineticDomain κ ∧ cutoff κ (coldU κ L) = L := by
  have he : 1 - κ * coldU κ L = 1 / (L+1) := by
    unfold coldU
    field_simp
    ring
  refine ⟨⟨by unfold coldU; positivity, he.symm ▸ (by positivity : 0 < 1 / (L+1))⟩, ?_⟩
  unfold cutoff beta
  rw [he]
  unfold coldU
  field_simp

theorem cutoff_strictMono {κ : ℝ} (hk : 0 < κ) :
    StrictMonoOn (cutoff κ) (kineticDomain κ) := by
  intro u hu v hv huv
  unfold cutoff beta
  have hdu := hu.2
  have hdv := hv.2
  field_simp
  nlinarith

end KineticCMP.Sharp
