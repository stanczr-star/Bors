import KineticCMP.ColdMoments
import KineticCMP.Filled
import KineticCMP.Lower

/-!
# Sharpness within the cutoff family

Here χ stays fixed. At each κ the central cutoff is chosen by the
prescribed pressure ratio, with no error in that ratio. Comparison
with two fixed support endpoints then determines the limit of the
moving endpoint and therefore the limiting slope.
-/

noncomputable section
open RARTOV.AppendixB Filter Set
open scoped Topology
namespace KineticCMP.Sharp

variable {χ L w v : ℝ} {u : ℝ → ℝ}

/-- Approach to the pressure ratio and slope of a filled ball, for
any family whose upper energy endpoint converges to L. -/
theorem cold_ball (hχ : 0 ≤ χ) (hL : 0 < L)
    (hu : ∀ᶠ κ in 𝓝[>] (0:ℝ), u κ ∈ kineticDomain κ)
    (ht : Tendsto (fun κ => cutoff κ (u κ)) (𝓝[>] (0:ℝ)) (𝓝 L)) :
    Tendsto (fun κ => kineticW κ χ (u κ)) (𝓝[>] (0:ℝ)) (𝓝 ((Q (speed L)-3)/3)) ∧
    Tendsto (fun κ => kineticSlope κ χ (u κ)) (𝓝[>] (0:ℝ)) (𝓝 (speed L/3)) := by
  obtain ⟨ta,tb⟩ := cold_ratios hχ hL hu ht
  obtain ⟨ha,hb⟩ := filled_ratios hL
  rw [← ha, ← hb]
  simpa only [add_sub_cancel_left, mul_div_cancel_left₀ _ (by norm_num : (3:ℝ) ≠ 0)]
    using And.intro ta tb

private theorem fixed_endpoint (hχ : 0 ≤ χ) (hL : 0 < L) :
    Tendsto (fun κ => kineticW κ χ (coldU κ L)) (𝓝[>] (0:ℝ)) (𝓝 ((Q (speed L)-3)/3)) := by
  refine (cold_ball (u := fun κ => coldU κ L) hχ hL ?_ ?_).1
  · filter_upwards [self_mem_nhdsWithin] with κ (hk : 0 < κ)
    exact (coldU_spec hk hL).1
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with κ (hk : 0 < κ)
    exact (coldU_spec hk hL).2.symm

private theorem fixed_order {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (Q (speed a)-3)/3 < (Q (speed b)-3)/3 := by
  have hb := ha.trans hab
  have hi := speed_strictMono (show a ∈ Ici (0:ℝ) from ha.le)
    (show b ∈ Ici (0:ℝ) from hb.le) hab
  have he := Q_strictMono (Ioo_subset_Icc_self (speed_mem ha)) (Ioo_subset_Icc_self (speed_mem hb)) hi
  linarith

/-- Bracketing the endpoint by fixed support energies. -/
private theorem moving_endpoint (hχ : 0 ≤ χ) (hL : 0 < L)
    (hw : Q (speed L) = 3 + 3*w)
    (hu : ∀ᶠ κ in 𝓝[>] (0:ℝ), u κ ∈ kineticDomain κ ∧ kineticW κ χ (u κ) = w) :
    Tendsto (fun κ => cutoff κ (u κ)) (𝓝[>] (0:ℝ)) (𝓝 L) := by
  have he : (Q (speed L)-3)/3 = w := by linarith
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b,hb,hbL⟩ := exists_between (max_lt ha hL)
    have hbp : 0 < b := (max_lt_iff.mp hb).2
    have hbw := fixed_order hbp hbL
    rw [he] at hbw
    filter_upwards [self_mem_nhdsWithin, hu,
      (fixed_endpoint hχ hbp).eventually (gt_mem_nhds hbw)] with κ (hk : 0 < κ) hd h
    obtain ⟨hc,heq⟩ := coldU_spec hk hbp
    have hlt : coldU κ b < u κ := (kineticW_strictMono hk hχ).lt_iff_lt hc hd.1 |>.mp (hd.2.symm ▸ h)
    have hcb := cutoff_strictMono hk hc hd.1 hlt
    rw [heq] at hcb
    exact (max_lt_iff.mp hb).1.trans hcb
  · intro b hb
    have hbp := hL.trans hb
    have hbw := fixed_order hL hb
    rw [he] at hbw
    filter_upwards [self_mem_nhdsWithin, hu,
      (fixed_endpoint hχ hbp).eventually (lt_mem_nhds hbw)] with κ (hk : 0 < κ) hd h
    obtain ⟨hc,heq⟩ := coldU_spec hk hbp
    have hlt : u κ < coldU κ b := (kineticW_strictMono hk hχ).lt_iff_lt hd.1 hc |>.mp (hd.2.symm ▸ h)
    have hcb := cutoff_strictMono hk hd.1 hc hlt
    rwa [heq] at hcb

/-- At every positive κ the selected cutoff realizes w exactly. -/
theorem cold_family (hχ : 0 ≤ χ) (hv : v ∈ Ioo (0:ℝ) 1) (hw : Q v = 3 + 3*w) :
    ∃ u : ℝ → ℝ, (∀ κ : ℝ, 0 < κ → u κ ∈ kineticDomain κ ∧ kineticW κ χ (u κ) = w) ∧
      Tendsto (fun κ => kineticSlope κ χ (u κ)) (𝓝[>] (0:ℝ)) (𝓝 (v/3)) := by
  obtain ⟨L,hL,hLv⟩ := speed_surj hv
  have hw' : w ∈ Ioo (0:ℝ) (1/3) := by
    have hq := Q_mem hv
    constructor <;> linarith [hq.1,hq.2]
  have hs : ∀ κ : ℝ, ∃ z, 0 < κ → z ∈ kineticDomain κ ∧ kineticW κ χ z = w := by
    intro κ
    by_cases hk : 0 < κ
    · obtain ⟨z,hz,_⟩ := kineticW_param hk hχ hw'
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun h => False.elim (hk h)⟩
  choose u hu using hs
  have ht : ∀ᶠ κ in 𝓝[>] (0:ℝ), u κ ∈ kineticDomain κ ∧ kineticW κ χ (u κ) = w := by
    filter_upwards [self_mem_nhdsWithin] with κ (hk : 0 < κ)
    exact hu κ hk
  refine ⟨u,hu,?_⟩
  rw [← hLv] at hw ⊢
  exact (cold_ball hχ hL (ht.mono fun _ h => h.1) (moving_endpoint hχ hL hw ht)).2

/-- The upper slope is approachable at fixed χ and exactly fixed w. -/
theorem cold_approach (hχ : 0 ≤ χ) (hv : v ∈ Ioo (0:ℝ) 1) (hw : Q v = 3 + 3*w) :
    ∃ u : ℝ → ℝ, (∀ᶠ κ in 𝓝[>] (0:ℝ), u κ ∈ kineticDomain κ ∧ kineticW κ χ (u κ) = w) ∧
      Tendsto (fun κ => kineticSlope κ χ (u κ)) (𝓝[>] (0:ℝ)) (𝓝 (v/3)) := by
  obtain ⟨u,hu,ht⟩ := cold_family hχ hv hw
  refine ⟨u,?_,ht⟩
  filter_upwards [self_mem_nhdsWithin] with κ (hk : 0 < κ)
  exact hu κ hk

end KineticCMP.Sharp
