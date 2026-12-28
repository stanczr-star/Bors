import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-!
Scalar comparison on a finite interval and from a limiting centre.
A left test avoids differentiating a maximum at the junction of two graphs.
-/
open Set Filter
open scoped Topology
noncomputable section
namespace KineticCMP

/-- A negative derivative forces strictly higher values just to the left. -/
theorem higher_left {f : ℝ → ℝ} {d s : ℝ}
    (h : HasDerivAt f d s) (hd : d < 0) :
    ∀ᶠ u in 𝓝[<] s, f s < f u := by
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp h).1
  filter_upwards [self_mem_nhdsWithin, hs.eventually (gt_mem_nhds hd)] with u hu hsl
  change u < s at hu
  change slope f s u < 0 at hsl
  rw [slope_def_field, div_neg_iff] at hsl
  rcases hsl with hsl | hsl
  · exact sub_pos.mp hsl.1
  · exact False.elim ((not_lt.mpr hu.le) (sub_pos.mp hsl.2))

/-- The first point on the proposed level cannot have greater values to its left. -/
theorem below_level {F : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn F (Icc a b)) (ha : F a < L)
    (hstep : ∀ s ∈ Ioc a b, F s = L → ∀ᶠ u in 𝓝[<] s, F s < F u) :
    F b < L := by
  by_contra! h
  have hclosed : IsClosed {s ∈ Icc a b | L ≤ F s} :=
    isClosed_Icc.isClosed_le continuousOn_const hc
  have hk := isCompact_Icc.of_isClosed_subset hclosed (fun _ hx => hx.1)
  obtain ⟨s, ⟨⟨ha', hb'⟩, hL⟩, hmin⟩ :=
    hk.exists_isLeast ⟨b, ⟨hab, le_rfl⟩, h⟩
  have hsa : a < s := ha'.lt_of_ne (by rintro rfl; exact ha.not_ge hL)
  have he : F s = L := by
    obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc ha'
      (hc.mono (Icc_subset_Icc_right hb')) (show L ∈ Icc (F a) (F s) from ⟨ha.le, hL⟩)
    have hsu : s ≤ u := hmin ⟨⟨hu.1, hu.2.trans hb'⟩, hu'.ge⟩
    rwa [le_antisymm hsu hu.2]
  have hev : ∀ᶠ u in 𝓝[<] s, a < u :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hsa)
  obtain ⟨u, ⟨hu, hlu⟩, hlt⟩ :=
    ((hev.and (hstep s ⟨hsa,hb'⟩ he)).and self_mem_nhdsWithin).exists
  change u < s at hlt
  exact hlt.not_ge (hmin ⟨⟨hu.le,hlt.le.trans hb'⟩,hL.trans hlu.le⟩)

/-- At the centre the defect need only tend to zero. A strictly inward
field at *all nonnegative levels* near the centre supplies entry. -/
theorem below_from_limit {F : ℝ → ℝ} {b : ℝ}
    (hc : ContinuousOn F (Iic b)) (hlim : Tendsto F atBot (𝓝 0))
    (hnear : ∀ᶠ s in atBot, 0 ≤ F s → ∀ᶠ u in 𝓝[<] s, F s < F u)
    (hstep : ∀ s ≤ b, F s = 0 → ∀ᶠ u in 𝓝[<] s, F s < F u) :
    F b < 0 := by
  obtain ⟨c, hnear'⟩ := eventually_atBot.mp hnear
  let a := min b c
  have hab : a ≤ b := min_le_left _ _
  have hac : a ≤ c := min_le_right _ _
  have hn : ∀ v ≤ a, F v ≤ 0 := by
    intro v hv
    by_contra! hp
    obtain ⟨u, hu, huv⟩ :=
      ((hlim.eventually (gt_mem_nhds hp)).and (eventually_lt_atBot v)).exists
    have H := below_level huv.le
      (hc.mono (fun _ ht => ht.2.trans (hv.trans hab))) (show F u < F v from hu)
      (fun s hs he => hnear' s (hs.2.trans (hv.trans hac)) (he ▸ hp.le))
    exact (lt_irrefl _ H)
  have hneg : F a < 0 := by
    refine (hn a le_rfl).lt_of_ne ?_
    intro hzero
    obtain ⟨u, hu, hua⟩ := ((hstep a hab hzero).and self_mem_nhdsWithin).exists
    change u < a at hua
    exact (hn u hua.le).not_gt (hzero ▸ hu)
  exact below_level hab (hc.mono fun _ hx => hx.2) hneg (fun s hs => hstep s hs.2)

end KineticCMP
