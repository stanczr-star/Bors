import KineticCMP.Interfaces

/-!
# A continuous vacuum endpoint after density jumps

Only the left mass equation is needed at an interior interface. The number
of interfaces may grow without bound as the vacuum surface is approached.
-/
open Set Filter
open scoped Topology
noncomputable section
namespace KineticCMP

/-- The strict compactness bound survives the vacuum limit. Use a fixed
intermediate level between a late interior value and one half. -/
theorem piecewise_surface {x y : ℝ → ℝ} {S V : ℝ}
    (path : ∀ s < S, XYReachable s (x s) (y s))
    (cont : ContinuousOn x (Iio S))
    (mass : ∀ s < S, HasDerivWithinAt x (y s - x s) (Iic s) s)
    (hx : Tendsto x (𝓝[<] S) (𝓝 V)) (hy : Tendsto y (𝓝[<] S) (𝓝 0)) :
    V < 1/2 ∧ V / (1-V) < Z (max 1 (0/V)) := by
  suffices hh : V < 1/2 by
    refine ⟨hh, ?_⟩
    rw [zero_div, max_eq_left (by norm_num : (0:ℝ) ≤ 1), Z_one,
      div_lt_iff₀ (by linarith : 0 < 1 - V)]
    linarith
  by_cases hv : 0 < V
  · have hlt : ∀ᶠ s in 𝓝[<] S, y s < x s := hy.eventually_lt hx hv
    obtain ⟨u, hu, h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hlt
    obtain ⟨v,huv,hvS⟩ := exists_between (show u < S from hu)
    obtain ⟨L,hvL,hL⟩ := exists_between ((path v hvS).bounds (le_refl (1/3))).half
    apply lt_of_le_of_lt _ hL
    apply le_of_tendsto hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hvS), self_mem_nhdsWithin]
      with s hvs hs
    have hsS : s < S := hs
    have hvs' : v < s := hvs
    apply le_of_lt
    apply below_level hvs'.le (cont.mono (fun _ hz => hz.2.trans_lt hsS)) hvL
    intro z hz _
    have hzS := hz.2.trans_lt hsS
    have sl := hasDerivWithinAt_iff_tendsto_slope.mp (mass z hzS)
    rw [Iic_sdiff_right] at sl
    have hneg : y z - x z < 0 := sub_neg.mpr (h ⟨huv.trans hz.1,hzS⟩)
    filter_upwards [self_mem_nhdsWithin, sl.eventually (gt_mem_nhds hneg)]
      with t ht ht'
    change t < z at ht
    change slope x z t < 0 at ht'
    rw [slope_def_field, div_neg_iff] at ht'
    rcases ht' with h1 | h2
    · exact sub_pos.mp h1.1
    · exact False.elim ((not_lt.mpr ht.le) (sub_pos.mp h2.2))
  · linarith

end KineticCMP
