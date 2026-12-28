import KineticCMP.StarComparison
import KineticCMP.Enclosure

/-!
# Statements at a fixed pressure ratio and on open rays

The infimum used in the proof of Theorem 4.2 is taken over states
satisfying the exact ratio constraint. The closed interval of laws remains
unchanged when comparison is required only on the open physical wedge.
-/

noncomputable section
namespace KineticCMP.Sharp

open Set Filter RARTOV.AppendixB
open RARTOV (linearField nonlinearField)
open scoped Topology

/-- At fixed w and fixed χ the sharp ray coefficient is L(v)/v. -/
theorem fixed_ray_infimum {w χ : ℝ} (hχ : 0 ≤ χ) (hw : w ∈ Ioo (0:ℝ) (1/3)) :
    let v := V (3+3*w)
    IsGLB (ray w '' slopesAt χ w) (L v/v) := by
  dsimp only
  obtain ⟨hv,he⟩ := ball_for_ratio hw
  constructor
  · rintro b ⟨a,⟨k,z,hk,hz,h,rfl⟩,rfl⟩
    rw [← ray_ball he]
    have ha := (state_bounds hk hχ hz).2
    have hu := (sharp_slope hk hχ hz).2.1
    rw [h] at hu
    have hw0 := hw.1
    exact (div_lt_div_of_pos_left (by positivity) ha hu).le
  · intro b hb
    obtain ⟨f,hf,ht⟩ := ray_limit hχ hv he
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
    exact hb ⟨_,⟨k,f k,hk,(hf k hk).1,(hf k hk).2,rfl⟩,by rw [(hf k hk).2]⟩

/-- Strict comparison on the open wedge is equivalent to weak comparison
on the wedge including the top ray. -/
theorem strict_open_iff {k χ : ℝ} (hk : 0 < k) (hχ : 0 ≤ χ) :
    (∀ κ u : ℝ, 0 < κ → u ∈ kineticDomain κ →
      ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) (3*x),
      nonlinearField (kineticW κ χ u) (kineticSlope κ χ u) x y < linearField k x y) ↔
      k ∈ Icc (kMinus M) (kPlus M) := by
  refine ⟨?_,fun h _ _ hc hz _ hx _ hy => comparison_strict h hc hχ hz hx ⟨hy.1,hy.2.le⟩⟩
  intro h
  by_contra hn
  obtain ⟨c,z,y,hc,hz,hy,he⟩ := outside_fails hk hn hχ zero_lt_one
  exact he.not_ge (h c z hc.1 hz (1/2) (by norm_num) y ⟨hy.1,by linarith [hy.2]⟩).le

/-- The two endpoint laws and the rational choice in Remark 4.3. -/
theorem admissible_laws : Dominates (kMinus M) ∧ Dominates (kPlus M) ∧ Dominates (2/5) := by
  obtain ⟨hl,hm,_⟩ := endpoint_order
  exact ⟨(uniform_comparison_iff (by linarith)).mpr (left_mem_Icc.mpr hm.le),
    (uniform_comparison_iff (by linarith)).mpr (right_mem_Icc.mpr hm.le),two_fifths⟩

end KineticCMP.Sharp
