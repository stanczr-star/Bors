import KineticCMP.Comparison
import KineticCMP.Rational
import KineticCMP.Bracket

/-!
# Certified enclosures and the law k = 2/5

Both bounds follow from rational polynomial certificates. No numerical
root finder is used. The displayed decimals denote exact rational numbers.
-/
open Set
namespace KineticCMP.Sharp

theorem M_enclosure : 31/4 < M ∧ M < 3877/500 :=
  ⟨rational_certificate vStar_mem, bracket_upper (v := vStar) (fun _ hz hne => min_strict hz hne)⟩

/-- Rational enclosures for both roots of the exact comparison condition. -/
theorem k_enclosure :
    kMinus M ∈ Ioo (0.38457:ℝ) 0.38565 ∧ kPlus M ∈ Ioo (0.86435:ℝ) 0.86676 := by
  obtain ⟨hl,hu⟩ := M_enclosure
  have hd : 0 ≤ (M-4)^2 - 12 := by nlinarith
  have h := Real.sq_sqrt hd
  have hp := Real.sqrt_nonneg ((M-4)^2-12)
  unfold kMinus kPlus
  rw [mem_Ioo,mem_Ioo]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · have hs : Real.sqrt ((M-4)^2-12) < M-4-6*(38457/100000) := by nlinarith
    norm_num
    linarith
  · have hs : M-4-6*(38565/100000) < Real.sqrt ((M-4)^2-12) := by nlinarith
    norm_num
    linarith
  · have hs : 6*(86435/100000)+4-M < Real.sqrt ((M-4)^2-12) := by nlinarith
    norm_num
    linarith
  · have hs : Real.sqrt ((M-4)^2-12) < 6*(86676/100000)+4-M := by nlinarith
    norm_num
    linarith

theorem two_fifths : Dominates (2/5) := by
  have hk : (0:ℝ) < 2/5 := by norm_num
  apply (uniform_comparison_iff hk).mpr
  apply (interval_iff hk M_bounds.1).mp
  exact le_trans (by norm_num) (rational_bound vStar_mem).le

end KineticCMP.Sharp
