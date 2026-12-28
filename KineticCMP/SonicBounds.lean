import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dilute estimates for the rescaled-density nullcline

Here H is dimensionless enthalpy, b = 4a/(1+w), B = db/dH, W = dw/dH.
The rational bounds below give one convenient open neighbourhood of the
limiting coefficients in (2.13). They do not specify a numerical upper bound
on central enthalpy independently of the microscopic parameters.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace KineticCMP

/-- Sufficient local conditions for the two strict signs in Section 9. -/
structure Dilute (H b w B W : ℝ) : Prop where
  hH : 0 < H
  hb : 0 < b
  hw : 0 ≤ w
  hsmall : H < 1 / 1000
  hlower : 159 / 100 * H < b
  hupper : b < 161 / 100 * H
  hratio : w < 1 / 1000
  hbder : 159 / 100 < B
  hwder : W < 1

/-- A common enthalpy interval follows from the four one-sided limits.
In particular, one may take any smaller positive central enthalpy. -/
theorem dilute_threshold {b w B W : ℝ → ℝ}
    (hb : Tendsto (fun H => b H / H) (𝓝[>] (0:ℝ)) (𝓝 (8/5)))
    (hw : Tendsto (fun H => w H / H) (𝓝[>] (0:ℝ)) (𝓝 (2/7)))
    (hB : Tendsto B (𝓝[>] (0:ℝ)) (𝓝 (8/5)))
    (hW : Tendsto W (𝓝[>] (0:ℝ)) (𝓝 (2/7))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ H : ℝ, 0 < H → H < ε → Dilute H (b H) (w H) (B H) (W H) := by
  have he : ∀ᶠ H in 𝓝[>] (0 : ℝ), Dilute H (b H) (w H) (B H) (W H) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000)),
      hb.eventually (Ioi_mem_nhds (by norm_num : (159 : ℝ) / 100 < 8 / 5)),
      hb.eventually (Iio_mem_nhds (by norm_num : (8 : ℝ) / 5 < 161 / 100)),
      hw.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2 / 7)),
      hw.eventually (Iio_mem_nhds (by norm_num : (2 : ℝ) / 7 < 1)),
      hB.eventually (Ioi_mem_nhds (by norm_num : (159 : ℝ) / 100 < 8 / 5)),
      hW.eventually (Iio_mem_nhds (by norm_num : (2 : ℝ) / 7 < 1))]
        with H hH hsmall hl hu hw0 hw1 hB0 hW1
    change 0 < H at hH
    change H < 1 / 1000 at hsmall
    have hl' : 159 / 100 * H < b H := (lt_div_iff₀ hH).mp hl
    have hu' : b H < 161 / 100 * H := (div_lt_iff₀ hH).mp hu
    have hw0' : 0 * H < w H := (lt_div_iff₀ hH).mp hw0
    have hw1' : w H < 1 * H := (div_lt_iff₀ hH).mp hw1
    exact ⟨hH, by linarith only [hH, hl'], by linarith only [hw0'], hsmall, hl', hu',
      by linarith only [hsmall, hw1'], hB0, hW1⟩
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  exact ⟨ε, hε, fun _ hH hlt => hsub ⟨hH, hlt⟩⟩

/-- On the prospective boundary t + 9η/10 = 1, the t component points
inward. The restriction on H is used only there, where η < 10/9. -/
theorem sector_pos {H b w B W t η x : ℝ}
    (hd : Dilute H b w B W) (ht : 0 < t) (ht3 : t < 3) (he : 0 < η)
    (hx : x = 2*H*η) (hx1 : x < 1) (hs : t + 9/10*η = 1) :
    0 < t*(3-t-4*H/b*(η*(1+w*t)/(1-x))) := by
  have he' : η < 10/9 := by linarith only [ht, hs]
  have hx' : x < 1/100 := by
    have h := mul_lt_mul_of_pos_right hd.hsmall he
    linarith only [hx, he', h]
  have hw' : w*t < 3/1000 := by
    linarith only [ht3, mul_lt_mul_of_pos_right hd.hratio ht]
  have hd1 : 0 < 1-x := sub_pos.mpr hx1
  have hq : 4*H/b < 51/20 := by
    apply (div_lt_iff₀ hd.hb).mpr
    linarith only [hd.hlower, hd.hH]
  have hr : (1+w*t)/(1-x) < 1015/1000 := by
    apply (div_lt_iff₀ hd1).mpr
    linarith only [hx', hw']
  have hu : 4*H/b * ((1+w*t)/(1-x)) < 13/5 := by
    have hr0 := div_pos (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hd.hw ht.le)) hd1
    linarith only [mul_lt_mul_of_pos_right hq hr0, hr]
  have hq' := mul_lt_mul_of_pos_left hu he
  apply mul_pos ht
  rw [mul_div_assoc η, mul_left_comm (4*H/b) η]
  linarith only [hq', hs, he']

/-- The sonic defect has strictly positive derivative divided by x on
its zero set inside the invariant sector. This is the sign in (9.5). -/
theorem cross_pos {H b w B W t η x : ℝ}
    (hd : Dilute H b w B W) (ht : 0 < t) (ht3 : t < 3) (he : 0 < η)
    (hx : x = 2*H*η) (_hx1 : x < 1) (hs : 1 < t + 9/10*η)
    (hz : x*(1+w*t) = b*(1-x)) :
    0 < (1+b)*(t-1)+B/2*(1+w*t)-b*W/2*t := by
  have hx0 : 0 < x := by rw [hx]; exact mul_pos (mul_pos (by norm_num) hd.hH) he
  have hwt := mul_nonneg hd.hw ht.le
  have hclip : b * (1-x) < b := by
    exact (mul_lt_of_lt_one_right hd.hb (by linarith only [hx0]))
  have hxb : x < b := by
    linarith only [mul_nonneg hx0.le hwt, hz, hclip]
  have hη : η < 161/200 := by
    apply (mul_lt_mul_iff_right₀ hd.hH).mp
    linarith only [hx, hxb, hd.hupper]
  have ht' : 1/4 < t := by linarith only [hs,hη]
  have hb' : b < 1/100 := by linarith only [hd.hupper, hd.hsmall]
  have hB0 : 0 < B := by linarith only [hd.hbder]
  have hbw : b*W < b := mul_lt_of_lt_one_right hd.hb hd.hwder
  have hbt : b*t < 3/100 := by
    linarith only [ht3, mul_lt_mul_of_pos_right hb' ht]
  have hlast : b*W*t < 3/100 :=
    (mul_lt_mul_of_pos_right hbw ht).trans hbt
  linarith only [ht', hd.hbder, hb', hlast, mul_nonneg hB0.le hwt, mul_pos hd.hb ht]

end KineticCMP
