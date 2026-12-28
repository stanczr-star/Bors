import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The rational compactness barrier

Section 6 of the kinetic CMP manuscript.  The phase coordinates are
`l = x / (1 - x)` and `t = y / x`.  The only constitutive input to
`graph_lt` is the weak differential inequality for the barotrope.
-/

noncomputable section
namespace KineticCMP

set_option maxHeartbeats 1500000

/-- Pressure coefficient in the equation for the ray variable. -/
def B (w a t : ℝ) : ℝ := (1+w)*(1+w*t)/(2*a)

/-- Lower bound obtained on replacing the slope by its allowed maximum. -/
theorem ray_raw {w a t : ℝ} (ht : 0 ≤ t) (hw : 0 < w) (ha : 0 < a)
    (hs : a ≤ 3*w*(1+w)/(1+9*w)) :
    ((9+t)*w + 1 + 9*t*w^2)/(6*w) ≤ B w a t := by
  have he := (le_div_iff₀ (by positivity : 0 < 1+9*w)).mp hs
  have hm := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 1+w*t)
  unfold B
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hm]

/-- First branch of the sonic envelope (6.2). -/
theorem ray_inner {w a t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hw : 0 < w) (hw3 : w ≤ 1/3) (ha : 0 < a)
    (hs : a ≤ 3*w*(1+w)/(1+9*w)) :
    2 + 2*t/3 ≤ B w a t := by
  apply le_trans _ (ray_raw ht hw ha hs)
  rw [le_div_iff₀ (by positivity)]
  have he := mul_nonneg (show 0 ≤ 1-3*w by linarith)
    (show 0 ≤ 1-3*t*w by nlinarith)
  nlinarith only [he]

/-- Second branch of the sonic envelope (6.2), via an exact square. -/
theorem ray_outer {w a t : ℝ} (ht : 0 ≤ t) (hw : 0 < w) (ha : 0 < a)
    (hs : a ≤ 3*w*(1+w)/(1+9*w)) :
    (9+t+6*Real.sqrt t)/6 ≤ B w a t := by
  apply le_trans _ (ray_raw ht hw ha hs)
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  have he := congrArg (fun z : ℝ => z*w^2) (Real.sq_sqrt ht)
  nlinarith only [he, sq_nonneg (3*w*Real.sqrt t - 1)]

/-- A rational minorant of the square-root envelope. -/
def B0 (t : ℝ) : ℝ := 3/2 + t/6 + 4*t*(1+t)/(1+6*t+t^2)

theorem B0_le {w a t : ℝ} (ht : 0 ≤ t) (hw : 0 < w) (ha : 0 < a)
    (hs : a ≤ 3*w*(1+w)/(1+9*w)) : B0 t ≤ B w a t := by
  apply le_trans _ (ray_outer ht hw ha hs)
  have he (v : ℝ) (hv : 0 ≤ v) :
      4*v^2*(1+v^2)/(1+6*v^2+(v^2)^2) ≤ v := by
    rw [div_le_iff₀ (by positivity)]
    have hp : 0 ≤ v*(v-1)^4 := by positivity
    nlinarith only [hp]
  have hroot : 4*t*(1+t)/(1+6*t+t^2) ≤ Real.sqrt t := by
    simpa only [Real.sq_sqrt ht] using he (Real.sqrt t) (Real.sqrt_nonneg t)
  unfold B0
  linarith only [hroot]

theorem B_one {w a : ℝ} (hw : 0 < w) (ha : 0 < a)
    (hs : a ≤ 3*w*(1+w)/(1+9*w)) : 2 < B w a 1 := by
  exact lt_of_lt_of_le (by norm_num [B0]) (B0_le (by norm_num) hw ha hs)

/-- The graph in (1.7), before extension by the constant value at one. -/
def Z (t : ℝ) : ℝ := (3-t)*(16*t-7)/(6*t*(t+2))

/-- The derivative of the unextended rational graph. -/
def Zp (t : ℝ) : ℝ := -(29*t^2-14*t-14)/(2*t^2*(t+2)^2)

theorem Z_one : Z 1 = 1 := by norm_num [Z]
theorem Z_three : Z 3 = 0 := by norm_num [Z]

theorem Z_pos {t : ℝ} (ht : 1 ≤ t) (ht3 : t < 3) : 0 < Z t := by
  have hp : 0 < t := by linarith
  exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)

theorem Z_deriv {t : ℝ} (ht : 1 ≤ t) : HasDerivAt Z (Zp t) t := by
  have hp : 0 < t := by linarith
  have hi := hasDerivAt_id t
  have hn := ((hasDerivAt_const t (3 : ℝ)).sub hi).mul ((hi.const_mul 16).sub_const 7)
  have hd := (hi.const_mul 6).mul (hi.add_const 2)
  have h := hn.div hd (by change 6*t*(t+2) ≠ 0; positivity)
  convert h using 1 <;> try rfl
  unfold Zp
  simp only [Pi.mul_apply, Pi.sub_apply, id_eq]
  field_simp
  ring

theorem Zp_neg {t : ℝ} (ht : 1 ≤ t) : Zp t < 0 := by
  have hp : 0 < t := by linarith
  have hn : 0 < 29*t^2-14*t-14 := by nlinarith [sq_nonneg (t-1)]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hn) (by positivity)

/-- The graph decreases, so an outward drop in density increases the barrier. -/
theorem Z_anti : AntitoneOn Z (Set.Ici (1:ℝ)) := by
  intro u hu t ht hut
  change 1 ≤ u at hu
  change 1 ≤ t at ht
  have hu0 : 0 < u := by linarith
  have ht0 : 0 < t := by linarith
  have hp : 0 ≤ 29*t*u-7*t-7*u-14 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu)]
  apply sub_nonneg.mp
  rw [show Z u - Z t = (t-u)*(29*t*u-7*t-7*u-14)/(2*t*u*(t+2)*(u+2)) by
    unfold Z
    field_simp
    ring]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hut) hp) (by positivity)

theorem Z_le_one {t : ℝ} (ht : 1 ≤ t) : Z t ≤ 1 :=
  (Z_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht).trans_eq Z_one

/-- Near a first contact at the kink, the untruncated graph provides a
smooth upper test for the truncated graph. -/
theorem Z_max_le {t : ℝ} (ht : 21/22 ≤ t) : Z (max 1 t) ≤ Z t := by
  rcases le_total 1 t with h|h
  · rw [max_eq_right h]
  rw [max_eq_left h, Z_one]
  have hp : 0 < t := by linarith
  unfold Z
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 22*t-21 by linarith)]

/-- The factor satisfying Z(t) g(t) = 3 − t. -/
def g (t : ℝ) : ℝ := 6*t*(t+2)/(16*t-7)

theorem Z_mul_g {t : ℝ} (ht : 1 ≤ t) : Z t * g t = 3-t := by
  have hp : 0 < t := by linarith
  have hn : t*16-7 ≠ 0 := by linarith
  unfold Z g
  field_simp [hn]

/-- Positive inward-pointing factor of Lemma 6.2. -/
def K (t : ℝ) : ℝ := -Zp t * t * (B0 t - g t) - (1+Z t)*(t-1)

def P7 (u : ℝ) : ℝ :=
  288-1408*u+5822*u^2+1257*u^3-6068*u^4+19*u^5+1616*u^6+320*u^7

/-- Exact positivity certificate on the whole half-line, via two completed squares. -/
theorem P7_pos {u : ℝ} (hu : 0 ≤ u) : 0 < P7 u := by
  have he : P7 u =
      ((2000*u-704)^2+80384)/2000 +
      u^2 * (((1616*u^2-2394)^2+445116)/1616) +
      u^2 * (297*u+19*u^3+320*u*(u-1)^2*(u^2+2*u+3)) := by
    unfold P7
    ring
  rw [he]
  positivity

theorem K_identity {t : ℝ} (ht : 1 ≤ t) :
    12*t*(t+2)^2*(16*t-7)*(1+6*t+t^2)*K t = P7 (t-1) := by
  have hp : 0 < t := by linarith
  have hn : t*16-7 ≠ 0 := by linarith
  unfold K Zp Z B0 g P7
  field_simp [hn]
  ring

theorem K_pos {t : ℝ} (ht : 1 ≤ t) : 0 < K t := by
  have hp : 0 < t := by linarith
  have hn : 0 < 16*t-7 := by linarith
  have hm := P7_pos (sub_nonneg.mpr ht)
  rw [← K_identity ht] at hm
  exact pos_of_mul_pos_right hm (by positivity)

/-- Coefficient of the graph defect in the differential inequality. -/
def D (l t : ℝ) : ℝ := (1+l+Z t)*(t-1)+Zp t*t*B0 t

theorem D_neg : D 0 3 < 0 := by norm_num [D, Z, Zp, B0]

theorem D_cont : ContinuousAt (fun p : ℝ × ℝ => D p.1 p.2) (0,3) := by
  unfold D Z Zp B0
  fun_prop (disch := norm_num)

/-- Decompose the comparison field into its term proportional to the
defect and the strictly inward term. -/
theorem graph_identity {l t : ℝ} (ht : 1 ≤ t) :
    l*(1+l)*(t-1) - Zp t * (t*(3-t-l*B0 t)) = D l t * (l-Z t) - Z t*K t := by
  unfold D K
  rw [← Z_mul_g ht]
  ring

/-- Strict differential inequality on every ray where compactness is
nondecreasing.  This includes the diagonal t = 1. -/
theorem graph_lt {l t w a : ℝ} (hl : 0 < l) (ht : 1 ≤ t) (ht3 : t < 3)
    (hw : 0 < w) (ha : 0 < a) (hs : a ≤ 3*w*(1+w)/(1+9*w)) :
    l*(1+l)*(t-1) - Zp t * (t*(3-t-l*B w a t)) < D l t * (l-Z t) := by
  have ht0 : 0 ≤ t := by linarith
  have hc := mul_le_mul_of_nonneg_left (B0_le ht0 hw ha hs) hl.le
  have hd := mul_le_mul_of_nonneg_left (sub_le_sub_left hc (3-t)) ht0
  have he := mul_le_mul_of_nonpos_left hd (Zp_neg ht).le
  apply lt_of_le_of_lt (sub_le_sub_left he (l*(1+l)*(t-1)))
  rw [graph_identity ht]
  exact sub_lt_self _ (mul_pos (Z_pos ht ht3) (K_pos ht))

end KineticCMP
