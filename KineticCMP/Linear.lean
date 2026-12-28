import RARTOVBase

/-!
# Algebra of the comparison interval

The ray y = 3x gives a quadratic constraint on k. For a strict inequality
at this ray, monotonicity extends the comparison to all
other rays of the physical wedge whenever w ≤ k.
-/
noncomputable section

open Set RARTOV

namespace KineticCMP.Sharp

def kMinus (M : ℝ) : ℝ := (M-4-Real.sqrt ((M-4)^2-12))/6
def kPlus (M : ℝ) : ℝ := (M-4+Real.sqrt ((M-4)^2-12))/6

variable {k M w a x y : ℝ}

private theorem disc_pos (hl : 4+2*Real.sqrt 3 < M) : 0 < (M-4)^2-12 := by
  have ht := Real.sqrt_nonneg 3
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
    mul_pos (show 0 < M-4-2*Real.sqrt 3 by linarith)
      (show 0 < M-4+2*Real.sqrt 3 by linarith)]

theorem endpoints (hl : 4+2*Real.sqrt 3 < M) (hu : M < 8) :
    1/3 < kMinus M ∧ kMinus M < kPlus M ∧ kPlus M < 1 := by
  have hd := disc_pos hl
  have h := Real.sq_sqrt hd.le
  have ht : 1 < Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hp := Real.sqrt_pos.mpr hd
  have h1 : Real.sqrt ((M-4)^2-12) < M-6 := by nlinarith
  have h2 : Real.sqrt ((M-4)^2-12) < 10-M := by nlinarith
  unfold kMinus kPlus
  constructor
  · linarith
  constructor <;> linarith

theorem interval_iff (hk : 0 < k) (hl : 4+2*Real.sqrt 3 < M) :
    (1+k)*(1+3*k)/k ≤ M ↔ k ∈ Icc (kMinus M) (kPlus M) := by
  have hd := disc_pos hl
  have hs := Real.sq_sqrt hd.le
  have hm := Real.sqrt_nonneg ((M-4)^2-12)
  rw [div_le_iff₀ hk, mem_Icc]
  unfold kMinus kPlus
  constructor
  · intro h
    constructor
    · by_contra! hne
      nlinarith only [h, hs, mul_pos
        (show 0 < M-4-6*k-Real.sqrt ((M-4)^2-12) by linarith)
        (show 0 < M-4-6*k+Real.sqrt ((M-4)^2-12) by linarith)]
    · by_contra! hne
      nlinarith only [h, hs, mul_pos
        (show 0 < 6*k-(M-4)-Real.sqrt ((M-4)^2-12) by linarith)
        (show 0 < 6*k-(M-4)+Real.sqrt ((M-4)^2-12) by linarith)]
  · rintro ⟨hleft,hright⟩
    nlinarith only [hs,mul_nonneg
      (show 0 ≤ 6*k-(M-4)+Real.sqrt ((M-4)^2-12) by linarith)
      (show 0 ≤ (M-4)-6*k+Real.sqrt ((M-4)^2-12) by linarith)]

/-- For w ≤ k the top ray is the most restrictive ray. This argument
retains a strict inequality right up to y = 3x. -/
theorem strict_field (hk : 0 < k) (hw : 0 < w) (ha : 0 < a) (hwk : w ≤ k)
    (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioc (0:ℝ) (3*x))
    (he : (1+k)*(1+3*k)/k < (1+w)*(1+3*w)/a) :
    nonlinearField w a x y < linearField k x y := by
  have hx0 := hx.1
  have hy0 := hy.1
  have hden := sub_pos.mpr hx.2
  have hxy : 0 < x + k * y := by positivity
  have h13 : 0 < 1 + 3 * k := by positivity
  rw [div_lt_div_iff₀ hk ha] at he
  have hbase : a * (1+k) * (x+k*y) < k * (1+w) * (x+w*y) := by
    apply (mul_lt_mul_iff_of_pos_right h13).mp
    have hl := mul_lt_mul_of_pos_right he hxy
    have hr := mul_le_mul_of_nonneg_left (wedge_cross_comparison k w x y hwk hy.2)
      (show 0 ≤ k*(1+w) by positivity)
    linarith only [hl, hr]
  unfold nonlinearField linearField
  apply mul_lt_mul_of_pos_left _ hy0
  apply sub_lt_sub_left
  rw [div_mul_div_comm, div_mul_div_comm, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_right hbase hden]

/-- A single point on the top ray is sufficient for necessity. -/
theorem test_field (hk : 0 < k) (ha : 0 < a)
    (he : nonlinearField w a (1/2) (3/2) ≤ linearField k (1/2) (3/2)) :
    (1+k)*(1+3*k)/k ≤ (1+w)*(1+3*w)/a := by
  unfold nonlinearField linearField at he
  field_simp at he
  rw [div_le_div_iff₀ hk ha]
  linarith only [he]

end KineticCMP.Sharp
