import KineticCMP.Minimum

/-!
# The strict reciprocal-mean bound on a filled ball

In scaled momentum b, put R = 1−v+v b² and let m denote the target mean
squared speed. The derivative of (v b³ + m² b R)√R is the density kernel
times v(3+2m+3m²), plus the nonnegative square (v b²−m R)²/√R.
The latter term is positive at zero. This avoids endpoint singularities
and proves strictness directly in the variables used to define I.
-/

noncomputable section
open Set MeasureTheory
open scoped Interval
namespace KineticCMP.Sharp

private def prim (v m b : ℝ) : ℝ :=
  (v*b^3 + m^2*b*(1-v+v*b^2)) * Real.sqrt (1-v+v*b^2)

private def residual (v m b : ℝ) : ℝ :=
  (v*b^2 - m*(1-v+v*b^2))^2 / Real.sqrt (1-v+v*b^2)

private theorem rad_pos {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (b : ℝ) :
    0 < 1-v+v*b^2 :=
  add_pos_of_pos_of_nonneg (sub_pos.mpr hv.2) (mul_nonneg hv.1.le (sq_nonneg _))

private theorem residual_cont {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (m : ℝ) :
    Continuous (residual v m) := by
  unfold residual
  exact Continuous.div (by fun_prop) (by fun_prop)
    (fun b => (Real.sqrt_pos.mpr (rad_pos hv b)).ne')

private theorem prim_deriv {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (m b : ℝ) :
    HasDerivAt (prim v m)
      (v*(3+2*m+3*m^2) * (b^2 * Real.sqrt (1-v+v*b^2)) + residual v m b) b := by
  have hr : HasDerivAt (fun x : ℝ => 1-v+v*x^2) (2*v*b) b := by
    convert (((hasDerivAt_pow 2 b).const_mul v).const_add (1-v)) using 1
    norm_num
    ring
  have he := (((hasDerivAt_pow 3 b).const_mul v).add
    (((hasDerivAt_id' b).const_mul (m^2)).mul hr)).mul (hr.sqrt (rad_pos hv b).ne')
  convert he using 1
  · rfl
  simp only [Nat.cast_ofNat,Nat.reduceSub,Pi.mul_apply,Pi.add_apply]
  unfold residual
  have hp := Real.sqrt_pos.mpr (rad_pos hv b)
  generalize hs : Real.sqrt (1-v+v*b^2) = s at *
  have hs2 : s^2 = 1-v+v*b^2 := hs ▸ Real.sq_sqrt (rad_pos hv b).le
  field_simp
  ring_nf
  rw [hs2]
  ring

private theorem integrated_gap {v m : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (hm : 0 < m) :
    v * (3+2*m+3*m^2) * I v < v + m^2 := by
  have hr := residual_cont hv m
  have hp : 0 < ∫ b in (0:ℝ)..1, residual v m b := by
    apply intervalIntegral.integral_pos zero_lt_one hr.continuousOn
    · intro b _
      unfold residual
      positivity
    · refine ⟨0,left_mem_Icc.mpr zero_le_one, ?_⟩
      unfold residual
      have ht := sub_pos.mpr hv.2
      simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_sub, neg_sq]
      positivity
  have hi := ((show Continuous (fun b : ℝ => b^2 * Real.sqrt (1-v+v*b^2))
    by fun_prop).intervalIntegrable (μ := volume) 0 1).const_mul (v*(3+2*m+3*m^2))
  have hs := hr.intervalIntegrable (μ := volume) 0 1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun b _ => prim_deriv hv m b) (hi.add hs)
  rw [intervalIntegral.integral_add hi hs, intervalIntegral.integral_const_mul,
    show prim v m 0 = 0 by simp [prim],
    show prim v m 1 = v + m^2 by simp [prim] ] at he
  unfold I
  linarith only [hp,he]

/-- Equivalently, Q(v)/v > 3 + 1/(Q(v)−3). -/
theorem ball_gap {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    v * (3 * Q v - 8) < Q v * (Q v - 3) := by
  have hm := sub_pos.mpr (Q_mem hv).1
  have hi : I v * Q v = 1 := by
    unfold Q
    field_simp [(I_pos (Ioo_subset_Icc_self hv)).ne']
  have hb := mul_lt_mul_of_pos_right (integrated_gap hv hm) (Q_pos (Ioo_subset_Icc_self hv))
  rw [mul_assoc _ (I v), hi] at hb
  apply lt_of_mul_lt_mul_right _ hm.le
  linarith only [hb]

theorem ball_lt_envelope {v w : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (he : Q v = 3 + 3*w) :
    v/3 < 3*w*(1+w)/(1+9*w) := by
  have hp : 0 < 1 + 9*w := by linarith [(Q_mem hv).1]
  have h := ball_gap hv
  rw [he] at h
  rw [lt_div_iff₀ hp]
  linarith only [h]

theorem L_lower {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    4+2*Real.sqrt 3 < L v/v := by
  have hm := sub_pos.mpr (Q_mem hv).1
  have hn : 0 < Q v - 2 := by linarith
  have ha : (4+2*Real.sqrt 3)*(Q v-3) ≤ (Q v - 2)*(3*Q v-8) := by
    have hh := sq_nonneg (Real.sqrt 3 * (Q v - 3) - 1)
    rw [sub_sq, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at hh
    linarith only [hh]
  rw [lt_div_iff₀ hv.1]
  apply lt_of_mul_lt_mul_right _ hm.le
  unfold L
  linarith only [mul_lt_mul_of_pos_right (ball_gap hv) hn, mul_le_mul_of_nonneg_right ha hv.1.le]

end KineticCMP.Sharp
