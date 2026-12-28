import RARTOVBase

/-!
# Filled momentum balls

The inverse pressure integral is defined on the closed interval of squared
edge speeds. The tangent inequality is obtained by integrating the tangent
of the square root. In particular no asymptotic formula at the upper endpoint
or differentiation under the integral sign is needed.
-/

noncomputable section
open Set MeasureTheory
open scoped Interval
namespace KineticCMP.Sharp

/-- Dimensionless energy density of the filled ball after rescaling. -/
def I (v : ℝ) : ℝ := ∫ b in (0:ℝ)..1, b^2 * Real.sqrt (1-v+v*b^2)

/-- The function in (1.3). -/
def Q (v : ℝ) : ℝ := 1 / I v

theorem I_zero : I 0 = 1/3 := by
  simp only [I, sub_zero, zero_mul, add_zero, Real.sqrt_one, mul_one]
  rw [integral_pow]
  norm_num

theorem I_one : I 1 = 1/4 := by
  trans ∫ b in (0:ℝ)..1, b^3
  · apply intervalIntegral.integral_congr
    intro b hb
    rw [uIcc_of_le zero_le_one] at hb
    dsimp only
    rw [sub_self, zero_add, one_mul, Real.sqrt_sq hb.1]
    ring
  · rw [integral_pow]
    norm_num

theorem I_cont : ContinuousOn I (Icc 0 1) := by
  have hc : Continuous I := by
    unfold I
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    fun_prop
  exact hc.continuousOn

private theorem radicand_nonneg {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (b : ℝ) :
    0 ≤ 1 - z + z*b^2 :=
  add_nonneg (sub_nonneg.mpr hz.2) (mul_nonneg hz.1 (sq_nonneg _))

private theorem continuous_kernel (v : ℝ) :
    Continuous (fun b : ℝ => b^2 * Real.sqrt (1-v+v*b^2)) := by fun_prop

theorem I_strictAnti : StrictAntiOn I (Icc 0 1) := by
  intro v _ z hz hvz
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one (continuous_kernel z).continuousOn (continuous_kernel v).continuousOn
  · intro b hb
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply Real.sqrt_le_sqrt
    have hh := (pow_le_one₀ hb.1.le hb.2 : b^2 ≤ 1)
    linarith [mul_nonneg (sub_nonneg.mpr hvz.le) (sub_nonneg.mpr hh)]
  · refine ⟨1/2, by norm_num, ?_⟩
    exact mul_lt_mul_of_pos_left
      (Real.sqrt_lt_sqrt (radicand_nonneg hz (1/2)) (by linarith)) (by norm_num)

theorem I_pos {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : 0 < I v :=
  lt_of_lt_of_le (by rw [I_one]; norm_num)
    (I_strictAnti.antitoneOn hv (right_mem_Icc.mpr zero_le_one) hv.2)

theorem Q_pos {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : 0 < Q v :=
  one_div_pos.mpr (I_pos hv)

theorem Q_zero : Q 0 = 3 := by rw [Q,I_zero]; norm_num
theorem Q_one : Q 1 = 4 := by rw [Q,I_one]; norm_num

theorem Q_cont : ContinuousOn Q (Icc 0 1) :=
  continuousOn_const.div I_cont (fun _ hv => (I_pos hv).ne')

theorem Q_strictMono : StrictMonoOn Q (Icc 0 1) := by
  intro x hx y hy hxy
  exact one_div_lt_one_div_of_lt (I_pos hy) (I_strictAnti hx hy hxy)

theorem Q_mem {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) : Q v ∈ Ioo (3:ℝ) 4 := by
  have hc : v ∈ Icc (0:ℝ) 1 := ⟨hv.1.le,hv.2.le⟩
  rw [← Q_zero, ← Q_one]
  exact ⟨Q_strictMono (left_mem_Icc.mpr zero_le_one) hc hv.1,
    Q_strictMono hc (right_mem_Icc.mpr zero_le_one) hv.2⟩

theorem Q_surj {q : ℝ} (hq : q ∈ Ioo (3:ℝ) 4) :
    ∃ v ∈ Ioo (0:ℝ) 1, Q v = q := by
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc zero_le_one Q_cont
    (show q ∈ Icc (Q 0) (Q 1) by rw [Q_zero,Q_one]; exact ⟨hq.1.le,hq.2.le⟩)
  refine ⟨v, ⟨hv.1.lt_of_ne ?_,hv.2.lt_of_ne ?_⟩,he⟩
  · rintro rfl
    linarith [Q_zero,hq.1]
  · rintro rfl
    linarith [Q_one,hq.2]

private def tangentKernel (v b : ℝ) : ℝ :=
  b^2 * (1-b^2) / (2 * Real.sqrt (1-v+v*b^2))

private theorem radicand_pos {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (b : ℝ) :
    0 < 1-v+v*b^2 :=
  add_pos_of_pos_of_nonneg (sub_pos.mpr hv.2) (mul_nonneg hv.1.le (sq_nonneg _))

private theorem tangent_point {v z : ℝ} (hv : v ∈ Ioo (0:ℝ) 1)
    (hz : z ∈ Icc (0:ℝ) 1) (b : ℝ) :
    b^2 * Real.sqrt (1-z+z*b^2) ≤ b^2 * Real.sqrt (1-v+v*b^2) -
      tangentKernel v b * (z-v) := by
  have hp := Real.sqrt_pos.mpr (radicand_pos hv b)
  have he := Real.sq_sqrt (radicand_pos hv b).le
  have hf := Real.sq_sqrt (radicand_nonneg hz b)
  have hh : Real.sqrt (1-z+z*b^2) ≤ Real.sqrt (1-v+v*b^2) -
      (1-b^2) / (2 * Real.sqrt (1-v+v*b^2)) * (z-v) := by
    rw [← mul_div_right_comm, le_sub_comm, div_le_iff₀ (mul_pos (by norm_num) hp)]
    linarith [sq_nonneg (Real.sqrt (1-v+v*b^2) - Real.sqrt (1-z+z*b^2))]
  unfold tangentKernel
  convert mul_le_mul_of_nonneg_left hh (sq_nonneg b) using 1
  ring

/-- A supporting line to the ball integral with strictly negative slope. -/
theorem I_tangent {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    ∃ d : ℝ, 0 < d ∧ ∀ z ∈ Icc (0:ℝ) 1, I z ≤ I v - d * (z-v) := by
  have hc : Continuous (tangentKernel v) := by
    unfold tangentKernel
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro b
    exact (mul_pos (by norm_num) (Real.sqrt_pos.mpr (radicand_pos hv b))).ne'
  refine ⟨∫ b in (0:ℝ)..1, tangentKernel v b, ?_, ?_⟩
  · apply intervalIntegral.integral_pos zero_lt_one hc.continuousOn
    · intro b hb
      exact div_nonneg (mul_nonneg (sq_nonneg b) (sub_nonneg.mpr
        ((pow_le_one₀ hb.1.le hb.2 : b^2 ≤ 1)))) (by positivity)
    · refine ⟨1/2, by norm_num, div_pos ?_ ?_⟩
      · norm_num
      · exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (radicand_pos hv _))
  · intro z hz
    have h1 := (continuous_kernel v).intervalIntegrable (μ := volume) 0 1
    have h2 : IntervalIntegrable (fun b => tangentKernel v b * (z-v)) volume 0 1 :=
      (hc.mul (continuous_const (y := z-v))).intervalIntegrable _ _
    unfold I
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub h1 h2]
    exact intervalIntegral.integral_mono_on zero_le_one
      ((continuous_kernel z).intervalIntegrable _ _) (h1.sub h2)
      (fun b _ => tangent_point hv hz b)

end KineticCMP.Sharp
