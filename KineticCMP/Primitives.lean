import RARTOVBase

/-!
# Filled balls in the energy variable

For endpoint energy q, p = σ(q) and v = p²/(q+1)².  Write D for the
density primitive, S for its pressure combination, and T for the
derivative combination.  In particular S = v T, including at the origin.
-/

noncomputable section
open RARTOV.AppendixB Set MeasureTheory
open scoped Interval Topology

namespace KineticCMP.Sharp

def speed (q : ℝ) : ℝ := sigma q ^ 2 / (q + 1)^2

def S (q : ℝ) : ℝ := transportWeight 3 q
def T (q : ℝ) : ℝ := S q + transportWeight 1 q
def D (q : ℝ) : ℝ := ∫ t in (0:ℝ)..q, sigma t ^ 3 + sigma t

variable {q : ℝ}

theorem sigma_rel (hq : 0 ≤ q) : sigma q ^ 2 + 1 = (q+1)^2 := by
  rw [sigma_sq q hq]; ring

theorem speed_eq (hq : 0 ≤ q) : speed q = 1 - 1/(q+1)^2 := by
  unfold speed
  have hp : 0 < q + 1 := by linarith
  field_simp
  nlinarith only [sigma_rel hq]

theorem speed_mem (hq : 0 < q) : speed q ∈ Ioo (0:ℝ) 1 := by
  refine ⟨by unfold speed; have := sigma_pos q hq; positivity, ?_⟩
  rw [speed_eq hq.le]; exact sub_lt_self _ (by positivity)

theorem speed_strictMono : StrictMonoOn speed (Ici 0) := by
  intro x hx y hy hxy
  rw [speed_eq hx, speed_eq hy]
  have hx0 : 0 ≤ x := hx
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity)
    (pow_lt_pow_left₀ (by linarith : x+1 < y+1) (by positivity) (by norm_num))) _

theorem speed_surj {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    ∃ q : ℝ, 0 < q ∧ speed q = v := by
  have hv1 := sub_pos.mpr hv.2
  have hi : 1 < 1 / (1 - v) := (lt_div_iff₀ hv1).2 (by linarith [hv.1])
  have hs : 1 < Real.sqrt (1 / (1-v)) :=
    (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)).2 (by simpa using hi)
  have he := sub_pos.mpr hs
  refine ⟨_, he, ?_⟩
  rw [speed_eq he.le, sub_add_cancel, Real.sq_sqrt (by positivity), one_div_one_div]
  ring

theorem S_pos (hq : 0 < q) : 0 < S q := by
  unfold S transportWeight; have := sigma_pos q hq; positivity

theorem T_pos (hq : 0 < q) : 0 < T q := by
  have := sigma_pos q hq
  exact add_pos (S_pos hq) (by unfold transportWeight; positivity)

theorem S_eq_speed_T (hq : 0 ≤ q) : S q = speed q * T q := by
  have ht : T q = (q+1) * sigma q * (sigma q ^ 2 + 1) := by
    unfold T S transportWeight; ring
  rw [ht, sigma_rel hq, speed]
  have hp : 0 < q+1 := by linarith
  unfold S transportWeight
  field_simp

theorem S_cont : Continuous S := continuous_transportWeight 3
theorem T_cont : Continuous T := S_cont.add (continuous_transportWeight 1)
theorem D_cont : Continuous D :=
  intervalIntegral.continuous_primitive
    ((continuous_sigma.pow 3).add continuous_sigma).intervalIntegrable 0

theorem D_deriv (q : ℝ) : HasDerivAt D (sigma q ^ 3 + sigma q) q := by
  have h : Continuous (fun t => sigma t ^ 3 + sigma t) :=
    (continuous_sigma.pow 3).add continuous_sigma
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem S_integral (hq : 0 ≤ q) :
    4 * (∫ t in (0:ℝ)..q, sigma t ^ 3) + 3 * (∫ t in (0:ℝ)..q, sigma t) = S q := by
  have ha : IntervalIntegrable (fun t => sigma t ^ 3) volume 0 q := (continuous_sigma.pow 3).intervalIntegrable (μ := volume) 0 q
  have hb := continuous_sigma.intervalIntegrable (μ := volume) 0 q
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (ha.const_mul 4) (hb.const_mul 3)]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq S_cont.continuousOn
    (fun t ht => hasDerivAt_transportWeight_three t ht.1)
    ((ha.const_mul 4).add (hb.const_mul 3))
  simpa [S, transportWeight, sigma] using he

theorem T_integral (hq : 0 ≤ q) :
    4 * (∫ t in (0:ℝ)..q, sigma t ^ 3) + 5 * (∫ t in (0:ℝ)..q, sigma t)
      + (∫ t in (0:ℝ)..q, (sigma t)⁻¹) = T q := by
  have hb := continuous_sigma.intervalIntegrable (μ := volume) 0 q
  have hc := intervalIntegrable_inv_sigma q hq
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq
    (continuous_transportWeight 1).continuousOn
    (fun t ht => hasDerivAt_transportWeight_one t ht.1)
    ((hb.const_mul 2).add hc)
  have hzero : transportWeight 1 0 = 0 := by simp [transportWeight, sigma]
  change (∫ t in (0:ℝ)..q, 2 * sigma t + 1/sigma t) = _ at he
  rw [hzero, sub_zero, intervalIntegral.integral_add (hb.const_mul 2) hc,
    intervalIntegral.integral_const_mul] at he
  simp only [one_div] at he
  unfold T
  linarith only [he, S_integral hq]

theorem D_integral (q : ℝ) : D q =
    (∫ t in (0:ℝ)..q, sigma t ^ 3) + (∫ t in (0:ℝ)..q, sigma t) :=
  intervalIntegral.integral_add ((continuous_sigma.pow 3).intervalIntegrable _ _)
    (continuous_sigma.intervalIntegrable _ _)

private def kernel (p : ℝ) := p^2 * Real.sqrt (1 + p^2)
private theorem kernel_cont : Continuous kernel := by unfold kernel; fun_prop

theorem momentum_substitution (hq : 0 ≤ q) :
    D q = ∫ p in (0:ℝ)..sigma q, p^2 * Real.sqrt (1+p^2) := by
  let G (x : ℝ) := ∫ t in (0:ℝ)..x, kernel t
  have hg : Continuous G :=
    intervalIntegral.continuous_primitive kernel_cont.intervalIntegrable 0
  have he : ∀ x ∈ Ioo 0 q, HasDerivAt (G ∘ sigma) (sigma x ^ 3 + sigma x) x := by
    intro x hx
    have d : HasDerivAt G (kernel (sigma x)) (sigma x) :=
      intervalIntegral.integral_hasDerivAt_right (kernel_cont.intervalIntegrable _ _)
        kernel_cont.stronglyMeasurable.stronglyMeasurableAtFilter kernel_cont.continuousAt
    have hxp := hx.1
    have hsq : Real.sqrt (1 + sigma x ^ 2) = x+1 := by
      rw [add_comm, sigma_rel hx.1.le, Real.sqrt_sq (by linarith)]
    convert d.comp x (hasDerivAt_sigma x hx.1) using 1
    unfold kernel
    rw [hsq]
    have hs := sigma_pos x hx.1
    field_simp
    nlinarith only [congrArg (fun w : ℝ => sigma x ^ 2 * w) (sigma_rel hx.1.le),
      congrArg (fun w : ℝ => sigma x * w) (sigma_rel hx.1.le), sigma_rel hx.1.le]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq
    (hg.comp continuous_sigma).continuousOn he
    (((continuous_sigma.pow 3).add continuous_sigma).intervalIntegrable _ _)
  have gz : G (sigma 0) = 0 := by simp [G, sigma]
  rw [Function.comp_apply, Function.comp_apply, gz, sub_zero] at h
  exact h

end KineticCMP.Sharp
