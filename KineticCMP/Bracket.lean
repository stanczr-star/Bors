import KineticCMP.Minimum

/-!
# An exact upper bracket on the comparison minimum

Test v = 853/1000. A degree-seven polynomial lies below the square root
in the integral for I(v). The difference R − p² has a nonnegative expansion
in the Bernstein basis. This certifies the strict bound M < 7.754.
-/

noncomputable section
open Set MeasureTheory
open scoped Interval
namespace KineticCMP.Sharp

private def p (t : ℝ) : ℝ :=
  (24920*t^7 - 61264*t^6 - 126084*t^5 + 741545*t^4 - 1402975*t^3 +
   1478862*t^2 - 38409*t + 383405) / 1000000

set_option maxHeartbeats 2400000 in
private theorem minorant {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    p t ≤ Real.sqrt (1-853/1000 + (853/1000)*t^2) := by
  have h : 1-853/1000 + (853/1000)*t^2 - (p t)^2 =
      (605975*(1-t)^14 + 29460888940*t*(1-t)^13 + 100454990994*t^2*(1-t)^12 +
       97149610374*t^3*(1-t)^11 + 393294331*t^4*(1-t)^10 +
       739266020*t^5*(1-t)^9 + 83432674743*t^6*(1-t)^8 +
       66063652346*t^7*(1-t)^7 + 1053123106*t^8*(1-t)^6 +
       840165180*t^9*(1-t)^5 + 13867305639*t^10*(1-t)^4 +
       5640182292*t^11*(1-t)^3 + 82763964*t^12*(1-t)^2 +
       12000000*t^13*(1-t)) / 1000000000000 := by
    unfold p
    ring
  have ht0 := ht.1
  have ht1 := sub_nonneg.mpr ht.2
  apply Real.le_sqrt_of_sq_le
  rw [← sub_nonneg,h]
  positivity

private def antiderivative (t : ℝ) : ℝ :=
  (6279840*t^10 + (-17153920)*t^9 + (-39716460)*t^8 + 266956200*t^7 +
   (-589249500)*t^6 + 745346448*t^5 + (-24197670)*t^4 + 322060200*t^3)/2520000000

private theorem anti_deriv (t : ℝ) :
    HasDerivAt antiderivative (t^2 * p t) t := by
  have d10 := (hasDerivAt_pow 10 t).const_mul (6279840:ℝ)
  have d9 := (hasDerivAt_pow 9 t).const_mul (-17153920:ℝ)
  have d8 := (hasDerivAt_pow 8 t).const_mul (-39716460:ℝ)
  have d7 := (hasDerivAt_pow 7 t).const_mul (266956200:ℝ)
  have d6 := (hasDerivAt_pow 6 t).const_mul (-589249500:ℝ)
  have d5 := (hasDerivAt_pow 5 t).const_mul (745346448:ℝ)
  have d4 := (hasDerivAt_pow 4 t).const_mul (-24197670:ℝ)
  have d3 := (hasDerivAt_pow 3 t).const_mul (322060200:ℝ)
  convert (((((((d10.add d9).add d8).add d7).add d6).add d5).add d4).add d3).div_const
    2520000000 using 1
  · rfl
  · unfold p
    norm_num
    ring

private theorem integral_lower : 47880367/180000000 ≤ I (853/1000) := by
  have hp : IntervalIntegrable (fun t : ℝ => t^2 * p t) volume 0 1 :=
    (show Continuous (fun t : ℝ => t^2 * p t) by unfold p; fun_prop).intervalIntegrable _ _
  calc
    (47880367:ℝ)/180000000 = antiderivative 1 - antiderivative 0 := by
      unfold antiderivative
      norm_num
    _ = ∫ t in (0:ℝ)..1, t^2 * p t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => anti_deriv t) hp).symm
    _ ≤ I (853/1000) :=
      intervalIntegral.integral_mono_on zero_le_one hp
        ((show Continuous (fun t : ℝ => t^2 * Real.sqrt (1-853/1000+(853/1000)*t^2)) by
          fun_prop).intervalIntegrable _ _)
        (fun t ht => mul_le_mul_of_nonneg_left (minorant ht) (sq_nonneg t))

theorem rational_upper : L (853/1000) / (853/1000) < 3877/500 := by
  have hv : (853/1000:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have hq : Q (853/1000) ≤ 180000000/47880367 := by
    rw [Q, div_le_iff₀ (I_pos hv)]
    linarith [integral_lower]
  apply (div_lt_iff₀ (by norm_num : (0:ℝ) < 853/1000)).mpr
  unfold L
  nlinarith only [mul_nonneg (sub_nonneg.mpr hq)
    (show 0 ≤ 180000000/47880367 + Q (853/1000) - 2 by linarith [Q_pos hv])]

theorem bracket_upper {v : ℝ}
    (hmin : ∀ z ∈ Ioc (0:ℝ) 1, z ≠ v → L v / v < L z / z) :
    L v / v < 3877/500 := by
  by_cases he : (853/1000:ℝ) = v
  · rw [← he]
    exact rational_upper
  · exact (hmin _ (by norm_num) he).trans rational_upper

end KineticCMP.Sharp
