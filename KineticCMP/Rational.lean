import KineticCMP.Minimum

/-!
# A rational certificate for the comparison constant

Two cubic polynomials a and b satisfy a > 0 and a b ≥ 1 on [0,1].
Thus 2√R ≤ a R + b, with R = 1−v+v t². Integrating the resulting polynomial
majorant gives an affine upper bound on I. Supporting the reciprocal at
25/94 and the quadratic Q(Q−2) at 94/25 proves L(v) > (31/4)v.
All coefficients are rational and all inequalities are exact.
-/

noncomputable section
open Set MeasureTheory
open scoped Interval
namespace KineticCMP.Sharp

private def a (t : ℝ) : ℝ :=
  (280158 - 285603*t + 127317*t^2 - 23205*t^3)/100000

private def b (t : ℝ) : ℝ :=
  (35695 + 36387*t + 20874*t^2 + 8396*t^3)/100000

/-- Certificate in the Bernstein basis. -/
private theorem product_bound {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    1 ≤ a t * b t := by
  have h : a t * b t - 1 =
      (239810*(1-t)^6 + 948921*t*(1-t)^5 + 1509501*t^2*(1-t)^4 +
      196255744*t^3*(1-t)^3 + 934221*t^4*(1-t)^2 +
      405831*t^5*(1-t) + 97784*t^6) / 10000000000 := by
    unfold a b
    ring
  have ht0 := ht.1
  have ht1 := sub_nonneg.mpr ht.2
  rw [← sub_nonneg, h]
  positivity

private def majorant (v t : ℝ) : ℝ :=
  t^2 * ((a t * (1-v+v*t^2) + b t) / 2)

private theorem majorize {v t : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    t^2 * Real.sqrt (1-v+v*t^2) ≤ majorant v t := by
  have hab := product_bound ht
  have ha : 0 < a t := by
    have ht0 := ht.1
    have hb : 0 < b t := by unfold b; positivity
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h hb.le]
  have hr := Real.sq_sqrt (show 0 ≤ 1-v+v*t^2 from
    add_nonneg (sub_nonneg.mpr hv.2.le) (mul_nonneg hv.1.le (sq_nonneg _)))
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
  apply le_of_mul_le_mul_left _ ha
  have hs := sq_nonneg (a t * Real.sqrt (1-v+v*t^2) - 1)
  rw [sub_sq, mul_pow, hr] at hs
  linarith only [hs,hab]

private def primitive (v t : ℝ) : ℝ :=
  ((-2436525*v)*t^8 + (15278040*v)*t^7 + (-36735720*v-2073260)*t^6 +
  (25677288*v+24896088)*t^5 + (59976630*v-52335360)*t^4 +
  (-78444240*v+88438840)*t^3)/168000000

private theorem certificate_deriv (v t : ℝ) :
    HasDerivAt (primitive v) (majorant v t) t := by
  have d8 := (hasDerivAt_pow 8 t).const_mul (-2436525*v)
  have d7 := (hasDerivAt_pow 7 t).const_mul (15278040*v)
  have d6 := (hasDerivAt_pow 6 t).const_mul (-36735720*v-2073260)
  have d5 := (hasDerivAt_pow 5 t).const_mul (25677288*v+24896088)
  have d4 := (hasDerivAt_pow 4 t).const_mul (59976630*v-52335360)
  have d3 := (hasDerivAt_pow 3 t).const_mul (-78444240*v+88438840)
  convert (((((d8.add d7).add d6).add d5).add d4).add d3).div_const 168000000 using 1
  · rfl
  · unfold majorant a b
    norm_num
    ring

private theorem affine_upper {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    I v ≤ 2104511/6000000 - 5561509*v/56000000 := by
  have hh : IntervalIntegrable (majorant v) volume 0 1 :=
    (show Continuous (majorant v) by unfold majorant a b; fun_prop).intervalIntegrable _ _
  calc
    I v ≤ ∫ t in (0:ℝ)..1, majorant v t :=
      intervalIntegral.integral_mono_on zero_le_one
        ((show Continuous (fun t : ℝ => t^2 * Real.sqrt (1-v+v*t^2)) by
          fun_prop).intervalIntegrable _ _) hh (fun _ ht => majorize hv ht)
    _ = primitive v 1 - primitive v 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => certificate_deriv v t) hh
    _ = _ := by unfold primitive; ring

/-- Stronger than required for the rational law k = 2/5. -/
theorem rational_certificate {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    31/4 < L v/v := by
  have hp := I_pos (Ioo_subset_Icc_self hv)
  have hq : 2*(94/25) - (94/25)^2 * I v ≤ Q v := by
    rw [Q, le_div_iff₀ hp]
    linarith only [sq_nonneg ((94/25)*I v - 1)]
  have hl : 2*(94/25-1)*Q v - (94/25)^2 ≤ L v := by
    unfold L
    linarith only [sq_nonneg (Q v - 94/25)]
  rw [lt_div_iff₀ hv.1]
  linarith only [hl,hq,affine_upper hv,hv.1]

theorem rational_bound {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    77/10 < L v/v :=
  lt_trans (by norm_num) (rational_certificate hv)

end KineticCMP.Sharp
