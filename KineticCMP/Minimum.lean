import KineticCMP.Ball

/-!
# The exact comparison minimum

The supporting lines of I yield strict supporting lines for L. A polynomial
minorant at v = 99/100 gives an interior competitor, so maximization of v/L(v)
on the closed interval avoids differentiation at either endpoint.
-/

noncomputable section
open Set MeasureTheory
open scoped Interval
namespace KineticCMP.Sharp

/-- Numerator of the comparison quotient in (4.6). -/
def L (v : ℝ) : ℝ := Q v * (Q v - 2)

theorem L_pos {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : 0 < L v := by
  have hh := Q_strictMono.monotoneOn (left_mem_Icc.mpr zero_le_one) hv hv.1
  rw [Q_zero] at hh
  exact mul_pos (Q_pos hv) (by linarith)

theorem L_cont : ContinuousOn L (Icc 0 1) :=
  Q_cont.mul (Q_cont.sub continuousOn_const)

private theorem reciprocal_tangent {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : y ≤ x - t) : 1/x + t/x^2 ≤ 1/y := by
  field_simp
  nlinarith only [sq_nonneg (x-y),mul_le_mul_of_nonneg_left ht hy.le]

/-- The gap to the supporting line of L contains the positive term
(Q(z) − Q(v))² whenever the speeds differ. -/
theorem L_support {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    ∃ c : ℝ, ∀ z ∈ Icc (0:ℝ) 1, z ≠ v → L v + c * (z-v) < L z := by
  obtain ⟨d,_,ht⟩ := I_tangent hv
  have hc : v ∈ Icc (0:ℝ) 1 := ⟨hv.1.le,hv.2.le⟩
  refine ⟨2 * (Q v - 1) * (d / I v ^ 2), ?_⟩
  intro z hz hne
  have hq : Q v + (d / I v ^ 2) * (z-v) ≤ Q z := by
    rw [← mul_div_right_comm]
    exact reciprocal_tangent (I_pos hc) (I_pos hz) (ht z hz)
  have hne' : Q z ≠ Q v := fun h => hne (Q_strictMono.injOn hz hc h)
  have hb : 0 ≤ 2 * (Q v - 1) := by linarith [(Q_mem hv).1]
  unfold L
  linarith only [mul_le_mul_of_nonneg_left hq hb, sq_pos_of_ne_zero (sub_ne_zero.mpr hne')]

/-- At the test speed, bound √(b² + (1−b²)/100) + b by 2b + 1/10.
The bound b² ≥ (b/2−1/40)(2b+1/10) then removes the denominator. -/
private theorem polynomial_bound {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) :
    b^3 + (1-b^2)/100 * (b/2-1/40) ≤
      b^2 * Real.sqrt (1 - 99/100 + (99/100) * b^2) := by
  let s := Real.sqrt (1 - 99/100 + (99/100) * b^2)
  have hs : s^2 = 1 - 99/100 + (99/100) * b^2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg b])
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg b])
  have hb0 := hb.1
  have hs1 : s ≤ b+1/10 := by nlinarith [sq_nonneg b]
  have hmul : (b/2 - 1/40) * (s+b) ≤ b^2 := by
    rcases le_total (b/2-1/40) 0 with h|h
    · exact (mul_nonpos_of_nonpos_of_nonneg h (by positivity)).trans (sq_nonneg _)
    · linarith [mul_le_mul_of_nonneg_left hs1 h]
  have hd : 0 ≤ (1-b^2)/100 := by nlinarith [hb.2]
  change _ ≤ b^2 * s
  apply le_of_mul_le_mul_right _ (add_pos_of_pos_of_nonneg hs0 hb0)
  linarith only [mul_le_mul_of_nonneg_left hmul hd, congrArg (fun x => b^2 * x) hs]

private theorem integral_bound : 3013/12000 ≤ I (99/100) := by
  let p := fun b : ℝ => b^3 + (1-b^2)/100 * (b/2-1/40)
  have hp : IntervalIntegrable p volume 0 1 :=
    (show Continuous p by unfold p; fun_prop).intervalIntegrable _ _
  have he : (∫ b in (0:ℝ)..1, p b) = 3013/12000 := by
    let P := fun t : ℝ => t^4/4 + (t^2/4 - t/40 - t^4/8 + t^3/120)/100
    have d : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt P (p t) t := by
      intro t _
      unfold p P
      convert (((hasDerivAt_pow 4 t).div_const 4).add (((((hasDerivAt_pow 2 t).div_const 4).sub
        ((hasDerivAt_id' t).div_const 40)).sub ((hasDerivAt_pow 4 t).div_const 8)).add
        ((hasDerivAt_pow 3 t).div_const 120) |>.div_const 100)) using 1
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d hp]
    unfold P
    norm_num
  rw [← he]
  exact intervalIntegral.integral_mono_on zero_le_one hp
    ((show Continuous (fun b : ℝ => b^2 * Real.sqrt (1-99/100+(99/100)*b^2)) by
      fun_prop).intervalIntegrable _ _) (fun _ hb => polynomial_bound hb)

theorem test_speed : L (99/100) / (99/100) < 8 := by
  have hv : (99/100:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have hq : Q (99/100) ≤ 12000/3013 := by
    rw [Q, div_le_iff₀ (I_pos hv)]
    linarith [integral_bound]
  apply (div_lt_iff₀ (by norm_num : (0:ℝ) < 99/100)).mpr
  unfold L
  nlinarith only [mul_nonneg (sub_nonneg.mpr hq)
    (show 0 ≤ 12000/3013 + Q (99/100) - 2 by linarith [Q_pos hv])]

/-- Existence, strict interior location and uniqueness over the entire
half-open interval of the manuscript. -/
theorem exact_minimum : ∃ v ∈ Ioo (0:ℝ) 1, L v / v < 8 ∧
    ∀ z ∈ Ioc (0:ℝ) 1, z ≠ v → L v / v < L z / z := by
  have hc : ContinuousOn (fun v => v / L v) (Icc (0:ℝ) 1) :=
    continuousOn_id.div L_cont (fun _ hv => (L_pos hv).ne')
  obtain ⟨v,hv,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc
  have hl := L_pos hv
  have hv0 : 0 < v := by
    have hp : 0 < 1 / L 1 := one_div_pos.mpr (L_pos (right_mem_Icc.mpr zero_le_one))
    have ht : 0 < v / L v := hp.trans_le (hmax (right_mem_Icc.mpr zero_le_one))
    rw [lt_div_iff₀ hl, zero_mul] at ht
    exact ht
  have hmin : ∀ z ∈ Ioc (0:ℝ) 1, L v / v ≤ L z / z := by
    intro z hz
    have hz' : z ∈ Icc (0:ℝ) 1 := ⟨hz.1.le,hz.2⟩
    have hb : z / L z ≤ v / L v := hmax hz'
    rw [div_le_div_iff₀ (L_pos hz') hl] at hb
    rw [div_le_div_iff₀ hv0 hz.1]
    linarith
  have hu : L v / v < 8 := (hmin (99/100) (by norm_num)).trans_lt test_speed
  have hv1 : v < 1 := hv.2.lt_of_ne (by
    rintro rfl
    norm_num [L,Q_one] at hu)
  refine ⟨v,⟨hv0,hv1⟩,hu,?_⟩
  intro z hz hne
  let m := (v+z)/2
  have hm : m ∈ Ioo (0:ℝ) 1 := by
    unfold m
    constructor <;> linarith [hz.1,hz.2]
  obtain ⟨c,hc⟩ := L_support hm
  have p := hc v hv (by unfold m; intro he; apply hne; linarith)
  have q := hc z ⟨hz.1.le,hz.2⟩ (by unfold m; intro he; apply hne; linarith)
  have ha : 2*L m < L v + L z := by
    unfold m at *
    linarith only [p,q]
  have h := (div_le_div_iff₀ hv0 hm.1).mp (hmin m ⟨hm.1,hm.2.le⟩)
  rw [div_lt_div_iff₀ hv0 hz.1]
  unfold m at h ha
  linarith only [h,mul_lt_mul_of_pos_left ha hv0]

end KineticCMP.Sharp
