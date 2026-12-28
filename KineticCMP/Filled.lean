import KineticCMP.Primitives
import KineticCMP.Ball

/-!
# Identification of the filled-ball moments

The substitution p = σ(q), followed by rescaling by the ball radius,
connects the original q integrals to the function Q in (1.3).
-/
noncomputable section
open RARTOV.AppendixB Set MeasureTheory
open scoped Interval Topology

namespace KineticCMP.Sharp

theorem D_eq_SI {q : ℝ} (hq : 0 < q) : D q = S q * I (speed q) := by
  have hp := sigma_pos q hq
  have h1 : 0 < q+1 := by linarith
  have he := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun p : ℝ => p^2 * Real.sqrt (1+p^2)) hp.ne'
  rw [mul_zero, mul_one, smul_eq_mul] at he
  rw [momentum_substitution hq.le, ← mul_inv_cancel_left₀ hp.ne'
    (∫ p in (0:ℝ)..sigma q, p^2 * Real.sqrt (1+p^2)), ← he, I,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  have hu : 1 + (sigma q * t)^2 =
      (q+1)^2 * (1 - speed q + speed q * t^2) := by
    unfold speed
    field_simp
    nlinarith only [sigma_rel hq.le]
  rw [hu, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1.le]
  unfold S transportWeight
  ring

theorem D_pos {q : ℝ} (hq : 0 < q) : 0 < D q := by
  rw [D_eq_SI hq]
  exact mul_pos (S_pos hq) (I_pos (Ioo_subset_Icc_self (speed_mem hq)))

theorem filled_ratios {L : ℝ} (hL : 0 < L) :
    let A := ∫ q in (0:ℝ)..L, sigma q ^ 3
    let B := ∫ q in (0:ℝ)..L, sigma q
    let C := ∫ q in (0:ℝ)..L, (sigma q)⁻¹
    (3+3*(A/(3*(A+B))) = Q (speed L)) ∧ (4*A/3+B)/(4*A+5*B+C) = speed L / 3 := by
  dsimp only
  have hi := I_pos (Ioo_subset_Icc_self (speed_mem hL))
  have hd := D_pos hL
  have hs := S_integral hL.le
  have ht := T_pos hL
  constructor
  · rw [← D_integral]
    have h : 3 * D L + (∫ q in (0:ℝ)..L, sigma q ^ 3) = S L := by
      rw [D_integral]; linarith only [hs]
    unfold Q
    field_simp
    linarith only [D_eq_SI hL, congrArg (fun z => z * I (speed L)) h]
  · rw [T_integral hL.le]
    field_simp
    linarith only [hs,S_eq_speed_T hL.le]

end KineticCMP.Sharp
