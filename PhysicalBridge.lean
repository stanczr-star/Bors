import AppendixC

/-! From the physical radial TOV equations to the certified phase barrier.
This is a candidate extension, not yet compiled. It proves a conditional
finite-branch statement, not existence of a maximal global solution. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
namespace RARTOV.PhysicalBridge
open RARTOV.AppendixB
open RARTOV
set_option maxHeartbeats 4000000

/-- The log-radius compactness and density variables. -/
def X (G c : ℝ) (m : ℝ → ℝ) (s : ℝ) : ℝ :=
  compactnessRatio G c (Real.exp s) (m (Real.exp s))
def Y (κ χ mf G c hp : ℝ) (u : ℝ → ℝ) (s : ℝ) : ℝ :=
  phaseDensity κ χ mf G c hp u (Real.exp s)

/-- Conversion of the mass equation to x'=y-x, with r=e^s. -/
theorem phase_x_derivative (κ χ mf G c hp : ℝ) (m u : ℝ → ℝ) (s : ℝ)
    (hc : 0 < c)
    (hm : HasDerivAt m (4*Real.pi*(Real.exp s)^2 *
      densityEnergy κ χ (u (Real.exp s)) mf c hp) (Real.exp s)) :
    HasDerivAt (X G c m)
      (Y κ χ mf G c hp u s - X G c m s) s := by
  have hr := Real.hasDerivAt_exp s
  have h := ((hm.comp s hr).const_mul (2*G)).div
    (hr.mul_const (c^2)) (by positivity)
  convert h using 1 <;> first | rfl | (funext t; rfl) | (
    unfold X Y compactnessRatio phaseDensity
    simp only [Function.comp_apply]
    field_simp [ne_of_gt hc, ne_of_gt (Real.exp_pos s)] <;> ring)

/-- Conversion of the potential equation and the EOS derivative to y'. -/
theorem phase_y_derivative (κ χ mf G c hp : ℝ) (m u : ℝ → ℝ) (s : ℝ)
    (hκ : 0 < κ) (hχ : 0 ≤ χ) (hmf : 0 < mf) (hc : 0 < c) (hhp : 0 < hp)
    (hu : 0 < u (Real.exp s)) (hδ : 0 < 1-κ*u (Real.exp s))
    (hx : X G c m s < 1)
    (hd : HasDerivAt u
      (-G*(m (Real.exp s)+4*Real.pi*(Real.exp s)^3 *
        pressureMass κ χ (u (Real.exp s)) mf c hp) /
      (c^2*(Real.exp s)^2*beta κ (u (Real.exp s))*(1-X G c m s))) (Real.exp s)) :
    let M := kineticMoments κ χ (u (Real.exp s)) hκ hχ hu hδ
    HasDerivAt (Y κ χ mf G c hp u) (nonlinearField M.w M.a (X G c m s)
      (Y κ χ mf G c hp u s)) s := by
  dsimp only
  have hr := Real.hasDerivAt_exp s
  have hρ := (hasDerivAt_densityEnergy κ χ (u (Real.exp s)) mf c hp hκ hχ hu hδ).comp
    (Real.exp s) hd
  have h := (((hr.pow 2).mul (hρ.comp s hr)).const_mul (8*Real.pi*G)).div_const (c^2)
  have hK := kineticConstant_pos mf c hp hmf hc hhp
  have hA := momentA_pos κ χ (u (Real.exp s)) hκ hχ hu hδ
  have hB := momentB_pos κ χ (u (Real.exp s)) hκ hχ hu hδ
  have hC := momentC_nonneg κ χ (u (Real.exp s)) hκ hχ hu hδ
  have hb : 0 < beta κ (u (Real.exp s)) := div_pos hκ hδ
  have hAB : 0 < momentA κ χ (u (Real.exp s)) + momentB κ χ (u (Real.exp s)) := add_pos hA hB
  have hN : 0 < 4*momentA κ χ (u (Real.exp s))/3+momentB κ χ (u (Real.exp s)) := by positivity
  have hD : 0 < 4*momentA κ χ (u (Real.exp s))+5*momentB κ χ (u (Real.exp s))+momentC κ χ (u (Real.exp s)) := by positivity
  convert h using 1 <;> try rfl
  all_goals first
  | (funext t; unfold Y phaseDensity;
      simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply] <;> ring)
  | -- Preserve the horizon factor as a nonzero expression until denominators are cleared.
    have hx0 : 1-X G c m s ≠ 0 := ne_of_gt (sub_pos.mpr hx)
    have hxEq : X G c m s = 2*G*m (Real.exp s)/(Real.exp s*c^2) := rfl
    unfold nonlinearField Moments.w Moments.a
    dsimp [kineticMoments]
    unfold Y phaseDensity densityEnergy pressureMass
    rw [hxEq] at hx0 ⊢
    field_simp [ne_of_gt hc, ne_of_gt (Real.exp_pos s), ne_of_gt hb,
      ne_of_gt hAB, ne_of_gt hN, ne_of_gt hD, ne_of_gt hK, hx0] <;> ring

/-- Conditional finite-branch application of the original certified sharp root.
The physical wedge and near-center entry are explicit hypotheses; the phase
ODE itself is derived from the radial equations rather than assumed. -/
theorem radial_branch_compactness (κ χ mf G c hp s0 s1 : ℝ) (m u : ℝ → ℝ)
    (hκ : 0 < κ) (hχ : 0 ≤ χ) (hmf : 0 < mf) (hc : 0 < c) (hhp : 0 < hp)
    (hpar : ∀ s ∈ Icc s0 s1, 0 < u (Real.exp s) ∧ 0 < 1-κ*u (Real.exp s))
    (hx : ∀ s ∈ Icc s0 s1, 0 < X G c m s)
    (hx1 : ∀ s ∈ Icc s0 s1, X G c m s < 1)
    (hy : ∀ s ∈ Icc s0 s1, 0 < Y κ χ mf G c hp u s)
    (hwed : ∀ s ∈ Icc s0 s1, Y κ χ mf G c hp u s < 3*X G c m s)
    (hm : ∀ s ∈ Icc s0 s1, HasDerivAt m (4*Real.pi*(Real.exp s)^2 *
      densityEnergy κ χ (u (Real.exp s)) mf c hp) (Real.exp s))
    (hd : ∀ s ∈ Icc s0 s1, HasDerivAt u
      (-G*(m (Real.exp s)+4*Real.pi*(Real.exp s)^3 *
        pressureMass κ χ (u (Real.exp s)) mf c hp) /
      (c^2*(Real.exp s)^2*beta κ (u (Real.exp s))*(1-X G c m s))) (Real.exp s))
    (hstartX : X G c m s0 ≤ z kStar) (hstartY : Y κ χ mf G c hp u s0 ≤ z kStar) :
    ∀ s ∈ Icc s0 s1, X G c m s < (6734385929:ℝ)/10^10 := by
  classical
  let M : ℝ → Moments := fun s => if hs : s ∈ Icc s0 s1 then
    kineticMoments κ χ (u (Real.exp s)) hκ hχ (hpar s hs).1 (hpar s hs).2
    else { A := 1, B := 1, C := 1, A_pos := by norm_num,
           B_pos := by norm_num, C_nonneg := by norm_num, cauchySchwarz := by norm_num }
  have hxD : ∀ s ∈ Icc s0 s1, HasDerivAt (X G c m)
      (Y κ χ mf G c hp u s-X G c m s) s := by
    intro s hs
    exact phase_x_derivative κ χ mf G c hp m u s hc (hm s hs)
  have hyD : ∀ s ∈ Icc s0 s1, HasDerivAt (Y κ χ mf G c hp u)
      (nonlinearField (M s).w (M s).a (X G c m s) (Y κ χ mf G c hp u s)) s := by
    intro s hs
    simpa only [M, dif_pos hs] using phase_y_derivative κ χ mf G c hp m u s
      hκ hχ hmf hc hhp (hpar s hs).1 (hpar s hs).2 (hx1 s hs) (hd s hs)
  have h := moments_path_diagonal_compactness_certified s0 s1 M
    (X G c m) (Y κ χ mf G c hp u) hx hx1 hy hwed hxD hyD hstartX hstartY
  intro s hs
  exact (h s hs).2

end RARTOV.PhysicalBridge
#print axioms RARTOV.PhysicalBridge.phase_x_derivative
#print axioms RARTOV.PhysicalBridge.phase_y_derivative
#print axioms RARTOV.PhysicalBridge.radial_branch_compactness
