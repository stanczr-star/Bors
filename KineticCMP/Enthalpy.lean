import KineticCMP.DiluteRAR
import PhysicalBridge

/-!
# Enthalpy along the physical RAR trajectory

The potential equation supplies the derivative of the enthalpy in log radius.
The inverse identity identifies the equation-of-state functions in the sonic
theorem with those evaluated at the radial cutoff.
-/

noncomputable section

open RARTOV RARTOV.PhysicalBridge RARTOV.AppendixC
open RARTOV.AppendixB hiding enthalpy

namespace KineticCMP.RAR

/-- The enthalpy coordinate as a function of the cutoff parameter. -/
def enthalpy (κ v : ℝ) : ℝ := -Real.log (1 - κ * v)

theorem enthalpy_pos {κ v : ℝ} (hκ : 0 < κ) (hv : v ∈ kineticDomain κ) :
    0 < enthalpy κ v :=
  neg_pos.mpr (Real.log_neg hv.2 (sub_lt_self _ (mul_pos hκ hv.1)))

theorem enthalpy_cont {κ v : ℝ} (hd : 0 < 1 - κ * v) :
    ContinuousAt (enthalpy κ) v :=
  (hasDerivAt_enthalpy κ v hd.ne').continuousAt

theorem cutoff_inv {κ v : ℝ} (hκ : 0 < κ) (hv : v ∈ kineticDomain κ) :
    uOfH κ (enthalpy κ v) = v := by
  unfold uOfH enthalpy
  rw [neg_neg, Real.exp_log hv.2]
  field_simp [hκ.ne']
  ring

/-- The radial potential equation in enthalpy and logarithmic radius. -/
theorem phase_H_deriv {κ χ mf G c hp s : ℝ} {m u : ℝ → ℝ}
    (hκ : 0 < κ) (hχ : 0 ≤ χ) (hc : 0 < c)
    (hu : u (Real.exp s) ∈ kineticDomain κ) (hx : X G c m s < 1)
    (hd : HasDerivAt u
      (-G*(m (Real.exp s)+4*Real.pi*(Real.exp s)^3 *
        pressureMass κ χ (u (Real.exp s)) mf c hp) /
      (c^2*(Real.exp s)^2*beta κ (u (Real.exp s))*(1-X G c m s))) (Real.exp s)) :
    HasDerivAt (fun z => enthalpy κ (u (Real.exp z)))
      (-(X G c m s + kineticW κ χ (u (Real.exp s)) * Y κ χ mf G c hp u s) /
        (2 * (1 - X G c m s))) s := by
  have hh := ((hasDerivAt_enthalpy κ _ hu.2.ne').comp (Real.exp s) hd).comp s
    (Real.hasDerivAt_exp s)
  have hβ : 0 < beta κ (u (Real.exp s)) := div_pos hκ hu.2
  have hA := momentA_pos κ χ _ hκ hχ hu.1 hu.2
  have hB := momentB_pos κ χ _ hκ hχ hu.1 hu.2
  have hn := (sub_pos.mpr hx).ne'
  convert hh using 1 <;> try rfl
  unfold X Y compactnessRatio phaseDensity densityEnergy kineticW pressureMass
  unfold X compactnessRatio at hn
  field_simp [hn, hβ.ne', hc.ne', (Real.exp_pos s).ne', (add_pos hA hB).ne']
  ring

end KineticCMP.RAR
