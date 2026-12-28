import PhysicalBridge
import Mathlib.Analysis.Calculus.LHopital

/-!
# Centre limits for radial mass and the TOV phase variables

The mass equation on a punctured interval and continuity at the centre
suffice for the leading mass coefficient. Positivity of the central
density then gives the tangent y/x → 3 in logarithmic radius.
-/

noncomputable section
namespace KineticCMP

open Set Filter RARTOV RARTOV.AppendixB RARTOV.PhysicalBridge
open scoped Topology

set_option maxHeartbeats 1500000

/-- The factor 1/3 in the central mass expansion follows from the mass ODE.
The density has to be continuous only at the centre. -/
theorem mass_over_cube_zero {R : ℝ} {m ρ : ℝ → ℝ} (hR : 0 < R)
    (hm0 : m 0 = 0) (hm : ContinuousAt m 0) (hρ : ContinuousAt ρ 0)
    (hmd : ∀ r ∈ Ioo (0:ℝ) R, HasDerivAt m (4*Real.pi*r^2*ρ r) r) :
    Tendsto (fun r => m r / r^3) (𝓝[>] (0:ℝ)) (𝓝 (4*Real.pi/3 * ρ 0)) := by
  have hm' := hm.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rw [hm0] at hm'
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine HasDerivAt.lhopital_zero_right_on_Ioo (f' := fun r => 4*Real.pi*r^2*ρ r)
    (g' := fun r => 3*r^2) hR hmd ?_ ?_ hm' ?_ ?_
  · intro r _
    simpa using! (hasDerivAt_id' r).pow 3
  · intro r hr'
    have h : 0 < r := hr'.1
    positivity
  · simpa only [zero_pow (by decide : (3:ℕ) ≠ 0)] using hr.pow 3
  · apply ((hρ.tendsto.mono_left nhdsWithin_le_nhds).const_mul (4*Real.pi/3)).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr'
    have h : 0 < r := hr'
    field_simp

/-- Derive the regular-centre data used in the compactness argument for
any radial RAR branch satisfying the mass equation in the interior. -/
theorem center_limits {κ χ mf G c hp R : ℝ} {m u : ℝ → ℝ} (hκ : 0 < κ)
    (hχ : 0 ≤ χ) (hmf : 0 < mf) (hG : 0 < G) (hc : 0 < c) (hhp : 0 < hp)
    (hR : 0 < R) (hu : u 0 ∈ kineticDomain κ) (hm0 : m 0 = 0)
    (hm : ContinuousAt m 0) (hu0 : ContinuousAt u 0)
    (hmd : ∀ r ∈ Ioo (0:ℝ) R, HasDerivAt m
      (4*Real.pi*r^2*densityEnergy κ χ (u r) mf c hp) r) :
    Tendsto (X G c m) atBot (𝓝 0) ∧
    Tendsto (fun s => Y κ χ mf G c hp u s / X G c m s) atBot (𝓝 3) := by
  let ρ := fun r => densityEnergy κ χ (u r) mf c hp
  have hρ : ContinuousAt ρ 0 :=
    (hasDerivAt_densityEnergy κ χ _ mf c hp hκ hχ hu.1 hu.2).continuousAt.comp hu0
  have hρp : 0 < ρ 0 := densityEnergy_pos κ χ _ mf c hp hκ hχ hu hmf hc hhp
  have hm3 : Tendsto (fun s => m (Real.exp s) / (Real.exp s)^3) atBot
      (𝓝 (4*Real.pi/3 * ρ 0)) :=
    (mass_over_cube_zero hR hm0 hm hρ hmd).comp Real.tendsto_exp_atBot_nhdsGT
  constructor
  · have hlim := (hm3.mul (Real.tendsto_exp_atBot.pow 2)).const_mul (2*G/c^2)
    rw [zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, mul_zero] at hlim
    apply hlim.congr'
    filter_upwards with s
    unfold X compactnessRatio
    have he := Real.exp_pos s
    field_simp
  · have hn : 0 < 4*Real.pi/3 * ρ 0 := by positivity
    have hlim := ((hρ.tendsto.comp Real.tendsto_exp_atBot).const_mul
      (4*Real.pi)).div hm3 hn.ne'
    have heq : 4*Real.pi*ρ 0/(4*Real.pi/3 * ρ 0) = 3 := by field_simp
    rw [heq] at hlim
    apply hlim.congr'
    filter_upwards [hm3.eventually (lt_mem_nhds hn)] with s hs
    have he := Real.exp_pos s
    have hmp : 0 < m (Real.exp s) := (div_pos_iff_of_pos_right (by positivity :
      0 < (Real.exp s)^3)).mp hs
    unfold X Y phaseDensity compactnessRatio
    simp only [Pi.div_apply, Function.comp_apply, ρ]
    field_simp
    ring

end KineticCMP
