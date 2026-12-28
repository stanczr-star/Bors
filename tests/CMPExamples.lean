import KineticCMP

/-!
Short applications of the public interface. These also check that the
conclusions retain their precise constants and physical radial variables.
-/
open Set KineticCMP KineticCMP.RAR RARTOV.PhysicalBridge
open RARTOV.AppendixB hiding enthalpy

variable {κ χ mf G c hp R : ℝ} {m u : ℝ → ℝ}

-- Both sides of a density jump give the same strict compactness bound.
example {s x y₁ y₂ : ℝ} (h : XYReachable s x y₁) (hy : 0 < y₂) (hd : y₂ ≤ y₁) :
    x < 1/2 ∧ x/(1-x) < Z (max 1 (y₂/x)) :=
  ⟨(h.bounds (le_refl (1/3))).half, (h.jump hy hd).toReachable.graph⟩

-- Use only the radial equations and centre data for the two local estimates.
example (p : Branch κ χ mf G c hp R m u) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    compactnessRatio G c r (m r) < 1/2 ∧
    3*compactnessRatio G c r (m r) +
      kineticW κ χ (u r)*phaseDensity κ χ mf G c hp u r < 1671/1000 :=
  ⟨(p.radial_bounds r hr).half, (p.radial_bounds r hr).refined⟩

-- The two-sided derivative at the surface belongs to the same potential.
example (p : Branch κ χ mf G c hp R m u) (q : Vacuum R m u) :
    4*G*m R/c^2 < R ∧
    ∀ r : ℝ, 0 < r → ¬ NullCircleAt r c (stellarPhi κ G (m R) c R u r)
        (deriv (stellarPhi κ G (m R) c R u) r) :=
  ⟨p.radius q, p.no_light_rings q⟩

-- Choose the threshold before choosing a stellar solution. Read off the
-- unique physical maxima, including the sign of each derivative on both sides.
example (hκ : 0 < κ) (hχ : 0 ≤ χ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {mf G c hp R : ℝ} {m u : ℝ → ℝ},
      Branch κ χ mf G c hp R m u → Vacuum R m u → enthalpy κ (u 0) < ε →
      ∃ rs rm : ℝ, 0 < rs ∧ rs < rm ∧ rm < R ∧
        PhysicalPeak (fun r => r^2*densityEnergy κ χ (u r) mf c hp) R rs ∧
        PhysicalPeak (fun r => m r / r) R rm := by
  obtain ⟨ε,hε,star⟩ := physical_sonic_RAR κ χ hκ hχ
  refine ⟨ε,hε,?_⟩
  intro mf G c hp R m u p q hsmall
  obtain ⟨rs,rm,hs,hsm,hm,_,_,hp₁,hp₂⟩ := star p q hsmall
  exact ⟨rs,rm,hs,hsm,hm,hp₁,hp₂⟩
