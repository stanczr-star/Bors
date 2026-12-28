import KineticCMP

/-!
Interface checks for the global results. The first example starts solely
from the constants and central density. The dilute example starts from enthalpy.
Neither needs a branch, a vacuum surface or an existence assumption.
-/

open Set KineticCMP KineticCMP.RAR
open RARTOV.AppendixB hiding enthalpy

variable {κ χ mf G c hp ρ H R : ℝ} {m u : ℝ → ℝ}

-- Prescribed central density determines one complete star.
example (hκ : 0 < κ) (hχ : 0 ≤ χ) (hmf : 0 < mf)
    (hG : 0 < G) (hc : 0 < c) (hhp : 0 < hp) (hρ : 0 < ρ) :
    ∃! a : Star κ χ mf G c hp, a.density 0 = ρ :=
  global_density hκ hχ hmf hG hc hhp hρ

-- Every given local regular solution extends to this star.
example (p : Branch κ χ mf G c hp R m u) :
    ∃! a : Star κ χ mf G c hp, R ≤ a.R ∧
      EqOn m a.m (Ico 0 R) ∧ EqOn u a.u (Ico 0 R) :=
  p.unique_completion

-- The first zero of the density is the first zero of the pressure.
example (a : Star κ χ mf G c hp) :
    0 < a.R ∧ 4*G*a.m a.R/c^2 < a.R ∧
    IsLeast {r : ℝ | 0 ≤ r ∧ a.density r = 0} a.R ∧
    IsLeast {r : ℝ | 0 ≤ r ∧ a.pressure r = 0} a.R :=
  ⟨a.branch.hR,a.radius_bound,a.first_matter_zero⟩

-- The two physical equations extend through the surface.
example (a : Star κ χ mf G c hp) :
    HasDerivAt a.m 0 a.R ∧ HasDerivAt a.pressure 0 a.R := by
  obtain ⟨hd,hp',_⟩ := a.vacuum_region le_rfl
  constructor
  · simpa [hd] using a.mass_equation _ a.branch.hR.le
  · simpa [hd,hp'] using a.pressure_equation _ a.branch.hR

-- There is no positive-radius exception to the compactness and optical bounds.
example (a : Star κ χ mf G c hp) :
    ∀ r : ℝ, 0 < r → 2*G*a.m r/(r*c^2) < 1/2 ∧
      ¬ NullCircleAt r c (a.phi r) (deriv a.phi r) :=
  fun r hr => ⟨a.compactness r hr,a.no_light_rings r hr⟩

-- The dilute interval is nonempty for each fixed pair of microscopic parameters.
example (hκ : 0 < κ) (hχ : 0 ≤ χ) (hmf : 0 < mf)
    (hG : 0 < G) (hc : 0 < c) (hhp : 0 < hp) :
    ∃ a : Star κ χ mf G c hp, a.sonic := by
  obtain ⟨ε,hε,hs⟩ := global_sonic κ χ hκ hχ
  obtain ⟨H,hH,hH'⟩ := exists_between hε
  obtain ⟨a,ha,_⟩ := hs hmf hG hc hhp hH hH'
  exact ⟨a,ha.2⟩

-- A formulation in terms of just the open equations and a continuous
-- endpoint, independent of the chosen exterior extension.
example (hκ : 0 < κ) (hχ : 0 ≤ χ) (hmf : 0 < mf)
    (hG : 0 < G) (hc : 0 < c) (hhp : 0 < hp) (hρ : 0 < ρ) :
    ∃! R : ℝ, 0 < R ∧ ∃ m u : ℝ → ℝ, Branch κ χ mf G c hp R m u ∧
      Vacuum R m u ∧ densityEnergy κ χ (u 0) mf c hp = ρ :=
  first_vacuum_radius hκ hχ hmf hG hc hhp hρ
