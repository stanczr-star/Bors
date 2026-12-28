import KineticCMP.Global
import KineticCMP.GlobalPressure
import KineticCMP.Matching
import KineticCMP.Results

/-!
# Consequences of the global construction

The data are the physical parameters and one central observable. The
surface, optical and dilute statements now apply to a constructed solution.
The mass and pressure satisfy the radial equations across the vacuum surface.
-/

noncomputable section
namespace KineticCMP.RAR
open Set RARTOV RARTOV.PhysicalBridge
open RARTOV.AppendixB hiding enthalpy

variable {κ χ mf G c hp ρ R : ℝ} {m u : ℝ → ℝ}

/-- Every local regular branch has exactly one global completion. -/
theorem Branch.unique_completion (p : Branch κ χ mf G c hp R m u) :
    ∃! a : Star κ χ mf G c hp, R ≤ a.R ∧
      EqOn m a.m (Ico 0 R) ∧ EqOn u a.u (Ico 0 R) := by
  obtain ⟨a,ha,hu⟩ := global_cutoff p.hκ p.hχ p.hmf p.hG p.hc p.hhp p.huc
  refine ⟨a,a.contains p ha.symm,?_⟩
  intro b hb
  exact hu b (hb.2.2 (show (0:ℝ) ∈ Ico 0 R from ⟨le_rfl,p.hR⟩)).symm

namespace Star

def density (a : Star κ χ mf G c hp) (r : ℝ) : ℝ := densityEnergy κ χ (a.u r) mf c hp

/-- Pressure in mass-density units Π = P/c². -/
def pressure (a : Star κ χ mf G c hp) (r : ℝ) : ℝ := pressureMass κ χ (a.u r) mf c hp

def phi (a : Star κ χ mf G c hp) : ℝ → ℝ := stellarPhi κ G (a.m a.R) c a.R a.u

variable (a : Star κ χ mf G c hp)

theorem matter_positive {r : ℝ} (hr : r ∈ Ico 0 a.R) :
    0 < a.density r ∧ 0 < a.pressure r := by
  have p := a.branch
  have h : a.u r ∈ kineticDomain κ := by
    rcases eq_or_lt_of_le hr.1 with h | h
    · subst r; exact p.huc
    exact p.hu r ⟨h,hr.2⟩
  exact ⟨densityEnergy_pos κ χ _ mf c hp p.hκ p.hχ h p.hmf p.hc p.hhp,
    pressureMass_pos κ χ _ mf c hp p.hκ p.hχ h p.hmf p.hc p.hhp⟩

theorem vacuum_region {r : ℝ} (hr : a.R ≤ r) :
    a.density r = 0 ∧ a.pressure r = 0 ∧ a.m r = a.m a.R := by
  obtain ⟨hm,hu⟩ := a.exterior r hr
  simp [density,pressure,hu,hm]

/-- The first zero of the density is exactly the first zero of the pressure. -/
theorem first_matter_zero :
    IsLeast {r : ℝ | 0 ≤ r ∧ a.density r = 0} a.R ∧
    IsLeast {r : ℝ | 0 ≤ r ∧ a.pressure r = 0} a.R := by
  have h := a.vacuum_region le_rfl
  refine ⟨⟨⟨a.branch.hR.le,h.1⟩,?_⟩,⟨⟨a.branch.hR.le,h.2.1⟩,?_⟩⟩
  · intro r hr
    exact le_of_not_gt (fun lt => (a.matter_positive ⟨hr.1,lt⟩).1.ne' hr.2)
  · intro r hr
    exact le_of_not_gt (fun lt => (a.matter_positive ⟨hr.1,lt⟩).2.ne' hr.2)

theorem mass_equation (r : ℝ) (hr : 0 ≤ r) :
    HasDerivAt a.m (4*Real.pi*r^2*a.density r) r :=
  a.branch.full_mass_deriv a.vacuum (fun t ht => (a.left t ht).1) a.exterior r hr

theorem pressure_equation (r : ℝ) (hr : 0 < r) :
    HasDerivAt a.pressure
      (-G*(a.density r+a.pressure r)*(a.m r+4*Real.pi*r^3*a.pressure r) /
        (c^2*r^2*(1-2*G*a.m r/(r*c^2)))) r :=
  a.branch.full_pressure_deriv a.vacuum a.exterior r hr

theorem no_light_rings (r : ℝ) (hr : 0 < r) :
    ¬ NullCircleAt r c (a.phi r) (deriv a.phi r) :=
  a.branch.no_light_rings a.vacuum r hr

theorem optical_increasing : StrictMonoOn (opticalRadius a.phi) (Ioi 0) :=
  a.branch.increasing_optical_radius a.vacuum

/-- One transverse crossing and the two ordered, unique physical maxima. -/
def sonic : Prop := PhysicalSonicConclusion a.R (X G c a.m) (Y κ χ mf G c hp a.u)
    (fun s => enthalpy κ (a.u (Real.exp s))) (sonicB κ χ) (sonicW κ χ) a.m a.density

end Star


/-- The full set of possible endpoints of the open positive interval for a
fixed initial value is precisely (0,R]. -/
theorem Star.admissible_radii (a : Star κ χ mf G c hp) :
    radii κ χ mf G c hp (a.u 0) = Ioc 0 a.R := by
  ext S
  constructor
  · rintro ⟨m,u,he,q⟩
    exact ⟨q.hR,(a.contains q he).1⟩
  · intro h
    exact ⟨a.m,a.u,rfl,a.branch.restrict h.1 h.2⟩

/-- Uniqueness in physical variables, independent of how the functions are
represented outside the fluid. Only the two central densities must agree. -/
theorem vacuum_unique_density {S : ℝ} {n v : ℝ → ℝ}
    (p : Branch κ χ mf G c hp R m u) (b : Vacuum R m u)
    (q : Branch κ χ mf G c hp S n v) (d : Vacuum S n v)
    (he : densityEnergy κ χ (u 0) mf c hp = densityEnergy κ χ (v 0) mf c hp) :
    R = S ∧ EqOn m n (Icc 0 R) ∧ EqOn u v (Icc 0 R) := by
  have hρ := densityEnergy_pos κ χ _ mf c hp p.hκ p.hχ q.huc p.hmf p.hc p.hhp
  have h := density_param p.hκ p.hχ p.hmf p.hc p.hhp hρ
  exact vacuum_unique p b q d (h.unique ⟨p.huc,he⟩ ⟨q.huc,rfl⟩)

/-- There is exactly one positive real first vacuum radius for the prescribed
density, stated directly with the original Branch and Vacuum predicates. -/
theorem first_vacuum_radius (hκ : 0 < κ) (hχ : 0 ≤ χ) (hmf : 0 < mf)
    (hG : 0 < G) (hc : 0 < c) (hhp : 0 < hp) (hρ : 0 < ρ) :
    ∃! R : ℝ, 0 < R ∧ ∃ m u : ℝ → ℝ, Branch κ χ mf G c hp R m u ∧
      Vacuum R m u ∧ densityEnergy κ χ (u 0) mf c hp = ρ := by
  obtain ⟨a,ha,_⟩ := global_density hκ hχ hmf hG hc hhp hρ
  refine ⟨a.R,⟨a.branch.hR,a.m,a.u,a.branch,a.vacuum,ha⟩,?_⟩
  rintro S ⟨_,m,u,q,d,he⟩
  exact (vacuum_unique_density q d a.branch a.vacuum (he.trans ha.symm)).1

/-- Corollaries 1.3 and 1.4 in a single statement for prescribed density.
Uniqueness for the datum alone is proved separately by global_density. -/
theorem global_star (hκ : 0 < κ) (hχ : 0 ≤ χ) (hmf : 0 < mf)
    (hG : 0 < G) (hc : 0 < c) (hhp : 0 < hp) (hρ : 0 < ρ) :
    ∃! a : Star κ χ mf G c hp, a.density 0 = ρ ∧ 0 < a.R ∧ 0 < a.m a.R ∧
      IsLeast {r : ℝ | 0 ≤ r ∧ a.density r = 0} a.R ∧
      IsLeast {r : ℝ | 0 ≤ r ∧ a.pressure r = 0} a.R ∧
      4*G*a.m a.R/c^2 < a.R ∧
      (∀ r : ℝ, 0 < r → 2*G*a.m r/(r*c^2) < 1/2) ∧
      (∀ r : ℝ, 0 < r → ¬ NullCircleAt r c (a.phi r) (deriv a.phi r)) := by
  obtain ⟨a,ha,hu⟩ := global_density hκ hχ hmf hG hc hhp hρ
  exact ⟨a,⟨ha,a.branch.hR,a.mass_pos,a.first_matter_zero.1,a.first_matter_zero.2,
    a.radius_bound,a.compactness,a.no_light_rings⟩,fun b hb => hu b hb.1⟩

/-- Theorem 1.5 with existence. The threshold is chosen before the central
enthalpy, the four physical scales, and the solution. -/
theorem global_sonic (κ χ : ℝ) (hκ : 0 < κ) (hχ : 0 ≤ χ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {mf G c hp H : ℝ}, 0 < mf → 0 < G → 0 < c → 0 < hp →
      0 < H → H < ε → ∃! a : Star κ χ mf G c hp, enthalpy κ (a.u 0) = H ∧ a.sonic := by
  obtain ⟨ε,hε,hs⟩ := physical_sonic_RAR κ χ hκ hχ
  refine ⟨ε,hε,?_⟩
  intro mf G c hp H hmf hG hc hhp hH hsmall
  obtain ⟨a,ha,hu⟩ := global_enthalpy hκ hχ hmf hG hc hhp hH
  have hlim : enthalpy κ (a.u 0) < ε := lt_of_eq_of_lt ha hsmall
  exact ⟨a,⟨ha,hs a.branch a.vacuum hlim⟩,fun b hb => hu b hb.1⟩

end KineticCMP.RAR
