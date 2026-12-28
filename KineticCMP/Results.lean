import KineticCMP.Radial
import KineticCMP.Enthalpy
import KineticCMP.PhysicalSonic

/-!
# The sonic theorem for the physical cutoff distribution

The abstract branch in Section 9 is constructed from the radial TOV
equations and the centre and vacuum data. The estimate on central enthalpy
is uniform in the remaining physical scales at fixed κ and χ.
-/

noncomputable section

open Set Filter RARTOV RARTOV.PhysicalBridge RARTOV.AppendixC
open RARTOV.AppendixB hiding enthalpy
open scoped Topology

namespace KineticCMP.RAR

variable {κ χ mf G c hp R : ℝ} {m u : ℝ → ℝ}

/-- Identification of the moving sonic line and the original phase equation. -/
private theorem sonic_factor {v : ℝ} (hκ : 0 < κ) (hχ : 0 ≤ χ)
    (hu : v ∈ kineticDomain κ) (hw : 0 < kineticW κ χ v)
    (ha : 0 < kineticSlope κ χ v) :
    2 / sonicB κ χ (enthalpy κ v) = (1 + kineticW κ χ v) / (2 * kineticSlope κ χ v) := by
  rw [sonicB_eq κ χ _ hκ hχ (enthalpy_pos hκ hu)]
  unfold sonicW
  rw [cutoff_inv hκ hu]
  have hw1 := (add_pos zero_lt_one hw).ne'
  field_simp [hw1, ha.ne']
  norm_num

/-- The physical TOV branch supplies all the data used in the sonic argument.
In particular its rescaled-density derivative is obtained from the mass and
potential equations and the derivative of the kinetic density integral. -/
theorem Branch.sonic_branch (p : Branch κ χ mf G c hp R m u) (q : Vacuum R m u) :
    SonicBranch (Real.log R) (enthalpy κ (u 0)) (compactnessRatio G c R (m R))
      (X G c m) (Y κ χ mf G c hp u) (fun s => enthalpy κ (u (Real.exp s)))
      (sonicB κ χ) (sonicW κ χ) := by
  obtain ⟨hx0,ht0⟩ := p.center
  obtain ⟨hxr,hyr,hur⟩ := p.endpoints q
  refine ⟨enthalpy_pos p.hκ p.huc, p.surface_pos q, hx0, ht0, ?_, hxr, hyr, ?_,
    fun s hs => (p.flow s hs).hx, fun s hs => (p.flow s hs).hx1,
    fun s hs => (p.flow s hs).hy, fun s hs => (p.bounds s hs).wedge,
    fun s hs => enthalpy_pos p.hκ (p.hu _ (p.inside s hs)), ?_,
    fun s hs => (p.flow s hs).dx, ?_, ?_⟩
  · exact (enthalpy_cont p.huc.2).tendsto.comp
      (p.hu0.tendsto.comp Real.tendsto_exp_atBot)
  · have hc := (enthalpy_cont (κ := κ) (v := 0) (by simp)).tendsto
    rw [show enthalpy κ 0 = 0 by simp [enthalpy]] at hc
    exact hc.comp (hur.mono_right nhdsWithin_le_nhds)
  · intro s hs
    have hu := p.potential_lt _ (p.inside s hs)
    exact neg_le_neg (Real.log_lt_log p.huc.2
      (sub_lt_sub_left (mul_lt_mul_of_pos_left hu p.hκ) 1)).le
  · intro s hs
    have hu := p.hu _ (p.inside s hs)
    have f := p.flow s hs
    rw [sonic_factor p.hκ p.hχ hu f.hw f.ha]
    unfold sonicW
    rw [cutoff_inv p.hκ hu]
    exact f.dy
  · intro s hs
    have hu := p.hu _ (p.inside s hs)
    unfold sonicW
    rw [cutoff_inv p.hκ hu]
    exact phase_H_deriv p.hκ p.hχ p.hc hu (p.flow s hs).hx1 (p.du _ (p.inside s hs))

/-- Theorem 1.5 for the kinetic RAR integrals in physical radius r.
The input includes the regular radial solution and a finite first vacuum.
The central enthalpy threshold is chosen before the solution and the scales.
The conclusion includes the unique transverse sonic point, the unique strict
maxima of r²ρ and m/r and their strict ordering within (0,R). -/
theorem physical_sonic_RAR (κ χ : ℝ) (hκ : 0 < κ) (hχ : 0 ≤ χ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {mf G c hp R : ℝ} {m u : ℝ → ℝ},
      Branch κ χ mf G c hp R m u → Vacuum R m u → enthalpy κ (u 0) < ε →
      PhysicalSonicConclusion R (X G c m) (Y κ χ mf G c hp u)
        (fun s => enthalpy κ (u (Real.exp s))) (sonicB κ χ) (sonicW κ χ)
        m (fun r => densityEnergy κ χ (u r) mf c hp) := by
  obtain ⟨ε,hε,ht⟩ := physical_sonic (sonicLaw κ χ hκ hχ)
  refine ⟨ε,hε,?_⟩
  intro mf G c hp R m u p q hh
  exact ht p.hR p.hG p.hc hh (p.sonic_branch q) (fun _ _ => rfl) (fun _ _ => rfl)

end KineticCMP.RAR
