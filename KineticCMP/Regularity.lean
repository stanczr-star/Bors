import KineticCMP.Global
import KineticCMP.GlobalMass

/-!
# Regularity of the matter fields at the centre

The global cutoff agrees with the regular central solution on a right
neighbourhood of zero. The constant extension to negative radii has the
same first derivative there.
-/

noncomputable section
namespace KineticCMP.RAR.Star
open Set RARTOV RARTOV.AppendixB

variable {κ χ mf G c hp : ℝ}

/-- The global cutoff has zero radial derivative at the centre. -/
theorem cutoff_deriv_zero (a : Star κ χ mf G c hp) : HasDerivAt a.u 0 0 := by
  have p := a.branch
  obtain ⟨s⟩ := exists_centerSeed κ χ mf G c hp _ p.hκ p.hχ p.huc
  have q := ofSeed s p.hκ p.hχ p.hmf p.hG p.hc p.hhp
  have hu := (a.contains q s.potential_at_zero).2.2
  have hr : HasDerivWithinAt a.u 0 (Ico 0 s.radius) 0 :=
    s.hasDerivAt_potential_center.hasDerivWithinAt.congr
      (fun _ ht => (hu ht).symm) s.potential_at_zero.symm
  have hl : HasDerivWithinAt a.u 0 (Iic 0) 0 :=
    (hasDerivAt_const (0:ℝ) (a.u 0)).hasDerivWithinAt.congr
      (fun t ht => (a.left t ht).2) rfl
  simpa using hl.union (hr.mono_of_mem_nhdsWithin (Ico_mem_nhdsGE s.radius_pos))

/-- The physical density has zero radial derivative at the centre. -/
theorem density_deriv_zero (a : Star κ χ mf G c hp) :
    HasDerivAt (fun r => densityEnergy κ χ (a.u r) mf c hp) 0 0 := by
  have p := a.branch
  have h := hasDerivAt_densityEnergy κ χ _ mf c hp p.hκ p.hχ p.huc.1 p.huc.2
  simpa only [mul_zero, Function.comp_def] using h.comp 0 a.cutoff_deriv_zero

/-- The pressure in mass-density units Π = P/c² has zero central derivative. -/
theorem pressure_deriv_zero (a : Star κ χ mf G c hp) :
    HasDerivAt (fun r => pressureMass κ χ (a.u r) mf c hp) 0 0 := by
  have p := a.branch
  have h := hasDerivAt_pressureMass κ χ _ mf c hp p.hκ p.hχ p.huc.1 p.huc.2
  simpa only [mul_zero, Function.comp_def] using h.comp 0 a.cutoff_deriv_zero

/-- The physical pressure P has zero central derivative. -/
theorem pressureEnergy_deriv_zero (a : Star κ χ mf G c hp) :
    HasDerivAt (fun r => pressureEnergy κ χ (a.u r) mf c hp) 0 0 := by
  have p := a.branch
  have h := hasDerivAt_pressureEnergy κ χ _ mf c hp p.hκ p.hχ p.huc.1 p.huc.2
  simpa only [mul_zero, Function.comp_def] using h.comp 0 a.cutoff_deriv_zero

end KineticCMP.RAR.Star
