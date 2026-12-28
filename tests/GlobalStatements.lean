import KineticCMP

/-! Inspect the assumptions, including the convention in the vacuum. -/
open KineticCMP KineticCMP.RAR RARTOV.AppendixB

#check global_density
#check global_enthalpy
#check first_vacuum_radius
#check vacuum_unique_density
#check Branch.unique_completion
#check Star.admissible_radii
#check Star.mass_equation
#check Star.pressure_equation
#check global_star
#check global_sonic
#print KineticCMP.RAR.Star
#print Branch
#print Vacuum
#print Star.sonic
#print PhysicalSonicConclusion
