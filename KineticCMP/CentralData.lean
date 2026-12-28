import KineticCMP.Enthalpy

/-!
# Specifying the centre by density or enthalpy

Both positive observables determine a unique physical cutoff. For the
density, the proof uses the endpoint limits of the exact kinetic integrals
and strict positivity of their density derivative.
-/

noncomputable section
namespace KineticCMP.RAR
open Set Filter RARTOV RARTOV.AppendixC
open RARTOV.AppendixB hiding enthalpy
open scoped Topology

/-- Every positive central density selects exactly one kinetic parameter. -/
theorem density_param {κ χ mf c hp ρ : ℝ} (hκ : 0 < κ) (hχ : 0 ≤ χ)
    (hmf : 0 < mf) (hc : 0 < c) (hhp : 0 < hp) (hρ : 0 < ρ) :
    ∃! v : ℝ, v ∈ kineticDomain κ ∧ densityEnergy κ χ v mf c hp = ρ := by
  let D := fun v => densityEnergy κ χ v mf c hp
  have hdom : kineticDomain κ = Ioo 0 (1/κ) := by
    ext v
    simp only [kineticDomain, mem_ofPred_eq, mem_Ioo, sub_pos, lt_div_iff₀ hκ, mul_comm v κ]
  have hcv : Convex ℝ (kineticDomain κ) := by rw [hdom]; exact convex_Ioo _ _
  have hcont : ContinuousOn D (kineticDomain κ) :=
    (contDiffOn_densityEnergy κ χ mf c hp hκ hχ).continuousOn
  have hmono : StrictMonoOn D (kineticDomain κ) := by
    apply strictMonoOn_of_deriv_pos hcv hcont
    intro v hv
    have hu := interior_subset hv
    unfold D
    rw [(hasDerivAt_densityEnergy κ χ v mf c hp hκ hχ hu.1 hu.2).deriv]
    exact densityEnergy_derivative_pos κ χ v mf c hp hκ hχ hu hmf hc hhp
  have hκ' : 0 < 1 / κ := one_div_pos.mpr hκ
  have hsurj : Ioi 0 ⊆ D '' kineticDomain κ := by
    refine hcv.isPreconnected.intermediate_value_Ioi ?_ ?_ hcont
      (tendsto_densityEnergy_zero κ χ mf c hp hκ hχ hhp.ne')
      (tendsto_densityEnergy_atTop κ χ mf c hp hκ hχ hmf hc hhp)
    · rw [hdom]
      exact le_principal_iff.mpr (Ioo_mem_nhdsGT hκ')
    · rw [hdom]
      exact le_principal_iff.mpr (Ioo_mem_nhdsLT hκ')
  obtain ⟨v,hv,he⟩ := hsurj hρ
  exact ⟨v, ⟨hv,he⟩, fun _ hw => hmono.injOn hw.1 hv (hw.2.trans he.symm)⟩

/-- Every positive central enthalpy selects exactly one kinetic parameter. -/
theorem enthalpy_param {κ H : ℝ} (hκ : 0 < κ) (hH : 0 < H) :
    ∃! v : ℝ, v ∈ kineticDomain κ ∧ enthalpy κ v = H := by
  refine ⟨uOfH κ H, ⟨uOfH_physical κ H hκ hH, ?_⟩, ?_⟩
  · have he : 1 - κ * uOfH κ H = Real.exp (-H) := by
      unfold uOfH
      field_simp [hκ.ne']
      ring
    rw [enthalpy, he, Real.log_exp, neg_neg]
  · intro v hv
    rw [← hv.2, cutoff_inv hκ hv.1]

end KineticCMP.RAR
