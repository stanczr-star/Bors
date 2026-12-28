import KineticCMP.Radial

/-!
# The mass equation across the centre and the vacuum boundary

The matter terms vanish at zero cutoff. The one-sided interior derivatives
of the mass tend to zero at both ends, so the constant extensions satisfy
the same classical mass equation at the junctions.
-/

noncomputable section
namespace KineticCMP.RAR
open Set Filter RARTOV RARTOV.AppendixB
open scoped Topology

@[simp] theorem densityEnergy_zero (κ χ mf c hp : ℝ) :
    densityEnergy κ χ 0 mf c hp = 0 := by
  simp [densityEnergy, momentA, momentB, cutoff]

@[simp] theorem pressureMass_zero (κ χ mf c hp : ℝ) :
    pressureMass κ χ 0 mf c hp = 0 := by
  simp [pressureMass, momentA, cutoff]

variable {κ χ mf G c hp R : ℝ} {m u : ℝ → ℝ}

/-- The regular mass equation holds at every nonnegative radius, including
the centre and the surface, when the mass is extended by constants and the
cutoff vanishes in the exterior. -/
theorem Branch.full_mass_deriv (p : Branch κ χ mf G c hp R m u) (q : Vacuum R m u)
    (hleft : ∀ r : ℝ, r ≤ 0 → m r = 0)
    (hright : ∀ r : ℝ, R ≤ r → m r = m R ∧ u r = 0)
    (r : ℝ) (hr : 0 ≤ r) :
    HasDerivAt m (4*Real.pi*r^2*densityEnergy κ χ (u r) mf c hp) r := by
  have hd : DifferentiableOn ℝ m (Ioo 0 R) :=
    fun t ht => (p.dm t ht).differentiableAt.differentiableWithinAt
  rcases eq_or_lt_of_le hr with h | h
  · subst r
    have hl : HasDerivWithinAt m 0 (Iic 0) 0 :=
      (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr hleft p.hm0
    have hr' : HasDerivWithinAt m 0 (Ici 0) 0 := by
      apply hasDerivWithinAt_Ici_of_tendsto_deriv hd p.hm.continuousWithinAt
        (Ioo_mem_nhdsGT p.hR)
      have hρ := (hasDerivAt_densityEnergy κ χ _ mf c hp p.hκ p.hχ
        p.huc.1 p.huc.2).continuousAt.comp p.hu0
      have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have he := ((ht.pow 2).const_mul (4*Real.pi)).mul
        (hρ.tendsto.mono_left nhdsWithin_le_nhds)
      rw [zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, zero_mul] at he
      apply he.congr'
      filter_upwards [Ioo_mem_nhdsGT p.hR] with t ht'
      exact (p.dm t ht').deriv.symm
    simpa using hl.union hr'
  rcases lt_trichotomy r R with hR | hR | hR
  · exact p.dm r ⟨h,hR⟩
  · subst r
    have hl : HasDerivWithinAt m 0 (Iic R) R := by
      apply hasDerivWithinAt_Iic_of_tendsto_deriv hd q.hm.continuousWithinAt
        (Ioo_mem_nhdsLT p.hR)
      have hu : Tendsto u (𝓝[<] R) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
        · rw [← q.hz]
          exact q.hu.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsLT p.hR] with t ht
          exact (p.hu t ht).1
      have hρ := (tendsto_densityEnergy_zero κ χ mf c hp p.hκ p.hχ p.hhp.ne').comp hu
      have ht : Tendsto (fun t : ℝ => t) (𝓝[<] R) (𝓝 R) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have he := ((ht.pow 2).const_mul (4*Real.pi)).mul hρ
      rw [mul_zero] at he
      apply he.congr'
      filter_upwards [Ioo_mem_nhdsLT p.hR] with t ht'
      exact (p.dm t ht').deriv.symm
    have hr' : HasDerivWithinAt m 0 (Ici R) R :=
      (hasDerivAt_const R (m R)).hasDerivWithinAt.congr (fun t ht => (hright t ht).1) rfl
    simpa [q.hz] using hl.union hr'
  · rw [(hright r hR.le).2, densityEnergy_zero, mul_zero]
    apply (hasDerivAt_const r (m R)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hR] with t ht
    exact (hright t (le_of_lt ht)).1

end KineticCMP.RAR
