import KineticCMP.GlobalMass
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# The pressure equation up to and beyond the first vacuum

The TOV equation in mass-density units follows by the chain rule in the
matter region. The factor ρ + Π tends to zero at the surface, and the
compactness estimate controls the denominator. The two one-sided
pressure derivatives therefore agree there.
-/

noncomputable section
namespace KineticCMP.RAR
open Set Filter RARTOV RARTOV.AppendixB
open scoped Topology

variable {κ χ mf G c hp R : ℝ} {m u : ℝ → ℝ}

/-- The interior pressure derivative, with the cutoff derivative eliminated. -/
theorem Branch.pressure_deriv (p : Branch κ χ mf G c hp R m u) {r : ℝ}
    (hr : r ∈ Ioo 0 R) :
    HasDerivAt (fun t => pressureMass κ χ (u t) mf c hp)
      (-G * (densityEnergy κ χ (u r) mf c hp + pressureMass κ χ (u r) mf c hp) *
        (m r + 4*Real.pi*r^3*pressureMass κ χ (u r) mf c hp) /
        (c^2*r^2*(1-compactnessRatio G c r (m r)))) r := by
  have v := p.hu r hr
  have hd := (hasDerivAt_pressureMass κ χ _ mf c hp p.hκ p.hχ v.1 v.2).differentiableAt.hasDerivAt
  rw [pressureMass_derivative_enthalpy κ χ _ mf c hp p.hκ p.hχ v.1 v.2] at hd
  have hb : 0 < beta κ (u r) := div_pos p.hκ v.2
  have hc := p.hc
  have hn := sub_pos.mpr (p.margin r hr)
  have := hr.1
  convert hd.comp r (p.du r hr) using 1 <;> try rfl
  field_simp

/-- The left pressure derivative at the first vacuum is zero. -/
theorem Branch.pressure_surface (p : Branch κ χ mf G c hp R m u) (q : Vacuum R m u) :
    HasDerivWithinAt (fun t => pressureMass κ χ (u t) mf c hp) 0 (Iic R) R := by
  have hu : Tendsto u (𝓝[<] R) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · rw [← q.hz]
      exact q.hu.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT p.hR] with t ht
      exact (p.hu t ht).1
  have hρ := (tendsto_densityEnergy_zero κ χ mf c hp p.hκ p.hχ p.hhp.ne').comp hu
  have hP : Tendsto (fun t => pressureMass κ χ (u t) mf c hp) (𝓝[<] R) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hρ
    · filter_upwards [Ioo_mem_nhdsLT p.hR] with t ht
      exact (pressureMass_pos κ χ _ mf c hp p.hκ p.hχ (p.hu t ht) p.hmf p.hc p.hhp).le
    · filter_upwards [Ioo_mem_nhdsLT p.hR] with t ht
      have v := p.hu t ht
      have ha := momentA_pos κ χ _ p.hκ p.hχ v.1 v.2
      have hb := momentB_pos κ χ _ p.hκ p.hχ v.1 v.2
      have hK := kineticConstant_pos mf c hp p.hmf p.hc p.hhp
      simp only [Function.comp_apply, pressureMass, densityEnergy]
      nlinarith only [mul_pos hK ha, mul_pos hK hb]
  have hcont : ContinuousWithinAt (fun t => pressureMass κ χ (u t) mf c hp) (Iio R) R := by
    simpa only [ContinuousWithinAt, q.hz, pressureMass_zero] using hP
  apply hasDerivWithinAt_Iic_of_tendsto_deriv
    (fun t ht => (p.pressure_deriv ht).differentiableAt.differentiableWithinAt)
    (hcont.mono Ioo_subset_Iio_self) (Ioo_mem_nhdsLT p.hR)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] R) (𝓝 R) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hm : Tendsto m (𝓝[<] R) (𝓝 (m R)) := q.hm.tendsto.mono_left nhdsWithin_le_nhds
  have hc := p.hc
  have hR := p.hR
  have hx : Tendsto (fun t => compactnessRatio G c t (m t)) (𝓝[<] R)
      (𝓝 (compactnessRatio G c R (m R))) :=
    (hm.const_mul (2*G)).div (ht.mul_const (c^2)) (by positivity)
  have hn : 0 < 1 - compactnessRatio G c R (m R) :=
    sub_pos.mpr ((p.surface_half q).trans (by norm_num))
  have hnum := ((hρ.add hP).const_mul (-G)).mul (hm.add (((ht.pow 3).const_mul (4*Real.pi)).mul hP))
  have hden := ((ht.pow 2).const_mul (c^2)).mul (hx.const_sub 1)
  have he := hnum.div hden (by positivity)
  rw [add_zero, mul_zero, zero_mul, zero_div] at he
  apply he.congr'
  filter_upwards [Ioo_mem_nhdsLT p.hR] with t ht'
  exact (p.pressure_deriv ht').deriv.symm

/-- The classical pressure equation holds at every positive radius, including
the vacuum surface and throughout the constant-mass exterior. -/
theorem Branch.full_pressure_deriv (p : Branch κ χ mf G c hp R m u) (q : Vacuum R m u)
    (hright : ∀ r : ℝ, R ≤ r → m r = m R ∧ u r = 0) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun t => pressureMass κ χ (u t) mf c hp)
      (-G * (densityEnergy κ χ (u r) mf c hp + pressureMass κ χ (u r) mf c hp) *
        (m r + 4*Real.pi*r^3*pressureMass κ χ (u r) mf c hp) /
        (c^2*r^2*(1-compactnessRatio G c r (m r)))) r := by
  rcases lt_or_ge r R with h | h
  · exact p.pressure_deriv ⟨hr, h⟩
  have hz : ∀ t ∈ Ici R, pressureMass κ χ (u t) mf c hp = 0 := by
    intro t ht
    rw [(hright t ht).2, pressureMass_zero]
  rw [(hright r h).2, pressureMass_zero, densityEnergy_zero, add_zero, mul_zero, zero_mul, zero_div]
  have hd : HasDerivWithinAt (fun t => pressureMass κ χ (u t) mf c hp) 0 (Ici R) r :=
    (hasDerivAt_const r (0:ℝ)).hasDerivWithinAt.congr hz (hz r h)
  rcases eq_or_lt_of_le h with he | hlt
  · subst r
    simpa using (p.pressure_surface q).union hd
  · exact hd.hasDerivAt (Ici_mem_nhds hlt)

end KineticCMP.RAR
