import KineticCMP.Path
import KineticCMP.Center

/-!
# From a regular radial RAR solution to the compactness and optical bounds

The inputs are the mass and cutoff equations in physical radius. A branch
can stop at any radius R. A finite vacuum boundary is a separate hypothesis.
-/
noncomputable section
namespace KineticCMP.RAR
open Set Filter RARTOV RARTOV.AppendixB RARTOV.PhysicalBridge
open scoped Topology
set_option maxHeartbeats 1500000

/-- A solution in the open TOV domain, regular at the centre.
The inequality in `margin` is the domain restriction for the denominator. -/
structure Branch (κ χ mf G c hp R : ℝ) (m u : ℝ → ℝ) : Prop where
  hκ : 0 < κ
  hχ : 0 ≤ χ
  hmf : 0 < mf
  hG : 0 < G
  hc : 0 < c
  hhp : 0 < hp
  hR : 0 < R
  hm0 : m 0 = 0
  hm : ContinuousAt m 0
  hu0 : ContinuousAt u 0
  huc : u 0 ∈ kineticDomain κ
  hu : ∀ r ∈ Ioo 0 R, u r ∈ kineticDomain κ
  margin : ∀ r ∈ Ioo 0 R, compactnessRatio G c r (m r) < 1
  dm : ∀ r ∈ Ioo 0 R, HasDerivAt m
    (4*Real.pi*r^2*densityEnergy κ χ (u r) mf c hp) r
  du : ∀ r ∈ Ioo 0 R, HasDerivAt u
    (-G*(m r + 4*Real.pi*r^3*pressureMass κ χ (u r) mf c hp) /
      (c^2*r^2*beta κ (u r)*(1-compactnessRatio G c r (m r)))) r

/-- Continuous extension to the first zero of the cutoff. -/
structure Vacuum (R : ℝ) (m u : ℝ → ℝ) : Prop where
  hm : ContinuousAt m R
  hu : ContinuousAt u R
  hz : u R = 0

variable {κ χ mf G c hp R : ℝ} {m u : ℝ → ℝ}

/-- The fixed point from the original project supplies an actual local solution. -/
theorem ofSeed {uc : ℝ} (S : CenterSeed κ χ mf G c hp uc)
    (hκ : 0 < κ) (hχ : 0 ≤ χ) (hmf : 0 < mf) (hG : 0 < G)
    (hc : 0 < c) (hhp : 0 < hp) :
    Branch κ χ mf G c hp S.radius S.mass S.potential := by
  refine ⟨hκ, hχ, hmf, hG, hc, hhp, S.radius_pos, S.mass_at_zero,
    S.continuous_mass.continuousAt, S.continuous_potential.continuousAt,
    S.potential_physical 0 ⟨le_rfl, S.radius_pos.le⟩,
    fun r hr => S.potential_physical r ⟨hr.1.le, hr.2.le⟩, ?_, ?_, ?_⟩
  · intro r hr
    exact (S.horizonFree hG.ne' hc.ne' r ⟨hr.1.le, hr.2.le⟩).trans_lt (by norm_num)
  · exact fun r hr => S.hasDerivAt_mass hG.ne' hc.ne' r ⟨hr.1.le, hr.2.le⟩
  · exact fun r hr => S.hasDerivAt_potential_TOV hκ hG.ne' hc.ne' r ⟨hr.1, hr.2.le⟩

theorem exists_regular_branch {uc : ℝ} (hκ : 0 < κ) (hχ : 0 ≤ χ) (hmf : 0 < mf)
    (hG : 0 < G) (hc : 0 < c) (hhp : 0 < hp) (huc : uc ∈ kineticDomain κ) :
    ∃ (R : ℝ) (m u : ℝ → ℝ), u 0 = uc ∧ Branch κ χ mf G c hp R m u := by
  obtain ⟨S⟩ := exists_centerSeed κ χ mf G c hp uc hκ hχ huc
  exact ⟨_, _, _, S.potential_at_zero, ofSeed S hκ hχ hmf hG hc hhp⟩

namespace Branch
variable (p : Branch κ χ mf G c hp R m u)
include p

theorem inside (s : ℝ) (hs : s < Real.log R) : Real.exp s ∈ Ioo 0 R :=
  ⟨Real.exp_pos _, (Real.lt_log_iff_exp_lt p.hR).mp hs⟩

theorem center : Tendsto (X G c m) atBot (𝓝 0) ∧
    Tendsto (ray (X G c m) (Y κ χ mf G c hp u)) atBot (𝓝 3) :=
  center_limits p.hκ p.hχ p.hmf p.hG p.hc p.hhp p.hR p.huc p.hm0 p.hm p.hu0 p.dm

/-- Supports either an interior endpoint or the continuous vacuum endpoint. -/
theorem mass_pos (r : ℝ) (hr : r ∈ Ioc 0 R) (hcont : ContinuousAt m r) :
    0 < m r := by
  have ha : StrictMonoOn m (Icc 0 r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro t ht
      rcases eq_or_lt_of_le ht.1 with h | h
      · exact h ▸ p.hm.continuousWithinAt
      rcases eq_or_lt_of_le ht.2 with he | he
      · exact he.symm ▸ hcont.continuousWithinAt
      exact (p.dm t ⟨h, he.trans_le hr.2⟩).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have h : t ∈ Ioo 0 R := ⟨ht.1, ht.2.trans_le hr.2⟩
      rw [(p.dm t h).deriv]
      have hd := densityEnergy_pos κ χ _ mf c hp p.hκ p.hχ (p.hu t h) p.hmf p.hc p.hhp
      have := ht.1
      positivity
  have h := ha (left_mem_Icc.mpr hr.1.le) (right_mem_Icc.mpr hr.1.le) hr.1
  rwa [p.hm0] at h

theorem potential_lt (r : ℝ) (hr : r ∈ Ioo 0 R) : u r < u 0 := by
  have ha : StrictAntiOn u (Icc 0 r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · intro t ht
      rcases eq_or_lt_of_le ht.1 with h | h
      · exact h ▸ p.hu0.continuousWithinAt
      exact (p.du t ⟨h, ht.2.trans_lt hr.2⟩).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have h : t ∈ Ioo 0 R := ⟨ht.1, ht.2.trans hr.2⟩
      rw [(p.du t h).deriv]
      have hd := pressureMass_pos κ χ _ mf c hp p.hκ p.hχ (p.hu t h) p.hmf p.hc p.hhp
      have hm := p.mass_pos t ⟨ht.1, h.2.le⟩ (p.dm t h).continuousAt
      have hb : 0 < beta κ (u t) := div_pos p.hκ (p.hu t h).2
      have hn := sub_pos.mpr (p.margin t h)
      have := ht.1
      have := p.hc
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos p.hG)
        (by positivity)) (by positivity)
  exact ha (left_mem_Icc.mpr hr.1.le) (right_mem_Icc.mpr hr.1.le) hr.1

theorem flow (s : ℝ) (hs : s < Real.log R) :
    XYAt (X G c m) (Y κ χ mf G c hp u) (fun z => kineticW κ χ (u (Real.exp z)))
      (fun z => kineticSlope κ χ (u (Real.exp z))) s := by
  have hr := p.inside s hs
  have hu := p.hu _ hr
  let M := kineticMoments κ χ (u (Real.exp s)) p.hκ p.hχ hu.1 hu.2
  refine ⟨?_, p.margin _ hr, ?_, M.w_pos, M.w_lt_one_third.le, M.a_pos, M.slope_envelope,
    phase_x_derivative κ χ mf G c hp m u s p.hc (p.dm _ hr),
    phase_y_derivative κ χ mf G c hp m u s p.hκ p.hχ p.hmf p.hc p.hhp hu.1 hu.2
      (p.margin _ hr) (p.du _ hr)⟩
  · have hm := p.mass_pos _ ⟨hr.1, hr.2.le⟩ (p.dm _ hr).continuousAt
    have := p.hG
    have := p.hc
    unfold X compactnessRatio
    positivity
  · have hd := densityEnergy_pos κ χ _ mf c hp p.hκ p.hχ hu p.hmf p.hc p.hhp
    have := p.hG
    have := p.hc
    unfold Y phaseDensity
    positivity

theorem bounds (s : ℝ) (hs : s < Real.log R) :
    Bounds (X G c m s) (Y κ χ mf G c hp u s) (kineticW κ χ (u (Real.exp s))) :=
  regular_bounds (fun z hz => p.flow z (hz.trans_lt hs)) p.center.1 p.center.2

/-- Theorem 1.2 and Corollary 1.4 in physical radius, for all positive interior radii. -/
theorem radial_bounds (r : ℝ) (hr : r ∈ Ioo 0 R) :
    Bounds (compactnessRatio G c r (m r)) (phaseDensity κ χ mf G c hp u r)
      (kineticW κ χ (u r)) := by
  have h := p.bounds (Real.log r) (Real.log_lt_log hr.1 hr.2)
  unfold X Y at h
  rwa [Real.exp_log hr.1] at h

theorem no_interior {r v d : ℝ} (hr : r ∈ Ioo 0 R)
    (hE : r*d = (compactnessRatio G c r (m r) +
      kineticW κ χ (u r)*phaseDensity κ χ mf G c hp u r) /
        (2*(1-compactnessRatio G c r (m r)))) : ¬ NullCircleAt r c v d :=
  (p.radial_bounds r hr).no_circle p.hc hE

variable (q : Vacuum R m u)
include q

theorem surface_pos : 0 < compactnessRatio G c R (m R) := by
  have hm := p.mass_pos R ⟨p.hR, le_rfl⟩ q.hm
  have := p.hG
  have := p.hc
  have := p.hR
  unfold compactnessRatio
  positivity

theorem endpoints :
    Tendsto (X G c m) (𝓝[<] (Real.log R)) (𝓝 (compactnessRatio G c R (m R))) ∧
    Tendsto (Y κ χ mf G c hp u) (𝓝[<] (Real.log R)) (𝓝 0) ∧
    Tendsto (fun s => u (Real.exp s)) (𝓝[<] (Real.log R)) (𝓝[>] 0) := by
  have he : Tendsto Real.exp (𝓝[<] (Real.log R)) (𝓝 R) := by
    have h : Tendsto Real.exp (𝓝[<] (Real.log R)) (𝓝 (Real.exp (Real.log R))) :=
      Real.continuous_exp.continuousAt.continuousWithinAt
    rwa [Real.exp_log p.hR] at h
  have hu : Tendsto (fun s => u (Real.exp s)) (𝓝[<] (Real.log R)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h := q.hu.tendsto.comp he
      rwa [q.hz] at h
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (p.hu _ (p.inside s hs)).1
  refine ⟨?_, ?_, hu⟩
  · have := p.hR
    have := p.hc
    exact ((q.hm.tendsto.comp he).const_mul (2*G)).div (he.mul_const (c^2)) (by positivity)
  · have hd := (tendsto_densityEnergy_zero κ χ mf c hp p.hκ p.hχ p.hhp.ne').comp hu
    have h := (((he.pow 2).const_mul (8*Real.pi*G)).mul hd).div_const (c^2)
    rw [mul_zero, zero_div] at h
    exact h

theorem surface_half : compactnessRatio G c R (m R) < 1/2 :=
  vacuum_half (p.surface_pos q) (p.endpoints q).1 (p.endpoints q).2.1
    (fun s hs => (p.bounds s hs).half) (fun s hs => (p.flow s hs).dx)

/-- The radius estimate of Corollary 1.3, conditional on the vacuum endpoint. -/
theorem radius : 4*G*m R/c^2 < R := surface_radius p.hc p.hR (p.surface_half q)

/-- Includes the boundary itself. -/
theorem no_exterior {r : ℝ} (hr : R ≤ r) :
    ¬ NullCircleAt r c (exteriorPhi G (m R) c r) (deriv (exteriorPhi G (m R) c) r) :=
  no_schwarzschild_light_ring p.hc p.hR (p.radius q) hr

end Branch
end KineticCMP.RAR
