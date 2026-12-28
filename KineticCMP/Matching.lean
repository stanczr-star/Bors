import KineticCMP.Radial
import KineticCMP.Enthalpy
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Optical geometry of a cutoff star

The interior potential is Φ(R) − H. We prove that it joins the
Schwarzschild potential differentiably at the first zero of the cutoff.
Thus the light-ring test uses the derivative of one function everywhere.
-/

noncomputable section
namespace KineticCMP.RAR
open Set Filter RARTOV RARTOV.PhysicalBridge
open RARTOV.AppendixB hiding enthalpy
open scoped Topology
set_option maxHeartbeats 1500000

def interiorPhi (κ G M c R : ℝ) (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  exteriorPhi G M c R - enthalpy κ (u r)

def stellarPhi (κ G M c R : ℝ) (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r < R then interiorPhi κ G M c R u r else exteriorPhi G M c r

variable {κ χ mf G c hp R : ℝ} {m u : ℝ → ℝ}

namespace Branch
variable (p : Branch κ χ mf G c hp R m u)
include p

/-- Differentiate the normalized interior potential in physical radius. -/
theorem interior_deriv (r : ℝ) (hr : r ∈ Ioo 0 R) :
    HasDerivAt (interiorPhi κ G (m R) c R u)
      ((compactnessRatio G c r (m r) + kineticW κ χ (u r)*phaseDensity κ χ mf G c hp u r) /
        (2*(1-compactnessRatio G c r (m r)))/r) r := by
  have hs := Real.log_lt_log hr.1 hr.2
  have h := phase_H_deriv p.hκ p.hχ p.hc (p.hu _ (p.inside _ hs))
    (p.flow _ hs).hx1 (p.du _ (p.inside _ hs))
  have hd := (h.comp r (Real.hasDerivAt_log hr.1.ne')).const_sub (exteriorPhi G (m R) c R)
  unfold X Y at hd
  rw [Real.exp_log hr.1, neg_div, neg_mul, neg_neg, ← div_eq_mul_inv] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr.1] with t ht
  simp only [interiorPhi, Function.comp_apply, Real.exp_log (show 0 < t from ht)]

variable (q : Vacuum R m u)
include q

/-- The left derivative at R agrees with the Schwarzschild value. -/
theorem surface_left :
    HasDerivWithinAt (interiorPhi κ G (m R) c R u)
      (compactnessRatio G c R (m R) / (2*(1-compactnessRatio G c R (m R)))/R)
      (Iic R) R := by
  have hr : Ioo 0 R ∈ 𝓝[<] R := Ioo_mem_nhdsLT p.hR
  refine hasDerivWithinAt_Iic_of_tendsto_deriv ?_ ?_ hr ?_
  · intro r h
    exact (p.interior_deriv r h).differentiableAt.differentiableWithinAt
  · have hh : 0 < 1 - κ * u R := by simp [q.hz]
    exact ((continuousAt_const (y := exteriorPhi G (m R) c R)).sub ((enthalpy_cont hh).comp q.hu)).continuousWithinAt
  · obtain ⟨hx,hy,hu⟩ := p.endpoints q
    have hw := ((tendsto_kineticW_over_u κ χ p.hκ p.hχ).comp hu).mul
      (hu.mono_right nhdsWithin_le_nhds)
    have hn := sub_pos.mpr ((p.surface_half q).trans (show (1:ℝ)/2 < 1 by norm_num))
    have h := (hx.add (hw.mul hy)).div ((hx.const_sub 1).const_mul 2)
      (by positivity)
    rw [mul_zero, add_zero] at h
    have hl : Tendsto Real.log (𝓝[<] R) (𝓝[<] (Real.log R)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(Real.continuousAt_log
        p.hR.ne').continuousWithinAt, ?_⟩
      filter_upwards [hr] with t ht
      exact Real.log_lt_log ht.1 ht.2
    have hid : Tendsto (fun r => r) (𝓝[<] R) (𝓝 R) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    refine ((h.comp hl).div hid p.hR.ne').congr' ?_
    filter_upwards [hr] with t ht
    simp only [Pi.div_apply, Function.comp_apply, X, Y, Real.exp_log ht.1,
      div_mul_cancel₀ _ (p.hu t ht).1.ne', (p.interior_deriv t ht).deriv]

/-- Two-sided differentiability of the matched lapse potential at the surface. -/
theorem surface_deriv :
    HasDerivAt (stellarPhi κ G (m R) c R u)
      (compactnessRatio G c R (m R)/(2*(1-compactnessRatio G c R (m R)))/R) R := by
  have he : stellarPhi κ G (m R) c R u R = interiorPhi κ G (m R) c R u R := by
    simp [stellarPhi, interiorPhi, q.hz, enthalpy]
  have hl := (p.surface_left q).congr (f₁ := stellarPhi κ G (m R) c R u)
    (fun t ht => by
      rcases lt_or_eq_of_le (show t ≤ R from ht) with h | h
      · simp [stellarPhi, h]
      · subst t; exact he) he
  have hx : 2*G*m R/(R*c^2) < 1 := (p.surface_half q).trans (by norm_num)
  have hr := (exteriorPhi_deriv p.hc p.hR hx).hasDerivWithinAt (s := Ici R)
  have hr' := hr.congr (f₁ := stellarPhi κ G (m R) c R u)
    (fun t ht => ite_eq_right (not_lt.mpr ht)) (ite_eq_right (lt_irrefl R))
  exact (hl.union hr').hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)

/-- The same potential and the same strict optical bound work throughout
the fluid, on the matching sphere and everywhere in the vacuum. -/
theorem metric_data (r : ℝ) (hr : 0 < r) :
    ∃ d x z : ℝ, HasDerivAt (stellarPhi κ G (m R) c R u) d r ∧ x < 1 ∧
      r*d = (x+z)/(2*(1-x)) ∧ 3*x+z < 1671/1000 := by
  by_cases h : r < R
  · have hd := p.interior_deriv r ⟨hr, h⟩
    refine ⟨_, _, kineticW κ χ (u r)*phaseDensity κ χ mf G c hp u r,
      hd.congr_of_eventuallyEq ?_, p.margin r ⟨hr,h⟩, mul_div_cancel₀ _ hr.ne',
      (p.radial_bounds r ⟨hr,h⟩).refined⟩
    filter_upwards [Iio_mem_nhds h] with t ht
    simp [stellarPhi, show t < R from ht]
  · have hRr := le_of_not_gt h
    have hg := exterior_gap p.hc p.hR (p.radius q) hRr
    have hx : 2*G*m R/(r*c^2) < 1 := by linarith only [hg]
    refine ⟨(2*G*m R/(r*c^2))/(2*(1-2*G*m R/(r*c^2)))/r, _, 0, ?_, hx,
      by rw [mul_div_cancel₀ _ hr.ne', add_zero], by linarith only [hg]⟩
    rcases eq_or_lt_of_le hRr with he | he
    · subst r
      exact p.surface_deriv q
    · apply (exteriorPhi_deriv p.hc hr hx).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds he] with t ht
      exact ite_eq_right (not_lt.mpr (le_of_lt (show R < t from ht)))

/-- Corollary 1.4 for the complete matched metric. At no positive radius
can the null equation and the radial circular geodesic equation both hold. -/
theorem no_light_rings (r : ℝ) (hr : 0 < r) :
    ¬ NullCircleAt r c (stellarPhi κ G (m R) c R u r)
      (deriv (stellarPhi κ G (m R) c R u) r) := by
  obtain ⟨d,x,z,hd,hx,hE,hgap⟩ := p.metric_data q r hr
  rw [hd.deriv]
  exact no_circle_of_gap p.hc hx hE (hgap.trans (by norm_num))

/-- The optical radius is strictly increasing through the vacuum boundary. -/
theorem increasing_optical_radius :
    StrictMonoOn (opticalRadius (stellarPhi κ G (m R) c R u)) (Ioi 0) := by
  apply opticalRadius_strictMono (convex_Ioi _)
  intro r hr
  obtain ⟨d,x,z,hd,hx,hE,hgap⟩ := p.metric_data q r hr
  exact ⟨d, x, z, hd, hx, hE, hgap.trans (by norm_num)⟩

end Branch
end KineticCMP.RAR
