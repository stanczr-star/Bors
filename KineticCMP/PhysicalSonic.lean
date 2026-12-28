import KineticCMP.Sonic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The two physical radii

Use s = log r, choosing the reference length as one. The coordinate
change is local on (0,R) and requires no extension of the matter fields
across the centre or the surface. The two positive constants relating
the logarithmic phase variables to m/r and r²ρ cancel from all signs.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace KineticCMP

/-- A unique stationary point on the physical interval, with strict global maximality. -/
structure PhysicalPeak (f : ℝ → ℝ) (R peak : ℝ) : Prop where
  inside : peak ∈ Ioo 0 R
  at_peak : HasDerivAt f 0 peak
  stationary : ∀ r ∈ Ioo 0 R, deriv f r = 0 ↔ r = peak
  rising : ∀ r ∈ Ioo 0 peak, 0 < deriv f r
  falling : ∀ r ∈ Ioo peak R, deriv f r < 0
  maximum : ∀ r ∈ Ioo 0 R, r ≠ peak → f r < f peak

/-- Local inverse chain rule from a scaled curve in logarithmic radius.
Only the logarithmic profile needs to be known differentiable. -/
theorem radius_deriv {f g : ℝ → ℝ} {k R r : ℝ} (hk : 0 < k)
    (hfg : ∀ s < Real.log R, f s = k * g (Real.exp s))
    (hr : r ∈ Ioo 0 R) (hd : DifferentiableAt ℝ f (Real.log r)) :
    HasDerivAt g (deriv f (Real.log r) * r⁻¹ / k) r := by
  apply ((hd.hasDerivAt.comp r (Real.hasDerivAt_log hr.1.ne')).div_const k).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with z hz
  change g z = f (Real.log z) / k
  rw [hfg _ (Real.log_lt_log hz.1 hz.2), Real.exp_log hz.1, mul_div_cancel_left₀ _ hk.ne']

/-- Positive amplitude rescaling and the exponential coordinate change preserve
a unique stationary maximum and the signs of the derivative on both sides. -/
theorem physical_peak {f g : ℝ → ℝ} {p R k : ℝ} (hR : 0 < R)
    (hp : p < Real.log R) (hk : 0 < k)
    (hfg : ∀ s < Real.log R, f s = k * g (Real.exp s))
    (hd : ∀ s < Real.log R, DifferentiableAt ℝ f s)
    (h : SinglePeak f (Real.log R) p) : PhysicalPeak g R (Real.exp p) := by
  have ep : Real.exp p ∈ Ioo 0 R :=
    ⟨Real.exp_pos _, (Real.lt_log_iff_exp_lt hR).mp hp⟩
  have slope (r : ℝ) (hr : r ∈ Ioo 0 R) :=
    radius_deriv hk hfg hr (hd _ (Real.log_lt_log hr.1 hr.2))
  have he (r : ℝ) (hr : 0 < r) : Real.log r = p ↔ r = Real.exp p :=
    ⟨fun h₁ => (Real.exp_log hr).symm.trans (congrArg Real.exp h₁),
      fun h₁ => h₁.symm ▸ Real.log_exp p⟩
  refine ⟨ep, ?_, ?_, ?_, ?_, ?_⟩
  · have hh := slope _ ep
    rw [Real.log_exp, (h.stationary p hp).mpr rfl, zero_mul, zero_div] at hh
    exact hh
  · intro r hr
    rw [(slope r hr).deriv, div_eq_zero_iff, mul_eq_zero,
      (h.stationary _ (Real.log_lt_log hr.1 hr.2)), he r hr.1]
    simp only [hk.ne', inv_ne_zero hr.1.ne', or_false]
  · intro r hr
    rw [(slope r ⟨hr.1, hr.2.trans ep.2⟩).deriv]
    exact div_pos (mul_pos (h.rising _ ((Real.log_lt_iff_lt_exp hr.1).mpr hr.2))
      (inv_pos.mpr hr.1)) hk
  · intro r hr
    have hr0 := ep.1.trans hr.1
    rw [(slope r ⟨hr0,hr.2⟩).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (h.falling _ ((Real.lt_log_iff_exp_lt hr0).mpr hr.1)
        (Real.log_lt_log hr0 hr.2)) (inv_pos.mpr hr0)) hk
  · intro r hr hne
    have hs := Real.log_lt_log hr.1 hr.2
    have hh := h.maximum _ hs (mt (he r hr.1).mp hne)
    rw [hfg _ hs, Real.exp_log hr.1, hfg p hp] at hh
    exact (mul_lt_mul_iff_right₀ hk).mp hh

/-- The sonic defect along the star in physical radius. -/
def radialSonicDefect (x y H b w : ℝ → ℝ) (r : ℝ) : ℝ :=
  sonicDefect x y H b w (Real.log r)

/-- The physical version of Theorem 1.5. The nullcline has a unique transverse
intersection at the maximum of r²ρ, strictly before the maximum of m/r. -/
def PhysicalSonicConclusion (R : ℝ) (x y H b w m ρ : ℝ → ℝ) : Prop :=
  ∃ rs rm : ℝ, 0 < rs ∧ rs < rm ∧ rm < R ∧
    (∀ r ∈ Ioo 0 R, radialSonicDefect x y H b w r = 0 ↔ r = rs) ∧
    0 < deriv (radialSonicDefect x y H b w) rs ∧
    PhysicalPeak (fun r => r^2 * ρ r) R rs ∧
    PhysicalPeak (fun r => m r / r) R rm

/-- Convert an already established logarithmic result. The branch is used
only for the differentiability of the phase components at the two maxima. -/
theorem SonicConclusion.toPhysical {R Hc Xv G c : ℝ} {x y H b w m ρ : ℝ → ℝ}
    (result : SonicConclusion (Real.log R) x y H b w)
    (hR : 0 < R) (hG : 0 < G) (hc : 0 < c)
    (p : SonicBranch (Real.log R) Hc Xv x y H b w)
    (hx : ∀ s < Real.log R, x s = 2*G*m (Real.exp s)/(Real.exp s*c^2))
    (hy : ∀ s < Real.log R, y s = 8*Real.pi*G*(Real.exp s)^2*ρ (Real.exp s)/c^2) :
    PhysicalSonicConclusion R x y H b w m ρ := by
  obtain ⟨s,u,hs,hu,hz,hd,hpy,hpx⟩ := result
  have hsR := hs.trans hu
  refine ⟨Real.exp s, Real.exp u, Real.exp_pos _, Real.exp_lt_exp.mpr hs,
    (Real.lt_log_iff_exp_lt hR).mp hu, ?_, ?_, ?_, ?_⟩
  · intro r hr
    unfold radialSonicDefect
    rw [hz _ (Real.log_lt_log hr.1 hr.2)]
    exact ⟨fun h => (Real.exp_log hr.1).symm.trans (congrArg Real.exp h),
      fun h => h.symm ▸ Real.log_exp s⟩
  · have hd' := (differentiableAt_of_deriv_ne_zero hd.ne').hasDerivAt
    have d := Real.hasDerivAt_log (Real.exp_pos s).ne'
    have h₁ : HasDerivAt (sonicDefect x y H b w)
        (deriv (sonicDefect x y H b w) s) (Real.log (Real.exp s)) := by
      rw [Real.log_exp]
      exact hd'
    have h₂ : HasDerivAt (radialSonicDefect x y H b w)
        (deriv (sonicDefect x y H b w) s * (Real.exp s)⁻¹) (Real.exp s) :=
      h₁.comp _ d
    rw [h₂.deriv]
    exact mul_pos hd (inv_pos.mpr (Real.exp_pos s))
  · apply physical_peak hR hsR (show 0 < 8 * Real.pi * G / c^2 by positivity)
      _ (fun t ht => (p.dy t ht).differentiableAt) hpy
    intro t ht
    rw [hy t ht]
    ring
  · apply physical_peak hR hu (show 0 < 2 * G / c^2 by positivity)
      _ (fun t ht => (p.dx t ht).differentiableAt) hpx
    intro t ht
    rw [hx t ht]
    ring

/-- The dilute threshold is chosen from the EOS alone. Logarithmic phase
variables are normalized by the physical mass and density at r = exp s. -/
theorem physical_sonic {b w B W : ℝ → ℝ} (law : SonicLaw b w B W) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {R Hc Xv G c : ℝ} {x y H m ρ : ℝ → ℝ},
      0 < R → 0 < G → 0 < c → Hc < ε →
      SonicBranch (Real.log R) Hc Xv x y H b w →
      (∀ s < Real.log R, x s = 2*G*m (Real.exp s)/(Real.exp s*c^2)) →
      (∀ s < Real.log R, y s = 8*Real.pi*G*(Real.exp s)^2*ρ (Real.exp s)/c^2) →
      PhysicalSonicConclusion R x y H b w m ρ := by
  obtain ⟨ε,hε,ht⟩ := sonic_crossing law
  refine ⟨ε,hε,?_⟩
  intro R Hc Xv G c x y H m ρ hR hG hc hh p hx hy
  exact (ht hh p).toPhysical hR hG hc p hx hy

end KineticCMP
