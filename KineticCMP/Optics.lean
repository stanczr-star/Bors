import KineticCMP.Graph
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Optical bounds and the null circular orbit test

For the matter region we use the rational barrier with t = y/x.
The pressure variable q = w y = 8πG r² P / c⁴ has a continuous value at
a phase transition and vanishes in the exterior.  The metric equation is
assumed where it is used.  Circular null orbits are tested by their null
condition and radial equation, both expressed using angular velocity.
-/

noncomputable section
namespace KineticCMP
set_option maxHeartbeats 1500000

/-- The newer rational barrier lies strictly inside the older quadratic one. -/
theorem graph_nested {u : ℝ} (hu : 1 ≤ u) (hu3 : u < 3) :
    Z u < 4*(3-u)/7 := by
  have hp : 0 < u := by linarith
  have he : 4*(3-u)/7 - Z u =
      (3-u)*(24*u^2-64*u+49)/(42*u*(u+2)) := by
    unfold Z
    field_simp
    ring
  have hq : 0 < 24*u^2-64*u+49 := by
    nlinarith only [sq_nonneg (3*u-4)]
  apply sub_pos.mp
  rw [he]
  exact div_pos (mul_pos (sub_pos.mpr hu3) hq) (by positivity)

/-- The polynomial certificate in Remark 8.1. -/
theorem optical_polynomial {h : ℝ} (hh : 0 ≤ h) :
    0 < 468 - 12389*h + 86870*h^2 + 16000*h^3 := by
  rw [show 468 - 12389*h + 86870*h^2 + 16000*h^3 =
      ((173740*h-12389)^2 + 9133319)/347480 + 16000*h^3 by ring]
  positivity

/-- Retain the full dependence on the ray in estimating 3x + w y. -/
theorem optical_graph {u : ℝ} (hu : 1 ≤ u) :
    1000*(9+u)*Z u < 5013*(1+Z u) := by
  have hp : 0 < u := by linarith
  have he : 6*u*(u+2)*(5013*(1+Z u) - 1000*(9+u)*Z u) =
      468 - 12389*(u-1) + 86870*(u-1)^2 + 16000*(u-1)^3 := by
    unfold Z
    field_simp
    ring
  have h := optical_polynomial (sub_nonneg.mpr hu)
  rw [← he] at h
  exact sub_pos.mp (pos_of_mul_pos_right h (by positivity))

theorem optical_refined_bound {x t w : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (ht : 0 < t) (ht3 : t < 3) (hw : w ≤ 1/3)
    (hz : x/(1-x) < Z (max 1 t)) :
    3*x+w*(t*x) < 1671/1000 := by
  let u := max 1 t
  have hu : 1 ≤ u := le_max_left _ _
  have htu : t ≤ u := le_max_right _ _
  have hu3 : u < 3 := max_lt (by norm_num) ht3
  have hzp := Z_pos hu hu3
  have hxx : x*(1+Z u) < Z u := by
    have hm : x < Z u*(1-x) := (div_lt_iff₀ (sub_pos.mpr hx1)).mp hz
    nlinarith only [hm]
  have hzx : x*(9+u) < 5013/1000 := by
    have hm := mul_lt_mul_of_pos_right hxx (show 0 < 9+u by linarith)
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 1+Z u by positivity)
    nlinarith only [hm, optical_graph hu]
  have h1 := mul_le_mul_of_nonneg_right hw (mul_pos ht hx).le
  have h2 := mul_le_mul_of_nonneg_right htu hx.le
  nlinarith only [hzx, h1, h2]

/-- Logarithmic growth of the optical radius, using the nested barrier. -/
theorem optical_rate {x t w : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (ht : 0 < t) (ht3 : t < 3) (hw : w ≤ 1/3)
    (hz : x/(1-x) < Z (max 1 t)) :
    7/24 < (2-3*x-w*(t*x))/(2*(1-x)) := by
  have hu : (1:ℝ) ≤ max 1 t := le_max_left _ _
  have htau : t ≤ max 1 t := le_max_right _ _
  have hu3 : max 1 t < 3 := max_lt (by norm_num) ht3
  have hd : 0 < 1-x := sub_pos.mpr hx1
  let l := x/(1-x)
  have hl : 0 < l := div_pos hx hd
  have hl1 : l < 1 := hz.trans_le (Z_le_one hu)
  have hquad : l < 4*(3-max 1 t)/7 := hz.trans (graph_nested hu hu3)
  have hline : t < 3-7*l/4 := by linarith only [hquad, htau]
  have hgap : l*(3+t) < 17/4 := by
    have hprod := mul_pos (sub_pos.mpr hl1) (show 0 < 17-7*l by linarith)
    nlinarith only [hprod, mul_lt_mul_of_pos_left hline hl]
  change x/(1-x)*(3+t) < 17/4 at hgap
  rw [div_mul_eq_mul_div, div_lt_iff₀ hd] at hgap
  rw [lt_div_iff₀ (by positivity : 0 < 2*(1-x))]
  nlinarith only [hgap, mul_le_mul_of_nonneg_right hw (mul_pos ht hx).le]

/-- Corollary 1.4 together with (8.2) and the stronger constant of Remark 8.1. -/
theorem optical_bounds {x t w : ℝ} (hx : 0 < x) (hx1 : x < 1) (ht : 0 < t)
    (ht3 : t < 3) (hw : w ≤ 1/3) (hz : x/(1-x) < Z (max 1 t)) :
    3*x+w*(t*x) < 1671/1000 ∧ 3*x+w*(t*x) < 41/24 ∧
    7/24 < (2-3*x-w*(t*x))/(2*(1-x)) := by
  have he := optical_refined_bound hx hx1 ht ht3 hw hz
  exact ⟨he, he.trans (by norm_num), optical_rate hx hx1 ht ht3 hw hz⟩

theorem optical_constants :
    (1671:ℝ)/1000 < 41/24 ∧ (41:ℝ)/24 < 16/9 ∧ (16:ℝ)/9 < 2 := by norm_num

/-- The two necessary equations of an equatorial null circle at radius r,
where v is the value of the lapse potential Φ and d is its radial derivative. -/
def NullCircleAt (r c v d : ℝ) : Prop :=
  ∃ ω : ℝ, r^2*ω^2 = Real.exp (2*v)*c^2 ∧
    r*ω^2 = Real.exp (2*v)*c^2*d

theorem null_circle_necessary {r c v d : ℝ} (hc : 0 < c)
    (h : NullCircleAt r c v d) : r*d = 1 := by
  obtain ⟨ω, hnull, hrad⟩ := h
  have he : r*d*(Real.exp (2*v)*c^2) = 1*(Real.exp (2*v)*c^2) := by
    calc
      _ = r*(Real.exp (2*v)*c^2*d) := by ring
      _ = r^2 * ω^2 := by rw [← hrad]; ring
      _ = _ := by rw [hnull, one_mul]
  exact mul_right_cancel₀ (by positivity : Real.exp (2*v)*c^2 ≠ 0) he

/-- The equation r Φ' = (x+q)/(2(1-x)) makes the null-circle condition
equivalent to 3x + q = 2.  Only the necessary direction is used. -/
theorem no_circle_of_gap {r c v d x q : ℝ} (hc : 0 < c) (hx1 : x < 1)
    (hE : r*d = (x+q)/(2*(1-x))) (hgap : 3*x+q < 2) :
    ¬ NullCircleAt r c v d := by
  have hden : 0 < 2*(1-x) := by linarith
  have hr : r*d < 1 := by
    rw [hE, div_lt_iff₀ hden]
    linarith only [hgap]
  exact fun h => hr.ne (null_circle_necessary hc h)

/-- Interior exclusion. The metric equation only uses q = w y and x,
so this statement also applies to either one-sided state of an interface. -/
theorem no_interior_light_ring {r c v d x t w : ℝ} (hc : 0 < c)
    (hx : 0 < x) (hx1 : x < 1) (ht : 0 < t) (ht3 : t < 3)
    (hw : w ≤ 1/3) (hz : x/(1-x) < Z (max 1 t))
    (hE : r*d = (x+w*(t*x))/(2*(1-x))) : ¬ NullCircleAt r c v d := by
  apply no_circle_of_gap hc hx1 hE
  exact (optical_refined_bound hx hx1 ht ht3 hw hz).trans (by norm_num)

/-- A finite star with R > 4GM/c² has 3x < 3/2 at and beyond its surface. -/
theorem exterior_gap {G M R r c : ℝ} (hc : 0 < c) (hR : 0 < R)
    (hMR : 4*G*M/c^2 < R) (hr : R ≤ r) :
    3*(2*G*M/(r*c^2)) < 3/2 := by
  have hrp := hR.trans_le hr
  have hq := (div_lt_iff₀ (by positivity : 0 < c^2)).mp (hMR.trans_le hr)
  have hx : 2*G*M/(r*c^2) < 1/2 := by
    rw [div_lt_iff₀ (by positivity : 0 < r*c^2)]
    nlinarith only [hq]
  linarith only [hx]

/-- Exterior and matching-surface exclusion under the vacuum metric equation. -/
theorem no_exterior_light_ring {G M R r c v d : ℝ} (hc : 0 < c) (hR : 0 < R)
    (hMR : 4*G*M/c^2 < R) (hr : R ≤ r)
    (hE : r*d = (2*G*M/(r*c^2))/(2*(1-2*G*M/(r*c^2)))) :
    ¬ NullCircleAt r c v d := by
  have hgap := exterior_gap hc hR hMR hr
  apply no_circle_of_gap (q := 0) (x := 2*G*M/(r*c^2)) hc
  · linarith only [hgap]
  · simpa only [add_zero] using hE
  · linarith only [hgap]

/-- Optical impact parameter in areal coordinates. -/
def opticalRadius (Φ : ℝ → ℝ) (r : ℝ) : ℝ := r*Real.exp (-Φ r)

theorem opticalRadius_deriv {Φ : ℝ → ℝ} {r d x q : ℝ}
    (hd : HasDerivAt Φ d r) (hx : x < 1)
    (hE : r*d = (x+q)/(2*(1-x))) :
    HasDerivAt (opticalRadius Φ)
      (Real.exp (-Φ r)*((2-3*x-q)/(2*(1-x)))) r := by
  have hrate : (2-3*x-q)/(2*(1-x)) = 1-r*d := by
    have hp : 0 < 1-x := sub_pos.mpr hx
    rw [hE]
    field_simp
    ring
  rw [hrate]
  convert (hasDerivAt_id r).mul hd.neg.exp using 1 <;> try rfl
  simp only [Pi.neg_apply, id_eq]
  ring

/-- Strict monotonicity on a radial interval with the pointwise optical gap.
The hypotheses allow separate interior and exterior checks, including the
common first derivative at a junction. -/
theorem opticalRadius_strictMono {I : Set ℝ} (hI : Convex ℝ I)
    {Φ : ℝ → ℝ} (h : ∀ r ∈ I, ∃ d x q : ℝ,
      HasDerivAt Φ d r ∧ x < 1 ∧ r*d = (x+q)/(2*(1-x)) ∧ 3*x+q < 2) :
    StrictMonoOn (opticalRadius Φ) I := by
  apply strictMonoOn_of_deriv_pos hI
  · intro r hr
    obtain ⟨d,x,q,hd,hx,hE,_⟩ := h r hr
    exact (opticalRadius_deriv hd hx hE).continuousAt.continuousWithinAt
  · intro r hr
    obtain ⟨d,x,q,hd,hx,hE,hgap⟩ := h r (interior_subset hr)
    rw [(opticalRadius_deriv hd hx hE).deriv]
    exact mul_pos (Real.exp_pos _) (div_pos (by linarith only [hgap]) (by linarith only [hx]))

/-- Logarithm of the Schwarzschild lapse outside a star of mass M. -/
def exteriorPhi (G M c r : ℝ) : ℝ := Real.log (1-2*G*M/(r*c^2))/2

/-- Differentiate the exterior lapse, including its value at the matching
radius when the vacuum formula is continued from the right. -/
theorem exteriorPhi_deriv {G M r c : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hx : 2*G*M/(r*c^2) < 1) :
    HasDerivAt (exteriorPhi G M c)
      ((2*G*M/(r*c^2))/(2*(1-2*G*M/(r*c^2)))/r) r := by
  let x := fun s : ℝ => 2*G*M/(s*c^2)
  have he : HasDerivAt x (-(x r/r)) r := by
    have hu := (hasDerivAt_const r (2*G*M)).div ((hasDerivAt_id r).mul_const (c^2))
      (by change r*c^2 ≠ 0; positivity)
    convert hu using 1 <;> try rfl
    simp only [x,id_eq]
    field_simp
    ring
  have hn : 1 - x r ≠ 0 := (sub_pos.mpr hx).ne'
  have hv := (((hasDerivAt_const r (1:ℝ)).sub he).log hn).div_const 2
  change HasDerivAt _ (x r / (2*(1-x r))/r) _
  convert hv using 1 <;> try rfl
  simp only [Pi.sub_apply]
  rw [div_mul_eq_div_div]
  ring

/-- For the explicit Schwarzschild exterior, the radius estimate alone
excludes a null circle. No derivative hypothesis on the metric is needed. -/
theorem no_schwarzschild_light_ring {G M R r c : ℝ} (hc : 0 < c) (hR : 0 < R)
    (hMR : 4*G*M/c^2 < R) (hr : R ≤ r) :
    ¬ NullCircleAt r c (exteriorPhi G M c r) (deriv (exteriorPhi G M c) r) := by
  have hx : 2*G*M/(r*c^2) < 1 := by linarith only [exterior_gap hc hR hMR hr]
  have hrp := hR.trans_le hr
  apply no_exterior_light_ring hc hR hMR hr
  rw [(exteriorPhi_deriv hc hrp hx).deriv, mul_div_cancel₀ _ hrp.ne']

end KineticCMP
