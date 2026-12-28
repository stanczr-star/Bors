import KineticCMP.SonicBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The sonic crossing and the ordering of the two maxima

The independent variable s is logarithmic radius. The right end R is the
logarithm of the first vacuum radius and the centre corresponds to s → -∞.
The EOS hypotheses are the differentiable dilute limits from Section 2.
The phase equation for y is written with b = 4a/(1+w).

The proof first derives the invariant sector (9.4). The sign test at
a moving nullcline uses both derivatives db/dH and dw/dH. Its application
on arbitrary compact intervals proves uniqueness. Finally the derivative
of exp(s) (y-x) has the sign of the derivative of y.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace KineticCMP
set_option maxHeartbeats 1500000

/-- The equilibrium EOS and its four dilute limits, at fixed parameters. -/
structure SonicLaw (b w B W : ℝ → ℝ) : Prop where
  db : ∀ h : ℝ, 0 < h → HasDerivAt b (B h) h
  dw : ∀ h : ℝ, 0 < h → HasDerivAt w (W h) h
  b0 : Tendsto (fun h => b h / h) (𝓝[>] (0:ℝ)) (𝓝 (8/5))
  w0 : Tendsto (fun h => w h / h) (𝓝[>] (0:ℝ)) (𝓝 (2/7))
  db0 : Tendsto B (𝓝[>] (0:ℝ)) (𝓝 (8/5))
  dw0 : Tendsto W (𝓝[>] (0:ℝ)) (𝓝 (2/7))

/-- A smooth branch with a regular centre and a finite vacuum endpoint.
No information on the number, locations or directions of crossings is assumed. -/
structure SonicBranch (R Hc Xv : ℝ) (x y H b w : ℝ → ℝ) : Prop where
  hc : 0 < Hc
  hv : 0 < Xv
  x0 : Tendsto x atBot (𝓝 0)
  t0 : Tendsto (fun s => y s / x s) atBot (𝓝 3)
  H0 : Tendsto H atBot (𝓝 Hc)
  xr : Tendsto x (𝓝[<] R) (𝓝 Xv)
  yr : Tendsto y (𝓝[<] R) (𝓝 0)
  Hr : Tendsto H (𝓝[<] R) (𝓝 0)
  hx : ∀ s < R, 0 < x s
  hx1 : ∀ s < R, x s < 1
  hy : ∀ s < R, 0 < y s
  wedge : ∀ s < R, y s < 3 * x s
  hh : ∀ s < R, 0 < H s
  hhc : ∀ s < R, H s ≤ Hc
  dx : ∀ s < R, HasDerivAt x (y s - x s) s
  dy : ∀ s < R, HasDerivAt y
    (y s * (2 - (2 / b (H s)) * ((x s + w (H s) * y s) / (1 - x s)))) s
  dH : ∀ s < R, HasDerivAt H (-(x s + w (H s) * y s) / (2 * (1 - x s))) s

/-- Moving defect S from equation (9.1). -/
def sonicDefect (x y H b w : ℝ → ℝ) (s : ℝ) : ℝ :=
  (1 + b (H s)) * x s + w (H s) * y s - b (H s)

/-- Exactly one stationary point and a strict global maximum on the open branch. -/
structure SinglePeak (f : ℝ → ℝ) (R peak : ℝ) : Prop where
  stationary : ∀ s < R, deriv f s = 0 ↔ s = peak
  rising : ∀ s < peak, 0 < deriv f s
  falling : ∀ s, peak < s → s < R → deriv f s < 0
  maximum : ∀ s < R, s ≠ peak → f s < f peak

/-- Full conclusion of Theorem 1.5, in the increasing coordinate s = log(r/r₀). -/
def SonicConclusion (R : ℝ) (x y H b w : ℝ → ℝ) : Prop :=
  ∃ rs rm : ℝ, rs < rm ∧ rm < R ∧
    (∀ s < R, sonicDefect x y H b w s = 0 ↔ s = rs) ∧
    0 < deriv (sonicDefect x y H b w) rs ∧
    SinglePeak y R rs ∧ SinglePeak x R rm

namespace Sonic

/-- A one-sided crossing lemma. The derivative sign is required at zeros only.
The slope on the left excludes equality at the right endpoint. -/
private theorem fence {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ s ∈ Icc a b, DifferentiableAt ℝ f s)
    (hz : ∀ s ∈ Icc a b, f s = 0 → 0 < deriv f s)
    (ha : 0 ≤ f a) : 0 < f b := by
  have hn : ∀ ⦃s⦄, s ∈ Icc a b → -f s ≤ 0 := by
    apply image_le_of_deriv_right_lt_deriv_boundary
      (f := fun s => -f s) (f' := fun s => -deriv f s)
      (B := fun _ => 0) (B' := fun _ => 0)
    · intro s hs
      exact (hd s hs).continuousAt.neg.continuousWithinAt
    · intro s hs
      exact (hd s (Ico_subset_Icc_self hs)).hasDerivAt.neg.hasDerivWithinAt
    · exact neg_nonpos.mpr ha
    · intro s
      exact hasDerivAt_const s (0 : ℝ)
    · intro s hs he
      exact neg_neg_of_pos (hz s (Ico_subset_Icc_self hs) (neg_eq_zero.mp he))
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  refine lt_of_le_of_ne (neg_nonpos.mp (hn hb)) ?_
  intro he
  have hl := (hasDerivAt_iff_tendsto_slope_left_right.mp (hd b hb).hasDerivAt).1
  have hp := hl.eventually (eventually_gt_nhds (hz b hb he.symm))
  obtain ⟨u, hu, hmem⟩ := (hp.and (Ioo_mem_nhdsLT hab)).exists
  rw [slope_def_field, ← he, sub_zero] at hu
  exact hu.not_ge (div_nonpos_of_nonneg_of_nonpos
    (neg_nonpos.mp (hn (Ioo_subset_Icc_self hmem))) (sub_nonpos.mpr hmem.2.le))

/-- Strict monotonicity on either side, including the endpoint where f' may vanish. -/
private theorem sides {R p : ℝ} {f : ℝ → ℝ} (hp : p < R)
    (hd : ∀ s < R, DifferentiableAt ℝ f s)
    (hl : ∀ s < p, 0 < deriv f s)
    (hr : ∀ s, p < s → s < R → deriv f s < 0) :
    StrictMonoOn f (Iic p) ∧ StrictAntiOn f (Ico p R) := by
  constructor
  · apply strictMonoOn_of_deriv_pos (convex_Iic p)
    · intro s hs
      exact (hd s (lt_of_le_of_lt hs hp)).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Iic] at hs
      exact hl s hs
  · apply strictAntiOn_of_deriv_neg (convex_Ico p R)
    · intro s hs
      exact (hd s hs.2).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ico] at hs
      exact hr s hs.1 hs.2

private theorem peak {R p : ℝ} {f : ℝ → ℝ} (hp : p < R)
    (hd : ∀ s < R, DifferentiableAt ℝ f s)
    (hl : ∀ s < p, 0 < deriv f s) (hz : deriv f p = 0)
    (hr : ∀ s, p < s → s < R → deriv f s < 0) :
    SinglePeak f R p := by
  refine ⟨?_, hl, hr, ?_⟩
  · intro s hs
    constructor
    · intro he
      rcases lt_trichotomy s p with h | h | h
      · exact ((hl s h).ne' he).elim
      · exact h
      · exact ((hr s h hs).ne he).elim
    · rintro rfl
      exact hz
  · intro s hs hne
    obtain ⟨hu, hv⟩ := sides hp hd hl hr
    rcases lt_or_gt_of_ne hne with h | h
    · exact hu h.le self_mem_Iic h
    · exact hv ⟨le_rfl, hp⟩ ⟨h.le, hs⟩ h

/-- A positive derivative at each zero together with opposite signs at the two
ends of the open interval yields one transverse zero and a definite sign on each side. -/
private theorem unique_cross {R : ℝ} {f : ℝ → ℝ}
    (hd : ∀ s < R, DifferentiableAt ℝ f s)
    (hz : ∀ s < R, f s = 0 → 0 < deriv f s)
    (hl : ∀ᶠ s in atBot, f s < 0)
    (hr : ∀ᶠ s in 𝓝[<] R, 0 < f s) :
    ∃ r : ℝ, r < R ∧ f r = 0 ∧
      (∀ s < r, f s < 0) ∧ (∀ s, r < s → s < R → 0 < f s) := by
  obtain ⟨b, hb, hbR⟩ := (hr.and self_mem_nhdsWithin).exists
  change b < R at hbR
  obtain ⟨a, ha, hab⟩ := (hl.and (eventually_lt_atBot b)).exists
  have hc : ContinuousOn f (Icc a b) := fun s hs =>
    (hd s (hs.2.trans_lt hbR)).continuousAt.continuousWithinAt
  obtain ⟨r, hr', he⟩ := intermediate_value_Ioo hab.le hc
    (show (0 : ℝ) ∈ Ioo (f a) (f b) from ⟨ha,hb⟩)
  have hrR := hr'.2.trans hbR
  refine ⟨r, hrR, he, ?_, ?_⟩
  · intro s hs
    by_contra! h
    have := fence hs (fun u hu => hd u (hu.2.trans_lt hrR))
      (fun u hu => hz u (hu.2.trans_lt hrR)) h
    exact this.ne' he
  · intro s hs hsR
    exact fence hs (fun u hu => hd u (hu.2.trans_lt hsR))
      (fun u hu => hz u (hu.2.trans_lt hsR)) he.ge

variable {R Hc Xv : ℝ} {x y H b w B W : ℝ → ℝ}

/-- The two logarithmic derivatives in (9.2) and (9.3), by the quotient rule. -/
private theorem rates (p : SonicBranch R Hc Xv x y H b w) {s : ℝ} (hs : s < R)
    (hb : 0 < b (H s)) :
    let t := y s / x s
    let η := x s / (2 * H s)
    HasDerivAt (fun u => y u / x u)
        (t * (3 - t - 4*H s / b (H s) * (η * (1 + w (H s) * t) / (1 - x s)))) s ∧
    HasDerivAt (fun u => x u / (2 * H u))
        (η * (t - 1 + η * (1 + w (H s) * t) / (1 - x s))) s := by
  dsimp only
  have hx := (p.hx s hs).ne'
  have hH := (p.hh s hs).ne'
  have hd := (sub_pos.mpr (p.hx1 s hs)).ne'
  constructor
  · apply ((p.dy s hs).fun_div (p.dx s hs) hx).congr_deriv
    field_simp [hx,hH,hd,hb.ne']
    ring
  · apply ((p.dx s hs).fun_div ((p.dH s hs).const_mul 2)
      (mul_ne_zero (by norm_num) hH)).congr_deriv
    field_simp [hx,hH,hd]
    ring

private theorem eta_ge {η t x w : ℝ} (hη : 0 < η) (ht : 0 < t)
    (hw : 0 ≤ w) (hx : 0 < x) (hx1 : x < 1) :
    η * (t - 1 + η) ≤ η * (t - 1 + η * (1 + w*t) / (1-x)) := by
  apply mul_le_mul_of_nonneg_left _ hη.le
  apply add_le_add_right
  apply (le_div_iff₀ (sub_pos.mpr hx1)).mpr
  apply mul_le_mul_of_nonneg_left _ hη.le
  linarith only [hx, mul_nonneg hw ht.le]

/-- Lemma 9.1. The proof uses smallness only along the proposed boundary. -/
theorem invariant_sector (p : SonicBranch R Hc Xv x y H b w)
    (hd : ∀ s < R, Dilute (H s) (b (H s)) (w (H s)) (B (H s)) (W (H s))) :
    ∀ s < R, 1 < y s / x s + 9/10 * (x s / (2 * H s)) ∧
      (x s / (2 * H s))^2 / 10 < deriv (fun u => x u / (2 * H u)) s := by
  let t (s : ℝ) := y s / x s
  let η (s : ℝ) := x s / (2 * H s)
  let L (s : ℝ) := t s + 9/10 * η s - 1
  have ht (s : ℝ) (hs : s < R) : 0 < t s := div_pos (p.hy s hs) (p.hx s hs)
  have he (s : ℝ) (hs : s < R) : 0 < η s :=
    div_pos (p.hx s hs) (mul_pos (by norm_num) (p.hh s hs))
  have hdL (s : ℝ) (hs : s < R) :
      HasDerivAt L (t s * (3 - t s - 4*H s / b (H s) *
        (η s * (1 + w (H s) * t s) / (1 - x s))) +
        9/10 * (η s * (t s - 1 + η s * (1 + w (H s) * t s) / (1 - x s)))) s := by
    obtain ⟨h₁,h₂⟩ := rates p hs (hd s hs).hb
    exact (h₁.add (h₂.const_mul (9/10))).sub_const 1
  have hz (s : ℝ) (hs : s < R) (hL : L s = 0) : 0 < deriv L s := by
    have hline : t s + 9/10 * η s = 1 := sub_eq_zero.mp hL
    have hxη : x s = 2 * H s * η s :=
      (mul_div_cancel₀ (x s) (mul_ne_zero (by norm_num) (p.hh s hs).ne')).symm
    have ht3 : t s < 3 := (div_lt_iff₀ (p.hx s hs)).mpr (p.wedge s hs)
    rw [(hdL s hs).deriv]
    refine add_pos (sector_pos (hd s hs) (ht s hs) ht3 (he s hs) hxη
      (p.hx1 s hs) hline) (mul_pos (by norm_num) ?_)
    exact lt_of_lt_of_le (mul_pos (he s hs) (by linarith only [hline, he s hs]))
      (eta_ge (he s hs) (ht s hs) (hd s hs).hw (p.hx s hs) (p.hx1 s hs))
  intro s hs
  obtain ⟨a,hat,has⟩ := ((p.t0.eventually (eventually_gt_nhds
    (by norm_num : (1 : ℝ) < 3))).and (eventually_lt_atBot s)).exists
  have haR := has.trans hs
  change 1 < t a at hat
  have ha : 0 ≤ L a := by
    dsimp only [L]
    linarith only [hat, he a haR]
  have hL : 0 < L s := fence has
    (fun u hu => (hdL u (hu.2.trans_lt hs)).differentiableAt)
    (fun u hu => hz u (hu.2.trans_lt hs)) ha
  have hline : 1 < t s + 9/10 * η s := sub_pos.mp hL
  refine ⟨hline, ?_⟩
  rw [(rates p hs (hd s hs).hb).2.deriv]
  apply lt_of_lt_of_le _ (eta_ge (he s hs) (ht s hs) (hd s hs).hw (p.hx s hs) (p.hx1 s hs))
  change (η s)^2 / 10 < η s * (t s - 1 + η s)
  linarith only [mul_lt_mul_of_pos_left hline (he s hs)]

/-- Equation (9.1). -/
private theorem dy_defect (p : SonicBranch R Hc Xv x y H b w)
    {s : ℝ} (hs : s < R) (hb : 0 < b (H s)) :
    deriv y s = -(2 * y s / (b (H s) * (1-x s))) * sonicDefect x y H b w s := by
  rw [(p.dy s hs).deriv]
  unfold sonicDefect
  field_simp [hb.ne',(sub_pos.mpr (p.hx1 s hs)).ne']
  ring

/-- Derivative of the moving sonic defect before restricting to a crossing. -/
private theorem defect_deriv (p : SonicBranch R Hc Xv x y H b w)
    (law : SonicLaw b w B W) {s : ℝ} (hs : s < R) :
    HasDerivAt (sonicDefect x y H b w)
      (B (H s) * deriv H s * x s + (1 + b (H s)) * (y s - x s) +
        (W (H s) * deriv H s * y s + w (H s) * deriv y s) -
        B (H s) * deriv H s) s := by
  have dHs := (p.dH s hs).differentiableAt.hasDerivAt
  have db := (law.db (H s) (p.hh s hs)).comp s dHs
  have dw := (law.dw (H s) (p.hh s hs)).comp s dHs
  exact ((((db.const_add 1).mul (p.dx s hs)).add
    (dw.mul (p.dy s hs).differentiableAt.hasDerivAt)).sub db)

/-- Formula (9.5), retaining both EOS derivative terms. -/
theorem sonic_derivative (p : SonicBranch R Hc Xv x y H b w)
    (law : SonicLaw b w B W) {s : ℝ} (hs : s < R)
    (hb : 0 < b (H s)) (hz : sonicDefect x y H b w s = 0) :
    let t := y s / x s
    deriv (sonicDefect x y H b w) s =
      x s * ((1+b (H s))*(t-1) + B (H s)/2*(1+w (H s)*t) - b (H s)*W (H s)/2*t) := by
  dsimp only
  have hs0 : x s + w (H s) * y s = b (H s) * (1 - x s) := by
    unfold sonicDefect at hz
    linarith only [hz]
  have hH : deriv H s = -b (H s) / 2 := by
    rw [(p.dH s hs).deriv, hs0]
    field_simp [(sub_pos.mpr (p.hx1 s hs)).ne']
  have hy : deriv y s = 0 := by rw [dy_defect p hs hb, hz, mul_zero]
  rw [(defect_deriv p law hs).deriv, hH, hy]
  have hxx : x s * (y s / x s) = y s := mul_div_cancel₀ _ (p.hx s hs).ne'
  have hz' : x s * (1 + w (H s) * (y s / x s)) = b (H s) * (1 - x s) := by
    rw [mul_add, mul_one, mul_left_comm (x s) (w (H s)), hxx]
    exact hs0
  linear_combination -(1+b (H s) - b (H s)*W (H s)/2) * hxx - B (H s)/2 * hz'

/-- A quotient limit at positive enthalpy forces a vanishing dilute limit. -/
private theorem vanish {g : ℝ → ℝ} {a : ℝ}
    (h : Tendsto (fun u => g u / u) (𝓝[>] (0:ℝ)) (𝓝 a)) :
    Tendsto g (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hi : Tendsto (fun u : ℝ => u) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hv := h.mul hi
  rw [mul_zero] at hv
  apply hv.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact div_mul_cancel₀ _ (show 0 < u from hu).ne'

/-- The limiting signs are consequences of the endpoint data. -/
private theorem endpoint_signs (p : SonicBranch R Hc Xv x y H b w)
    (law : SonicLaw b w B W) (hb : 0 < b Hc) :
    (∀ᶠ s in atBot, sonicDefect x y H b w s < 0) ∧
    (∀ᶠ s in 𝓝[<] R, 0 < sonicDefect x y H b w s) := by
  have y0 : Tendsto y atBot (𝓝 0) := by
    have hu := p.t0.mul p.x0
    rw [mul_zero] at hu
    apply hu.congr'
    filter_upwards [eventually_lt_atBot R] with s hs
    exact div_mul_cancel₀ _ (p.hx s hs).ne'
  have bc := (law.db Hc p.hc).continuousAt.tendsto.comp p.H0
  have wc := (law.dw Hc p.hc).continuousAt.tendsto.comp p.H0
  have hleft : Tendsto (sonicDefect x y H b w) atBot (𝓝 (-b Hc)) := by
    have f := (((tendsto_const_nhds (x := (1:ℝ))).add bc).mul p.x0).add (wc.mul y0)
    have h := f.sub bc
    simp only [mul_zero,add_zero,zero_sub] at h
    exact h
  have hr : Tendsto H (𝓝[<] R) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨p.Hr, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact p.hh s hs
  have bv := (vanish law.b0).comp hr
  have wv := (vanish law.w0).comp hr
  have hright : Tendsto (sonicDefect x y H b w) (𝓝[<] R) (𝓝 Xv) := by
    have f := (((tendsto_const_nhds (x := (1:ℝ))).add bv).mul p.xr).add (wv.mul p.yr)
    have h := f.sub bv
    simp only [mul_zero,add_zero,one_mul,sub_zero] at h
    exact h
  exact ⟨hleft.eventually (eventually_lt_nhds (neg_neg_of_pos hb)),
    hright.eventually (eventually_gt_nhds p.hv)⟩

/-- At every intersection the full derivative along the moving line is positive. -/
theorem transverse (p : SonicBranch R Hc Xv x y H b w)
    (law : SonicLaw b w B W)
    (hd : ∀ s < R, Dilute (H s) (b (H s)) (w (H s)) (B (H s)) (W (H s))) :
    ∀ s < R, sonicDefect x y H b w s = 0 →
      0 < deriv (sonicDefect x y H b w) s := by
  intro s hs hz
  have ht := div_pos (p.hy s hs) (p.hx s hs)
  have ht3 := (div_lt_iff₀ (p.hx s hs)).mpr (p.wedge s hs)
  have hH : 0 < 2 * H s := mul_pos (by norm_num) (p.hh s hs)
  have he := div_pos (p.hx s hs) hH
  have hxη := (mul_div_cancel₀ (x s) hH.ne').symm
  have hz' : x s * (1 + w (H s) * (y s / x s)) = b (H s) * (1 - x s) := by
    rw [mul_add, mul_one, mul_left_comm (x s) (w (H s)), mul_div_cancel₀ _ (p.hx s hs).ne']
    unfold sonicDefect at hz
    linarith only [hz]
  rw [sonic_derivative p law hs (hd s hs).hb hz]
  exact mul_pos (p.hx s hs) (cross_pos (hd s hs) ht ht3 he hxη (p.hx1 s hs)
    (invariant_sector p hd s hs).1 hz')

/-- Integration factor argument for the second peak. This part uses no EOS hypothesis. -/
theorem compactness_peak (p : SonicBranch R Hc Xv x y H b w)
    {rs : ℝ} (hrs : rs < R) (hy : SinglePeak y R rs) :
    ∃ rm : ℝ, rs < rm ∧ rm < R ∧ SinglePeak x R rm := by
  let d (s : ℝ) := Real.exp s * (y s - x s)
  have dd (s : ℝ) (hs : s < R) : HasDerivAt d (Real.exp s * deriv y s) s := by
    have f := (Real.hasDerivAt_exp s).mul
      ((p.dy s hs).differentiableAt.hasDerivAt.sub (p.dx s hs))
    apply f.congr_deriv
    simp only [Pi.sub_apply]
    ring
  obtain ⟨inc,dec⟩ := sides hrs (fun s hs => (dd s hs).differentiableAt)
    (fun s hs => by
      rw [(dd s (hs.trans hrs)).deriv]
      exact mul_pos (Real.exp_pos _) (hy.rising s hs))
    (fun s ha hs => by
      rw [(dd s hs).deriv]
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) (hy.falling s ha hs))
  have pos (s : ℝ) (hs : s ≤ rs) : 0 < d s := by
    obtain ⟨a,hta,has⟩ := ((p.t0.eventually (eventually_gt_nhds
      (by norm_num : (1:ℝ) < 3))).and (eventually_lt_atBot s)).exists
    have hxa := p.hx a (has.trans (hs.trans_lt hrs))
    have hya : x a < y a := by
      simpa only [one_mul] using (lt_div_iff₀ hxa).mp hta
    exact (mul_pos (Real.exp_pos a) (sub_pos.mpr hya)).trans
      (inc (has.le.trans hs) hs has)
  have hv := (p.yr.sub p.xr).eventually (eventually_lt_nhds (by
    linarith only [p.hv] : (0:ℝ) - Xv < 0))
  obtain ⟨c,hc,hmem⟩ := (hv.and (Ioo_mem_nhdsLT hrs)).exists
  have hc' : d c < 0 := mul_neg_of_pos_of_neg (Real.exp_pos c) hc
  have hcd : ContinuousOn d (Icc rs c) := fun s hs =>
    (dd s (hs.2.trans_lt hmem.2)).continuousAt.continuousWithinAt
  obtain ⟨m,hm,hm0⟩ := intermediate_value_Ioo' hmem.1.le hcd
    (show (0:ℝ) ∈ Ioo (d c) (d rs) from ⟨hc', pos rs le_rfl⟩)
  have hmR := hm.2.trans hmem.2
  have hmi : m ∈ Ico rs R := ⟨hm.1.le, hmR⟩
  have slope (s : ℝ) (hs : s < R) : d s = Real.exp s * deriv x s := by
    rw [(p.dx s hs).deriv]
  refine ⟨m, hm.1, hmR, peak hmR (fun s hs => (p.dx s hs).differentiableAt) ?_ ?_ ?_⟩
  · intro s hs
    have h : 0 < d s := by
      rcases le_or_gt s rs with hs' | hs'
      · exact pos s hs'
      · exact hm0 ▸ dec ⟨hs'.le,hs.trans hmR⟩ hmi hs
    rw [slope s (hs.trans hmR)] at h
    exact pos_of_mul_pos_right h (Real.exp_pos _).le
  · rw [slope m hmR] at hm0
    exact (mul_eq_zero.mp hm0).resolve_left (Real.exp_pos _).ne'
  · intro s hs hsR
    have h : d s < d m := dec hmi ⟨(hm.1.trans hs).le, hsR⟩ hs
    rw [hm0, slope s hsR] at h
    exact neg_of_mul_neg_right h (Real.exp_pos _).le

/-- Application of the pointwise small-enthalpy bounds to a whole branch. -/
theorem of_dilute (law : SonicLaw b w B W) (p : SonicBranch R Hc Xv x y H b w)
    (hsmall : ∀ h : ℝ, 0 < h → h ≤ Hc → Dilute h (b h) (w h) (B h) (W h)) :
    SonicConclusion R x y H b w := by
  have hd := fun s hs => hsmall (H s) (p.hh s hs) (p.hhc s hs)
  have hz := transverse p law hd
  have hends := endpoint_signs p law (hsmall Hc p.hc le_rfl).hb
  obtain ⟨r, hr, h0, hl, hh⟩ := unique_cross
    (fun _ hs => (defect_deriv p law hs).differentiableAt) hz hends.1 hends.2
  have hcoeff (s : ℝ) (hs : s < R) : 0 < 2 * y s / (b (H s) * (1-x s)) :=
    div_pos (mul_pos (by norm_num) (p.hy s hs))
      (mul_pos (hd s hs).hb (sub_pos.mpr (p.hx1 s hs)))
  have hy : SinglePeak y R r := by
    apply peak hr (fun s hs => (p.dy s hs).differentiableAt)
    · intro s hs
      have hs' := hs.trans hr
      rw [dy_defect p hs' (hd s hs').hb]
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos (hcoeff s hs')) (hl s hs)
    · rw [dy_defect p hr (hd r hr).hb, h0, mul_zero]
    · intro s hs hsR
      rw [dy_defect p hsR (hd s hsR).hb]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (hcoeff s hsR)) (hh s hs hsR)
  obtain ⟨m,hm,hmR,hx⟩ := compactness_peak p hr hy
  refine ⟨r,m,hm,hmR,?_,hz r hr h0,hy,hx⟩
  intro s hs
  constructor
  · intro he
    rcases lt_trichotomy s r with h | h | h
    · exact ((hl s h).ne he).elim
    · exact h
    · exact ((hh s h hs).ne' he).elim
  · rintro rfl
    exact h0

end Sonic

/-- Theorem 1.5 for all regular finite branches of one EOS with the
four differentiated dilute limits. The same threshold works for every
central enthalpy below it. The threshold is chosen before the branch. -/
theorem sonic_crossing {b w B W : ℝ → ℝ} (law : SonicLaw b w B W) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {R Hc Xv : ℝ} {x y H : ℝ → ℝ}, Hc < ε →
      SonicBranch R Hc Xv x y H b w → SonicConclusion R x y H b w := by
  obtain ⟨ε,hε,hsmall⟩ := dilute_threshold law.b0 law.w0 law.db0 law.dw0
  refine ⟨ε,hε,?_⟩
  intro R Hc Xv x y H hlt p
  exact Sonic.of_dilute law p (fun h hh hc => hsmall h hh (hc.trans_lt hlt))

end KineticCMP
