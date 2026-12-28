import KineticCMP.Compactness
import KineticCMP.Optics
import RARTOVBase

/-!
Theorem 1.2 and Corollary 1.4 in the x,y variables of the original project.
The proof of the strict wedge is independent of the graph proof.
-/
open Set Filter RARTOV
open scoped Topology
noncomputable section
namespace KineticCMP
set_option maxHeartbeats 1000000

/-- Smooth positive portion of (4.3) under the local slope restriction (1.5). -/
structure XYAt (x y w a : ℝ → ℝ) (s : ℝ) : Prop where
  hx : 0 < x s
  hx1 : x s < 1
  hy : 0 < y s
  hw : 0 < w s
  hw3 : w s ≤ 1/3
  ha : 0 < a s
  hs : a s ≤ 3*w s*(1+w s)/(1+9*w s)
  dx : HasDerivAt x (y s - x s) s
  dy : HasDerivAt y (nonlinearField (w s) (a s) (x s) (y s)) s

def lam (x : ℝ → ℝ) (s : ℝ) := x s / (1-x s)
def ray (x y : ℝ → ℝ) (s : ℝ) := y s / x s

/-- The statewise conclusion includes both estimates on 3x+wy. -/
structure Bounds (x y w : ℝ) : Prop where
  wedge : y < 3*x
  graph : x/(1-x) < Z (max 1 (y/x))
  half : x < 1/2
  refined : 3*x+w*y < 1671/1000
  gap : 3*x+w*y < 41/24
  growth : 7/24 < (2-3*x-w*y)/(2*(1-x))

variable {x y w a : ℝ → ℝ} {s b : ℝ}

theorem XYAt.lam_deriv (p : XYAt x y w a s) :
    HasDerivAt (lam x) (lam x s*(1+lam x s)*(ray x y s-1)) s := by
  have hn := (sub_pos.mpr p.hx1).ne'
  have hx := p.hx.ne'
  have hd := p.dx.div (p.dx.const_sub 1) hn
  convert hd using 1
  · rfl
  · unfold lam ray
    field_simp
    ring

theorem XYAt.ray_deriv (p : XYAt x y w a s) :
    HasDerivAt (ray x y)
      (ray x y s*(3-ray x y s-lam x s*B (w s) (a s) (ray x y s))) s := by
  have hn := (sub_pos.mpr p.hx1).ne'
  have hx := p.hx.ne'
  have ha := p.ha.ne'
  convert p.dy.div p.dx hx using 1
  · rfl
  · unfold ray lam nonlinearField B
    field_simp
    ring

/-- The density wedge is a consequence of the centre tangent and the equations. -/
theorem ray_lt_three (p : ∀ s ≤ b, XYAt x y w a s)
    (ht : Tendsto (ray x y) atBot (𝓝 3)) : ray x y b < 3 := by
  let f := fun u => ray x y u - 3
  have hc : ContinuousOn f (Iic b) :=
    fun u hu => ((p u hu).ray_deriv.sub_const 3).continuousAt.continuousWithinAt
  have he : ∀ u ≤ b, 0 ≤ f u → ∀ᶠ v in 𝓝[<] u, f u < f v := by
    intro u hu h
    have q := p u hu
    have hh : 3 ≤ ray x y u := sub_nonneg.mp h
    have ht0 : 0 < ray x y u := div_pos q.hy q.hx
    have hl : 0 < lam x u := div_pos q.hx (sub_pos.mpr q.hx1)
    have hB : 0 < B (w u) (a u) (ray x y u) := by
      have := q.hw
      have := q.ha
      unfold B
      positivity
    apply higher_left (q.ray_deriv.sub_const 3)
    exact mul_neg_of_pos_of_neg ht0 (by linarith only [hh, mul_pos hl hB])
  have hlim : Tendsto f atBot (𝓝 0) := by
    have h := ht.sub_const 3
    rw [sub_self] at h
    exact h
  apply sub_neg.mp
  exact below_from_limit (F := f) (b := b) hc hlim ((eventually_le_atBot b).mono he)
    (fun u hu hz => he u hu hz.ge)

theorem XYAt.toPhase (p : XYAt x y w a s) (ht : ray x y s < 3) :
    PhaseAt (lam x) (ray x y) w a s :=
  ⟨div_pos p.hx (sub_pos.mpr p.hx1), div_pos p.hy p.hx, ht, p.hw, p.hw3,
    p.ha, p.hs, p.lam_deriv, p.ray_deriv⟩

theorem bounds_of_graph {X Y W : ℝ} (hx : 0 < X) (hx1 : X < 1) (hy : 0 < Y)
    (hw : W ≤ 1/3) (ht : Y/X < 3) (hz : X/(1-X) < Z (max 1 (Y/X))) :
    Bounds X Y W := by
  have o := optical_bounds hx hx1 (div_pos hy hx) ht hw hz
  rw [div_mul_cancel₀ _ hx.ne'] at o
  exact ⟨(div_lt_iff₀ hx).mp ht, hz, half_of_graph hx1 hz, o.1, o.2.1, o.2.2⟩

/-- Continuous solutions, at any chosen interior point. No starting barrier
or wedge estimate is assumed, only the usual two limits at the centre. -/
theorem regular_bounds (p : ∀ s ≤ b, XYAt x y w a s)
    (hx : Tendsto x atBot (𝓝 0)) (ht : Tendsto (ray x y) atBot (𝓝 3)) :
    Bounds (x b) (y b) (w b) := by
  have f : ∀ u ≤ b, PhaseAt (lam x) (ray x y) w a u := by
    intro u hu
    exact (p u hu).toPhase (ray_lt_three (fun s hs => p s (hs.trans hu)) ht)
  have hl : Tendsto (lam x) atBot (𝓝 0) := by
    have h := hx.div (hx.const_sub 1) (by norm_num)
    rw [zero_div] at h
    exact h
  have q := p b le_rfl
  exact bounds_of_graph q.hx q.hx1 q.hy q.hw3 (f b le_rfl).upper (center_graph f hl ht)

/-- Both one-sided traces at a phase boundary satisfy the optical estimates. -/
theorem reachable_bounds {X Y W : ℝ} (hx : 0 < X) (hx1 : X < 1) (hy : 0 < Y)
    (hw : W ≤ 1/3) (h : Reachable (X/(1-X)) (Y/X)) : Bounds X Y W := by
  have ht : ∀ {L T : ℝ}, Reachable L T → T < 3 := by
    intro L T H
    induction H with
    | center f _ _ => exact (f _ le_rfl).upper
    | jump _ _ ht ih => exact ht.trans_lt ih
    | extend _ hbc f _ => exact (f _ ⟨hbc, le_rfl⟩).upper
  exact bounds_of_graph hx hx1 hy hw (ht h) h.graph

theorem Bounds.no_circle {X Y W r c v d : ℝ} (h : Bounds X Y W) (hc : 0 < c)
    (hE : r*d = (X+W*Y)/(2*(1-X))) : ¬ NullCircleAt r c v d :=
  no_circle_of_gap hc (h.half.trans (by norm_num)) hE (h.gap.trans (by norm_num))

/-- The bound remains strict at a vacuum limit because x is strictly decreasing
on a final interval. This also applies if there were earlier phase changes. -/
theorem vacuum_half {R V : ℝ} (hv : 0 < V)
    (hx : Tendsto x (𝓝[<] R) (𝓝 V)) (hy : Tendsto y (𝓝[<] R) (𝓝 0))
    (hhalf : ∀ s < R, x s < 1/2)
    (dx : ∀ s < R, HasDerivAt x (y s - x s) s) : V < 1/2 := by
  have hlt : ∀ᶠ s in 𝓝[<] R, y s < x s := hy.eventually_lt hx hv
  obtain ⟨u, hu, h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hlt
  have ha : StrictAntiOn x (Ioo u R) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    · exact fun s hs => (dx s hs.2).continuousAt.continuousWithinAt
    · intro s hs
      have h' : s ∈ Ioo u R := interior_subset hs
      rw [(dx s h'.2).deriv]
      exact sub_neg.mpr (h h')
  obtain ⟨v,huv,hvR⟩ := exists_between (show u < R from hu)
  apply lt_of_le_of_lt _ (hhalf v hvR)
  apply le_of_tendsto hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hvR), self_mem_nhdsWithin]
    with s hvs hs
  exact (ha ⟨huv,hvR⟩ ⟨huv.trans hvs,hs⟩ hvs).le

theorem surface_radius {G M R c : ℝ} (hc : 0 < c) (hR : 0 < R)
    (h : 2*G*M/(R*c^2) < 1/2) : 4*G*M/c^2 < R := by
  have H := (div_lt_iff₀ (by positivity : 0 < R*c^2)).mp h
  rw [div_lt_iff₀ (by positivity : 0 < c^2)]
  nlinarith only [H]

end KineticCMP
