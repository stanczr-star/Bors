import KineticCMP.Fence
import KineticCMP.Graph

/-!
Theorem 1.2 in log radius. We prove strict entry from the limiting
centre (no prescribed starting point), propagate through smooth phases,
and allow any finite number of outward density drops on a compact segment.
-/
open Set Filter
open scoped Topology
noncomputable section
namespace KineticCMP

/-- Smooth local data in equation (6.1). The coefficient functions need
no differentiated bounds. The state variable l stands for x/(1-x). -/
structure PhaseAt (l t w a : ℝ → ℝ) (s : ℝ) : Prop where
  pos : 0 < l s
  lower : 0 < t s
  upper : t s < 3
  wpos : 0 < w s
  wle : w s ≤ 1/3
  apos : 0 < a s
  slope : a s ≤ 3*w s*(1+w s)/(1+9*w s)
  dl : HasDerivAt l (l s*(1+l s)*(t s-1)) s
  dt : HasDerivAt t (t s*(3-t s-l s*B (w s) (a s) (t s))) s

def defect (l t : ℝ → ℝ) (s : ℝ) : ℝ := l s - Z (max 1 (t s))

variable {l t w a : ℝ → ℝ} {s : ℝ}

theorem PhaseAt.cont (p : PhaseAt l t w a s) : ContinuousAt (defect l t) s := by
  have ht : Tendsto (fun u => max 1 (t u)) (𝓝 s) (𝓝 (max 1 (t s))) :=
    tendsto_const_nhds.max p.dt.continuousAt
  exact p.dl.continuousAt.tendsto.sub
    ((Z_deriv (le_max_left 1 (t s))).continuousAt.tendsto.comp ht)

/-- At the kink we touch the truncated defect from below by l-Z(t).
For t<1 the lower test is simply l-1. -/
theorem PhaseAt.left (p : PhaseAt l t w a s)
    (h : D (l s) (t s) * defect l t s ≤ 0) :
    ∀ᶠ u in 𝓝[<] s, defect l t s < defect l t u := by
  by_cases ht : 1 ≤ t s
  · have hraw := graph_lt p.pos ht p.upper p.wpos p.apos p.slope
    unfold defect at h
    rw [max_eq_right ht] at h
    have d := p.dl.sub ((Z_deriv ht).comp s p.dt)
    have hne : ∀ᶠ u in 𝓝[<] s, 21/22 < t u :=
      (p.dt.continuousAt.tendsto.eventually
        (lt_mem_nhds (show (21:ℝ)/22 < t s by linarith))).filter_mono nhdsWithin_le_nhds
    filter_upwards [higher_left d (lt_of_lt_of_le hraw h), hne] with u hu htu
    change l s - Z (t s) < l u - Z (t u) at hu
    unfold defect
    rw [max_eq_right ht]
    exact hu.trans_le (sub_le_sub_left (Z_max_le htu.le) _)
  · have hlt : t s < 1 := not_le.mp ht
    have dneg : l s*(1+l s)*(t s-1) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos p.pos (by linarith [p.pos])) (sub_neg.mpr hlt)
    filter_upwards [higher_left p.dl dneg] with u hu
    unfold defect
    rw [max_eq_left hlt.le, Z_one]
    linarith only [hu, Z_le_one (le_max_left 1 (t u))]

/-- The rational curve is a strict barrier on a regular branch starting
at the limiting centre. No inequality between l and Z is assumed. -/
theorem center_graph {b : ℝ}
    (flow : ∀ u ≤ b, PhaseAt l t w a u)
    (hl : Tendsto l atBot (𝓝 0)) (ht : Tendsto t atBot (𝓝 3)) :
    l b < Z (max 1 (t b)) := by
  apply sub_neg.mp
  apply below_from_limit (F := defect l t)
  · exact fun u hu => (flow u hu).cont.continuousWithinAt
  · have hma : Tendsto (fun u => max 1 (t u)) atBot (𝓝 3) := by
      simpa only [max_eq_right (show (1:ℝ) ≤ 3 by norm_num)] using
        (tendsto_const_nhds (x := (1:ℝ))).max ht
    have hZ := (Z_deriv (by norm_num : (1:ℝ) ≤ 3)).continuousAt.tendsto.comp hma
    rw [Z_three] at hZ
    have hres := hl.sub hZ
    rw [sub_zero] at hres
    exact hres
  · have hd : Tendsto (fun u => D (l u) (t u)) atBot (𝓝 (D 0 3)) :=
      D_cont.tendsto.comp (hl.prodMk_nhds ht)
    filter_upwards [hd.eventually (gt_mem_nhds D_neg), eventually_le_atBot b] with u hu hub
    intro hnonneg
    exact (flow u hub).left (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hu) hnonneg)
  · intro u hu h
    exact (flow u hu).left (by rw [h, mul_zero])

/-- Propagation on any smooth segment with specified initial state. -/
theorem segment_graph {b c : ℝ} (hbc : b ≤ c)
    (flow : ∀ u ∈ Icc b c, PhaseAt l t w a u)
    (h : l b < Z (max 1 (t b))) : l c < Z (max 1 (t c)) := by
  apply sub_neg.mp
  apply below_level (F := defect l t) hbc
    (fun u hu => (flow u hu).cont.continuousWithinAt) (sub_neg.mpr h)
  intro u hu hz
  exact (flow u ⟨hu.1.le,hu.2⟩).left (by rw [hz,mul_zero])

/-- A downward density jump at fixed radius and mass lowers t while
leaving l unchanged. Both traces obey the strict graph inequality. -/
theorem jump_graph {L t₁ t₂ : ℝ} (h : L < Z (max 1 t₁)) (ht : t₂ ≤ t₁) :
    L < Z (max 1 t₂) :=
  h.trans_le (Z_anti (mem_Ici.mpr (le_max_left 1 t₂)) (mem_Ici.mpr (le_max_left 1 t₁)) (max_le_max le_rfl ht))

/-- Finite concatenations represent the portion of a locally finite
piecewise orbit up to any chosen interior radius. Each phase has
one-sided endpoint data represented by its own differentiable extension. -/
inductive Reachable : ℝ → ℝ → Prop where
  | center {l t w a : ℝ → ℝ} {b : ℝ}
      (flow : ∀ u ≤ b, PhaseAt l t w a u)
      (hl : Tendsto l atBot (𝓝 0)) (ht : Tendsto t atBot (𝓝 3)) :
      Reachable (l b) (t b)
  | jump {L t₁ t₂ : ℝ} (prev : Reachable L t₁) (pos : 0 < t₂) (drop : t₂ ≤ t₁) :
      Reachable L t₂
  | extend {l t w a : ℝ → ℝ} {b c : ℝ}
      (prev : Reachable (l b) (t b)) (hbc : b ≤ c)
      (flow : ∀ u ∈ Icc b c, PhaseAt l t w a u) : Reachable (l c) (t c)

theorem Reachable.graph {L T : ℝ} (h : Reachable L T) : L < Z (max 1 T) := by
  induction h with
  | center f hl ht => exact center_graph f hl ht
  | jump _ _ ht ih => exact jump_graph ih ht
  | extend _ hbc f ih => exact segment_graph hbc f ih

theorem half_of_graph {x T : ℝ} (hx : x < 1) (h : x/(1-x) < Z (max 1 T)) :
    x < 1/2 := by
  have h1 := (div_lt_iff₀ (sub_pos.mpr hx)).mp (h.trans_le (Z_le_one (le_max_left 1 T)))
  linarith

theorem Reachable.compactness {x T : ℝ} (h : Reachable (x/(1-x)) T) (hx : x < 1) :
    x < 1/2 := half_of_graph hx h.graph

end KineticCMP
