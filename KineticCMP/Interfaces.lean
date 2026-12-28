import KineticCMP.Path

/-!
# Piecewise smooth trajectories and pressure interfaces

A phase is represented by its own differentiable extension at each endpoint.
The two traces of a density jump share log radius and compactness. Matching
the pressure is needed only to identify the two metric derivatives.
-/

open Set Filter
open scoped Topology
noncomputable section
namespace KineticCMP

/-- Starting below 3 at the inner endpoint suffices on the entire phase. -/
theorem ray_lt_three_segment {x y w a : ℝ → ℝ} {b c : ℝ}
    (flow : ∀ s ∈ Icc b c, XYAt x y w a s) (h : ray x y b < 3) :
    ∀ s ∈ Icc b c, ray x y s < 3 := by
  intro s hs
  have sub : Icc b s ⊆ Icc b c := Icc_subset_Icc_right hs.2
  apply below_level hs.1
    (fun u hu => (flow u (sub hu)).ray_deriv.continuousAt.continuousWithinAt) h
  intro u hu he
  have p := flow u (sub ⟨hu.1.le, hu.2⟩)
  apply higher_left p.ray_deriv
  have hl : 0 < lam x u := div_pos p.hx (sub_pos.mpr p.hx1)
  have hw := p.hw
  have ha := p.ha
  rw [he, sub_self, zero_sub]
  exact mul_neg_of_pos_of_neg (by norm_num) (neg_neg_of_pos (mul_pos hl (by unfold B; positivity)))

/-- Finite histories up to a given log radius. A density jump keeps x fixed,
and the next smooth piece starts with the outer values of x and y. -/
inductive XYReachable : ℝ → ℝ → ℝ → Prop where
  | center {x y w a : ℝ → ℝ} {b : ℝ}
      (flow : ∀ s ≤ b, XYAt x y w a s)
      (hx : Tendsto x atBot (𝓝 0)) (ht : Tendsto (ray x y) atBot (𝓝 3)) :
      XYReachable b (x b) (y b)
  | smooth {x y w a : ℝ → ℝ} {b c : ℝ}
      (prev : XYReachable b (x b) (y b)) (hbc : b ≤ c)
      (flow : ∀ s ∈ Icc b c, XYAt x y w a s) :
      XYReachable c (x c) (y c)
  | jump {s X Y₁ Y₂ : ℝ}
      (prev : XYReachable s X Y₁) (pos : 0 < Y₂) (drop : Y₂ ≤ Y₁) :
      XYReachable s X Y₂

namespace XYReachable

variable {s X Y W : ℝ}

private theorem state (h : XYReachable s X Y) :
    0 < X ∧ X < 1 ∧ 0 < Y ∧ Reachable (X/(1-X)) (Y/X) := by
  induction h with
  | @center x y w a b flow hx ht =>
    have p := flow b le_rfl
    refine ⟨p.hx, p.hx1, p.hy, Reachable.center (l := lam x) (t := ray x y)
      (w := w) (a := a) (b := b) ?_ ?_ ht⟩
    · intro u hu
      exact (flow u hu).toPhase (ray_lt_three (fun v hv => flow v (hv.trans hu)) ht)
    · have hlim := hx.div (hx.const_sub 1) (by norm_num)
      rw [zero_div] at hlim
      exact hlim
  | @smooth x y w a b c _ hbc flow ih =>
    obtain ⟨hx, hx1, hy, hr⟩ := ih
    have hstart := reachable_bounds hx hx1 hy (flow b ⟨le_rfl, hbc⟩).hw3 hr
    have ht := ray_lt_three_segment flow ((div_lt_iff₀ hx).mpr hstart.wedge)
    have p := flow c ⟨hbc, le_rfl⟩
    exact ⟨p.hx, p.hx1, p.hy, Reachable.extend (l := lam x) (t := ray x y)
      (w := w) (a := a) hr hbc (fun u hu => (flow u hu).toPhase (ht u hu))⟩
  | jump _ pos drop ih =>
    obtain ⟨hx, hx1, _, hr⟩ := ih
    exact ⟨hx, hx1, pos, hr.jump (div_pos pos hx) (div_le_div_of_nonneg_right drop hx.le)⟩

theorem toReachable (h : XYReachable s X Y) : Reachable (X/(1-X)) (Y/X) :=
  h.state.2.2.2

/-- The compactness and optical estimates apply to every attained trace. -/
theorem bounds (h : XYReachable s X Y) (hw : W ≤ 1/3) : Bounds X Y W := by
  obtain ⟨hx, hx1, hy, hr⟩ := h.state
  exact reachable_bounds hx hx1 hy hw hr

/-- At a pressure-matched interface the metric equation gives the same
radial derivative on each side. The inner trace alone supplies the gap,
so even the outer density is not needed separately from its pressure. -/
theorem no_interface_light_ring {X' Y' W' c v₁ v₂ d₁ d₂ : ℝ}
    (h : XYReachable s X Y) (hw : W ≤ 1/3) (hc : 0 < c)
    (hx : X' = X) (hq : W'*Y' = W*Y)
    (hin : Real.exp s*d₁ = (X+W*Y)/(2*(1-X)))
    (hout : Real.exp s*d₂ = (X'+W'*Y')/(2*(1-X'))) :
    d₁ = d₂ ∧ ¬ NullCircleAt (Real.exp s) c v₁ d₁ ∧
      ¬ NullCircleAt (Real.exp s) c v₂ d₂ := by
  rw [hx, hq] at hout
  have hb := h.bounds hw
  exact ⟨mul_left_cancel₀ (Real.exp_pos s).ne' (hin.trans hout.symm),
    hb.no_circle hc hin, hb.no_circle hc hout⟩

end XYReachable
end KineticCMP
