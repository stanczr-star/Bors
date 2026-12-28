import KineticCMP.Radial

/-!
# Uniqueness away from the singular centre
A physical solution lifts to the autonomous equation on triples (r,m,u).
Local ODE uniqueness makes equality of two solutions an open condition.
Continuity makes inequality open, so a single common state suffices.
-/

noncomputable section
namespace KineticCMP.RAR
open Set Filter RARTOV RARTOV.AppendixB
open scoped Topology

variable {κ χ mf G c hp R S : ℝ} {m u n v : ℝ → ℝ}

def orbit (m u : ℝ → ℝ) (r : ℝ) : TOVState := (r, m r, u r)

theorem Branch.orbit_mem (p : Branch κ χ mf G c hp R m u) {r : ℝ}
    (hr : r ∈ Ioo 0 R) : orbit m u r ∈ tovDomain κ G c :=
  ⟨hr.1, p.mass_pos r ⟨hr.1, hr.2.le⟩ (p.dm r hr).continuousAt, p.hu r hr, p.margin r hr⟩

theorem Branch.orbit_deriv (p : Branch κ χ mf G c hp R m u) {r : ℝ}
    (hr : r ∈ Ioo 0 R) :
    HasDerivAt (orbit m u) (tovField κ χ mf G c hp (orbit m u r)) r :=
  (hasDerivAt_id r).prodMk ((p.dm r hr).prodMk (p.du r hr))

theorem local_unique (p : Branch κ χ mf G c hp R m u)
    (q : Branch κ χ mf G c hp S n v) {r : ℝ}
    (hr : r ∈ Ioo 0 R) (hs : r ∈ Ioo 0 S) (he : orbit m u r = orbit n v r) :
    orbit m u =ᶠ[𝓝 r] orbit n v := by
  obtain ⟨K, D, hD, hL⟩ :=
    (contDiffAt_tovField κ χ mf G c hp p.hκ p.hχ p.hc.ne' _
      (p.orbit_mem hr)).exists_lipschitzOnWith
  refine ODE_solution_unique_of_eventually (v := fun _ => tovField κ χ mf G c hp)
    (s := fun _ => D) (K := K) (Eventually.of_forall (fun _ => hL)) ?_ ?_ he
  · filter_upwards [Ioo_mem_nhds hr.1 hr.2, (p.orbit_deriv hr).continuousAt hD] with t ht htD
    exact ⟨p.orbit_deriv ht, htD⟩
  · rw [he] at hD
    filter_upwards [Ioo_mem_nhds hs.1 hs.2, (q.orbit_deriv hs).continuousAt hD] with t ht htD
    exact ⟨q.orbit_deriv ht, htD⟩

/-- Two intersecting TOV branches agree throughout their common open interval. -/
theorem interior_unique (p : Branch κ χ mf G c hp R m u)
    (q : Branch κ χ mf G c hp S n v) {a : ℝ} (ha : a ∈ Ioo 0 (min R S))
    (h : m a = n a ∧ u a = v a) :
    ∀ r ∈ Ioo 0 (min R S), m r = n r ∧ u r = v r := by
  let E := fun r => orbit m u r = orbit n v r
  have E₀ : E a := Prod.ext rfl (Prod.ext h.1 h.2)
  have hc : ∀ t ∈ Ioo 0 (min R S), ∀ᶠ z in 𝓝[Ioo 0 (min R S)] t, E t ↔ E z := by
    intro t ht
    have hr : t ∈ Ioo 0 R := ⟨ht.1,(lt_min_iff.mp ht.2).1⟩
    have hs : t ∈ Ioo 0 S := ⟨ht.1,(lt_min_iff.mp ht.2).2⟩
    apply Eventually.filter_mono nhdsWithin_le_nhds
    by_cases he : E t
    · filter_upwards [local_unique p q hr hs he] with z hz
      exact iff_of_true he hz
    · have hne : (orbit m u - orbit n v) t ≠ 0 := sub_ne_zero.mpr he
      have hcont := (p.orbit_deriv hr).continuousAt.sub (q.orbit_deriv hs).continuousAt
      filter_upwards [hcont.eventually_ne hne] with z hz
      exact iff_of_false he (sub_ne_zero.mp hz)
  intro r hr
  have e : E r := ((convex_Ioo (0:ℝ) (min R S)).isPreconnected.induction₂
    (fun s t => E s ↔ E t) hc (fun _ _ _ _ _ _ => Iff.trans)
    (fun _ _ _ _ => Iff.symm) ha hr).mp E₀
  exact ⟨congrArg (fun z : TOVState => z.2.1) e, congrArg (fun z : TOVState => z.2.2) e⟩

end KineticCMP.RAR
