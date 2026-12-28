import KineticCMP.Overlap
import KineticCMP.FiniteRadius
import KineticCMP.Continuation

/-!
# Maximal positive orbit and the first vacuum

Take the union of the regular solutions with one central cutoff. Compatibility
makes this a single orbit, even when the radii have no largest member a priori.
The no-infinite-branch theorem bounds the set of radii. Its supremum belongs
to the set because the equation is local on the open matter interval.
The finite-limit theorem and continuation at interior states force zero cutoff.
-/

noncomputable section
namespace KineticCMP.RAR
open Set Filter RARTOV RARTOV.AppendixB
open scoped Topology
set_option maxHeartbeats 1200000

variable {κ χ mf G c hp uc R : ℝ} {m u : ℝ → ℝ}

/-- The endpoint is deliberately excluded from the differential equations. -/
def radii (κ χ mf G c hp uc : ℝ) : Set ℝ :=
  {S | ∃ n v : ℝ → ℝ, v 0 = uc ∧ Branch κ χ mf G c hp S n v}

/-- Choose one pair of functions agreeing with every regular branch on its
interval. The max with zero gives the continuous convention at the centre. -/
private theorem coherent (κ χ mf G c hp uc : ℝ) :
    ∃ m u : ℝ → ℝ, ∀ {S : ℝ} {n v : ℝ → ℝ}, v 0 = uc →
      Branch κ χ mf G c hp S n v → ∀ r < S,
      m r = n (max 0 r) ∧ u r = v (max 0 r) := by
  classical
  have point : ∀ r : ℝ, ∃ M U : ℝ, ∀ (S : ℝ) (n v : ℝ → ℝ), v 0 = uc →
      Branch κ χ mf G c hp S n v → r < S →
      M = n (max 0 r) ∧ U = v (max 0 r) := by
    intro r
    by_cases h : ∃ T ∈ radii κ χ mf G c hp uc, r < T
    · obtain ⟨T,⟨a,b,he,p⟩,ht⟩ := h
      refine ⟨a (max 0 r),b (max 0 r),?_⟩
      intro S n v hv q hs
      exact overlap p q (he.trans hv.symm) (le_max_left _ _)
        (max_lt p.hR ht) (max_lt q.hR hs)
    · refine ⟨0,0,?_⟩
      intro S n v hv q hs
      exact (h ⟨S,⟨n,v,hv,q⟩,hs⟩).elim
  choose m u h using point
  exact ⟨m,u,fun {_} {_ _} he p r hr => h r _ _ _ he p hr⟩

/-- A union over compatible branches solves the equations everywhere
strictly below the supremum, whether finite or infinite. -/
theorem union_branch (κ χ mf G c hp uc : ℝ)
    (hne : (radii κ χ mf G c hp uc).Nonempty) :
    ∃ m u : ℝ → ℝ, u 0 = uc ∧ (∀ r : ℝ, r ≤ 0 → m r = 0 ∧ u r = uc) ∧
      ∀ R : ℝ, 0 < R → (∀ r < R, ∃ S ∈ radii κ χ mf G c hp uc, r < S) →
        Branch κ χ mf G c hp R m u := by
  obtain ⟨m,u,he⟩ := coherent κ χ mf G c hp uc
  obtain ⟨T,a,b,hb,p⟩ := hne
  have left : ∀ r : ℝ, r ≤ 0 → m r = 0 ∧ u r = uc := by
    intro r hr
    have h := he hb p r (hr.trans_lt p.hR)
    rwa [max_eq_left hr,p.hm0,hb] at h
  have hmax : ContinuousAt (fun r : ℝ => max 0 r) 0 :=
    continuousAt_const.max continuousAt_id
  have hm : ContinuousAt m 0 := by
    have h : ContinuousAt a (max (0:ℝ) 0) := by rw [max_self]; exact p.hm
    apply (h.comp hmax).congr
    filter_upwards [Iio_mem_nhds p.hR] with r hr
    exact (he hb p r hr).1.symm
  have hu : ContinuousAt u 0 := by
    have h : ContinuousAt b (max (0:ℝ) 0) := by rw [max_self]; exact p.hu0
    apply (h.comp hmax).congr
    filter_upwards [Iio_mem_nhds p.hR] with r hr
    exact (he hb p r hr).2.symm
  refine ⟨m,u,(left 0 le_rfl).2,left,?_⟩
  intro R hR hcover
  have localBranch : ∀ r < R, ∃ S : ℝ, r < S ∧ Branch κ χ mf G c hp S m u := by
    intro r hr
    obtain ⟨S,⟨n,v,hv,q⟩,hs⟩ := hcover r hr
    refine ⟨S,hs,q.transfer ?_ ?_ hm hu⟩
    · intro z hz
      simpa only [max_eq_right hz.1] using (he hv q z hz.2).1
    · intro z hz
      simpa only [max_eq_right hz.1] using (he hv q z hz.2).2
  obtain ⟨S,_,q⟩ := localBranch 0 hR
  refine ⟨q.hκ,q.hχ,q.hmf,q.hG,q.hc,q.hhp,hR,q.hm0,hm,hu,q.huc,?_,?_,?_,?_⟩
  · intro r hr
    obtain ⟨_,hs,w⟩ := localBranch r hr.2
    exact w.hu r ⟨hr.1,hs⟩
  · intro r hr
    obtain ⟨_,hs,w⟩ := localBranch r hr.2
    exact w.margin r ⟨hr.1,hs⟩
  · intro r hr
    obtain ⟨_,hs,w⟩ := localBranch r hr.2
    exact w.dm r ⟨hr.1,hs⟩
  · intro r hr
    obtain ⟨_,hs,w⟩ := localBranch r hr.2
    exact w.du r ⟨hr.1,hs⟩

/-- The nonempty set of admissible radii has a greatest element. -/
theorem finite_maximal (hne : (radii κ χ mf G c hp uc).Nonempty) :
    ∃ (R : ℝ) (m u : ℝ → ℝ), u 0 = uc ∧ Branch κ χ mf G c hp R m u ∧
      (∀ r : ℝ, r ≤ 0 → m r = 0 ∧ u r = uc) ∧
      IsGreatest (radii κ χ mf G c hp uc) R := by
  obtain ⟨m,u,h0,hl,solve⟩ := union_branch κ χ mf G c hp uc hne
  have hb : BddAbove (radii κ χ mf G c hp uc) := by
    by_contra h
    exact no_infinite_branch (fun R hR => solve R hR (fun r _ => not_bddAbove_iff.mp h r))
  let R := sSup (radii κ χ mf G c hp uc)
  have hR : 0 < R := by
    obtain ⟨T,ht⟩ := hne
    have htR := le_csSup hb ht
    obtain ⟨_,_,_,p⟩ := ht
    exact p.hR.trans_le htR
  have p := solve R hR (fun _ hr => exists_lt_of_lt_csSup hne hr)
  exact ⟨R,m,u,h0,p,hl,⟨⟨m,u,h0,p⟩,fun _ ht => le_csSup hb ht⟩⟩

/-- The only possible terminal state of the maximal orbit is vacuum. -/
theorem maximal_vacuum_limit (p : Branch κ χ mf G c hp R m u)
    (hmax : IsGreatest (radii κ χ mf G c hp (u 0)) R) :
    ∃ M : ℝ, 0 < M ∧ Tendsto m (𝓝[<] R) (𝓝 M) ∧ Tendsto u (𝓝[<] R) (𝓝 0) := by
  obtain ⟨M,U,hm,hu,hM,hU,hd,hx⟩ := p.finite_limits
  rcases eq_or_lt_of_le hU with he | h
  · exact ⟨M,hM,hm,he.symm ▸ hu⟩
  obtain ⟨S,n,v,hRS,he,q⟩ := extend_at p hm hu hM ⟨h,hd⟩ (hx.trans_lt (by norm_num))
  exact (hRS.not_ge (hmax.2 (show S ∈ radii κ χ mf G c hp (u 0) from ⟨n,v,he,q⟩))).elim

end KineticCMP.RAR
