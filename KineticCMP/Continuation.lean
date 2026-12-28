import KineticCMP.Radial
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Continuation at a finite physical interior state

The original mass and cutoff need only have left limits at the stopping
radius. We restart the lifted TOV field at these limits. Continuity of the
field forces the two one-sided derivatives to agree at the join.
-/

noncomputable section
namespace KineticCMP.RAR
open Set Filter RARTOV RARTOV.AppendixB
open scoped Topology
set_option maxHeartbeats 1500000

variable {κ χ mf G c hp R M U : ℝ} {m u : ℝ → ℝ}

/-- Join two solutions of an autonomous ODE, using only the left-hand
limit of the first solution and continuity of the field at the join. -/
private theorem join_deriv {F : TOVState → TOVState} {g f w : ℝ → TOVState} {ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hl : Tendsto g (𝓝[<] R) (𝓝 (f R)))
    (hc : ContinuousAt F (f R))
    (hg : ∀ t ∈ Ioo 0 R, HasDerivAt g (F (g t)) t)
    (hf : ∀ t ∈ Ioo (R-ε) (R+ε), HasDerivAt f (F (f t)) t)
    (hleft : EqOn w g (Iio R)) (hright : EqOn w f (Ici R)) :
    ∀ t ∈ Ioo 0 (R+ε), HasDerivAt w (F (w t)) t := by
  have hd : ∀ t ∈ Ioo 0 R, HasDerivAt w (F (g t)) t := by
    intro t ht
    apply (hg t ht).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ht.2] with s hs using hleft hs
  intro t ht
  rcases lt_trichotomy t R with h | h | h
  · rw [hleft h]
    exact hd t ⟨ht.1,h⟩
  · subst t
    have hne : Ioo 0 R ∈ 𝓝[<] R := Ioo_mem_nhdsLT hR
    have he : w R = f R := hright (mem_Ici.mpr le_rfl)
    have hcont : ContinuousWithinAt w (Iio R) R := by
      unfold ContinuousWithinAt
      rw [he]
      apply hl.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx using (hleft hx).symm
    have hwd : HasDerivWithinAt w (F (f R)) (Iic R) R := by
      refine hasDerivWithinAt_Iic_of_tendsto_deriv
        (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
        (hcont.mono Ioo_subset_Iio_self) hne ?_
      apply (hc.tendsto.comp hl).congr'
      filter_upwards [hne] with s hs using (hd s hs).deriv.symm
    have hwf := (hf R ⟨sub_lt_self _ hε, lt_add_of_pos_right _ hε⟩).hasDerivWithinAt
      (s := Ici R)
    rw [he]
    exact (hwd.union (hwf.congr (fun _ hx => hright hx) he)).hasDerivAt
      (by rw [Iic_union_Ici]; exact univ_mem)
  · rw [hright h.le]
    apply (hf t ⟨(sub_lt_self _ hε).trans h, ht.2⟩).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with s hs using hright (le_of_lt (show R < s from hs))

/-- The extension preserves both functions at every radius below R. -/
theorem extend_at_eqOn (p : Branch κ χ mf G c hp R m u)
    (hm : Tendsto m (𝓝[<] R) (𝓝 M)) (hu : Tendsto u (𝓝[<] R) (𝓝 U))
    (hM : 0 < M) (hU : U ∈ kineticDomain κ) (hx : compactnessRatio G c R M < 1) :
    ∃ (S : ℝ) (n v : ℝ → ℝ), R < S ∧ EqOn n m (Iio R) ∧ EqOn v u (Iio R) ∧
      Branch κ χ mf G c hp S n v := by
  have hinit : (R, (M,U)) ∈ tovDomain κ G c := ⟨p.hR,hM,hU,hx⟩
  obtain ⟨f,hf,ε,hε,hode⟩ := exists_tov_interior_physical κ χ mf G c hp R M U
    p.hκ p.hχ p.hc.ne' hinit
  let g : ℝ → TOVState := fun r => (r, (m r, u r))
  let w : ℝ → TOVState := fun r => if r < R then g r else f r
  let n := fun r => (w r).2.1
  let v := fun r => (w r).2.2
  have hleft : EqOn w g (Iio R) := fun _ h => ite_eq_left h
  have hright : EqOn w f (Ici R) := fun _ h => ite_eq_right (not_lt.mpr h)
  have hn : EqOn n m (Iio R) := fun _ h => congrArg (fun q => q.2.1) (hleft h)
  have hv : EqOn v u (Iio R) := fun _ h => congrArg (fun q => q.2.2) (hleft h)
  have hlim : Tendsto g (𝓝[<] R) (𝓝 (f R)) := by
    rw [hf]
    exact (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds (hm.prodMk_nhds hu)
  have hcont : ContinuousAt (tovField κ χ mf G c hp) (f R) := by
    rw [hf]
    exact (contDiffAt_tovField κ χ mf G c hp p.hκ p.hχ p.hc.ne' _ hinit).continuousAt
  have hd := join_deriv p.hR hε hlim hcont
    (fun t ht => (hasDerivAt_id' t).prodMk ((p.dm t ht).prodMk (p.du t ht)))
    (fun t ht => (hode t ht).1) hleft hright
  have hstate : ∀ r ∈ Ioo 0 (R+ε), (w r).1 = r ∧ v r ∈ kineticDomain κ ∧
      compactnessRatio G c r (n r) < 1 := by
    intro r hr
    by_cases h : r < R
    · rw [hleft h, hn h, hv h]
      exact ⟨rfl,p.hu r ⟨hr.1,h⟩,p.margin r ⟨hr.1,h⟩⟩
    · have hge := le_of_not_gt h
      obtain ⟨_,hrad,hphys⟩ := hode r ⟨(sub_lt_self _ hε).trans_le hge,hr.2⟩
      have hgap := hphys.2.2.2
      rw [hrad] at hgap
      unfold n v
      rw [hright hge]
      exact ⟨hrad,hphys.2.2.1,hgap⟩
  have hs : R < R+ε := lt_add_of_pos_right _ hε
  refine ⟨R+ε,n,v,hs,hn,hv,p.hκ,p.hχ,p.hmf,p.hG,p.hc,p.hhp,p.hR.trans hs,
    (hn p.hR).trans p.hm0, ?_, ?_, (hv p.hR).symm ▸ p.huc,
    fun r hr => (hstate r hr).2.1, fun r hr => (hstate r hr).2.2, ?_, ?_⟩
  · apply p.hm.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds p.hR] with r hr using hn hr
  · apply p.hu0.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds p.hR] with r hr using hv hr
  · intro r hr
    have h := (hd r hr).hasFDerivAt.snd.fst.hasDerivAt
    simpa [tovField, (hstate r hr).1, n, v] using h
  · intro r hr
    have h := (hd r hr).hasFDerivAt.snd.snd.hasDerivAt
    simpa [tovField, (hstate r hr).1, n, v] using h

/-- A finite endpoint with interior limiting data cannot be maximal. -/
theorem extend_at (p : Branch κ χ mf G c hp R m u)
    (hm : Tendsto m (𝓝[<] R) (𝓝 M)) (hu : Tendsto u (𝓝[<] R) (𝓝 U))
    (hM : 0 < M) (hU : U ∈ kineticDomain κ) (hx : compactnessRatio G c R M < 1) :
    ∃ (S : ℝ) (n v : ℝ → ℝ), R < S ∧ v 0 = u 0 ∧ Branch κ χ mf G c hp S n v := by
  obtain ⟨S,n,v,hS,_,hv,h⟩ := extend_at_eqOn p hm hu hM hU hx
  exact ⟨S,n,v,hS,hv p.hR,h⟩

end KineticCMP.RAR
