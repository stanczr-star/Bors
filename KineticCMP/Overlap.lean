import KineticCMP.CenterUnique
import KineticCMP.InteriorUnique
import KineticCMP.Endpoint

/-!
# Compatibility of all regular solutions with one central value

Uniqueness near zero and in the interior give equality on the entire
overlap. A vacuum endpoint of one branch precludes positive continuation
along any other branch from the same data.
-/

noncomputable section
namespace KineticCMP.RAR
open Set Filter RARTOV RARTOV.AppendixB
open scoped Topology

variable {κ χ mf G c hp R S : ℝ} {m u n v : ℝ → ℝ}

/-- Uniqueness up to the earlier endpoint, including the centre. -/
theorem overlap (p : Branch κ χ mf G c hp R m u)
    (q : Branch κ χ mf G c hp S n v) (he : u 0 = v 0)
    {r : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hrS : r < S) :
    m r = n r ∧ u r = v r := by
  rcases eq_or_lt_of_le hr with h | h
  · subst r
    exact ⟨p.hm0.trans q.hm0.symm,he⟩
  have ha : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 (min R S) :=
    Ioo_mem_nhdsGT (lt_min p.hR q.hR)
  obtain ⟨a,ha',h0⟩ := (ha.and (center_unique p q he)).exists
  exact interior_unique p q ha' h0 r ⟨h,lt_min hrR hrS⟩

/-- A continuous zero is a genuine obstruction to further positive matter. -/
theorem radius_maximal (p : Branch κ χ mf G c hp R m u) (b : Vacuum R m u)
    (q : Branch κ χ mf G c hp S n v) (he : u 0 = v 0) : S ≤ R := by
  by_contra! h
  have hR : R ∈ Ioo 0 S := ⟨p.hR,h⟩
  have hlim : Tendsto v (𝓝[<] R) (𝓝 (u R)) := by
    refine (b.hu.continuousWithinAt (s := Iio R) |>.tendsto).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT p.hR] with r hr
    exact (overlap p q he hr.1.le hr.2 (hr.2.trans h)).2
  have hval : u R = v R := tendsto_nhds_unique hlim
    ((q.du R hR).continuousAt.continuousWithinAt.tendsto)
  exact (q.hu R hR).1.ne' (hval.symm.trans b.hz)

/-- Physical uniqueness includes the total mass and the first vacuum radius.
No convention on representatives outside the physical interval is used. -/
theorem vacuum_unique (p : Branch κ χ mf G c hp R m u) (b : Vacuum R m u)
    (q : Branch κ χ mf G c hp S n v) (d : Vacuum S n v) (he : u 0 = v 0) :
    R = S ∧ EqOn m n (Icc 0 R) ∧ EqOn u v (Icc 0 R) := by
  have e := le_antisymm (radius_maximal q d p he.symm) (radius_maximal p b q he)
  subst S
  have hlim : Tendsto n (𝓝[<] R) (𝓝 (m R)) := by
    refine (b.hm.continuousWithinAt (s := Iio R) |>.tendsto).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT p.hR] with r hr
    exact (overlap p q he hr.1.le hr.2 hr.2).1
  have hmass := tendsto_nhds_unique hlim d.hm.continuousWithinAt.tendsto
  refine ⟨rfl,?_,?_⟩
  · intro r hr
    rcases eq_or_lt_of_le hr.2 with h | h
    · subst r; exact hmass
    exact (overlap p q he hr.1 h h).1
  · intro r hr
    rcases eq_or_lt_of_le hr.2 with h | h
    · subst r; exact b.hz.trans d.hz.symm
    exact (overlap p q he hr.1 h h).2

end KineticCMP.RAR
