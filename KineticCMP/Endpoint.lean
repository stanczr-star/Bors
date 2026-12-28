import KineticCMP.Radial

/-!
# Finite endpoints of regular branches

The mass is increasing and is bounded by the compactness estimate. The cutoff
is decreasing and remains nonnegative. Taking their left limits leaves just
two possibilities, a physical interior state or zero cutoff.
-/

noncomputable section
namespace KineticCMP.RAR
open Set Filter RARTOV RARTOV.AppendixB
open scoped Topology

variable {κ χ mf G c hp R S : ℝ} {m u n v : ℝ → ℝ}

namespace Branch
variable (p : Branch κ χ mf G c hp R m u)
include p

theorem restrict (hS : 0 < S) (hle : S ≤ R) : Branch κ χ mf G c hp S m u :=
  ⟨p.hκ,p.hχ,p.hmf,p.hG,p.hc,p.hhp,hS,p.hm0,p.hm,p.hu0,p.huc,
    fun r hr => p.hu r ⟨hr.1, hr.2.trans_le hle⟩,
    fun r hr => p.margin r ⟨hr.1, hr.2.trans_le hle⟩,
    fun r hr => p.dm r ⟨hr.1, hr.2.trans_le hle⟩,
    fun r hr => p.du r ⟨hr.1, hr.2.trans_le hle⟩⟩

/-- Only the values on the half-open physical interval matter, provided
the ambient representatives are continuous at the centre. -/
theorem transfer (hm : EqOn n m (Ico 0 R)) (hu : EqOn v u (Ico 0 R))
    (hn : ContinuousAt n 0) (hv : ContinuousAt v 0) :
    Branch κ χ mf G c hp R n v := by
  have h0 : (0:ℝ) ∈ Ico 0 R := ⟨le_rfl,p.hR⟩
  have sub : Ioo (0:ℝ) R ⊆ Ico 0 R := Ioo_subset_Ico_self
  refine ⟨p.hκ,p.hχ,p.hmf,p.hG,p.hc,p.hhp,p.hR,(hm h0).trans p.hm0,
    hn,hv,by rw [hu h0]; exact p.huc,?_,?_,?_,?_⟩
  · intro r hr
    rw [hu (sub hr)]
    exact p.hu r hr
  · intro r hr
    rw [hm (sub hr)]
    exact p.margin r hr
  · intro r hr
    rw [hu (sub hr)]
    apply (p.dm r hr).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with z hz
    exact hm (sub hz)
  · intro r hr
    rw [hm (sub hr), hu (sub hr)]
    apply (p.du r hr).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with z hz
    exact hu (sub hz)

theorem mass_increasing : StrictMonoOn m (Ico 0 R) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
  · intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · exact h ▸ p.hm.continuousWithinAt
    exact (p.dm t ⟨h, ht.2⟩).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ico] at ht
    rw [(p.dm t ht).deriv]
    have := ht.1
    have := densityEnergy_pos κ χ _ mf c hp p.hκ p.hχ (p.hu t ht) p.hmf p.hc p.hhp
    positivity

theorem cutoff_decreasing : StrictAntiOn u (Ico 0 R) := by
  apply strictAntiOn_of_deriv_neg (convex_Ico _ _)
  · intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · exact h ▸ p.hu0.continuousWithinAt
    exact (p.du t ⟨h, ht.2⟩).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ico] at ht
    rw [(p.du t ht).deriv]
    have := pressureMass_pos κ χ _ mf c hp p.hκ p.hχ (p.hu t ht) p.hmf p.hc p.hhp
    have := p.mass_pos t ⟨ht.1, ht.2.le⟩ (p.dm t ht).continuousAt
    have hb : 0 < beta κ (u t) := div_pos p.hκ (p.hu t ht).2
    have := sub_pos.mpr (p.margin t ht)
    have := ht.1
    have := p.hc
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos p.hG)
      (by positivity)) (by positivity)

theorem mass_bound {r : ℝ} (hr : r ∈ Ico 0 R) : m r ≤ R*c^2/(4*G) := by
  have := p.hG
  have := p.hc
  have := p.hR
  rcases eq_or_lt_of_le hr.1 with h | h
  · rw [← h, p.hm0]
    positivity
  have hx := (p.radial_bounds r ⟨h,hr.2⟩).half
  unfold compactnessRatio at hx
  rw [div_lt_iff₀ (by positivity : 0 < r*c^2)] at hx
  rw [le_div_iff₀ (by positivity : 0 < 4*G)]
  nlinarith only [hx, mul_le_mul_of_nonneg_right hr.2.le (sq_nonneg c)]

/-- There are finite limits at any positive finite right endpoint. -/
theorem finite_limits :
    ∃ M U : ℝ, Tendsto m (𝓝[<] R) (𝓝 M) ∧ Tendsto u (𝓝[<] R) (𝓝 U) ∧
      0 < M ∧ 0 ≤ U ∧ 0 < 1-κ*U ∧ compactnessRatio G c R M ≤ 1/2 := by
  let f := fun t : ℝ => max 0 t
  have hf : MapsTo f (Iio R) (Ico 0 R) :=
    fun t ht => ⟨le_max_left _ _,max_lt p.hR ht⟩
  have hm : MonotoneOn (m ∘ f) (Iio R) :=
    fun _ ha _ hb hab => p.mass_increasing.monotoneOn (hf ha) (hf hb) (max_le_max le_rfl hab)
  have hu : AntitoneOn (u ∘ f) (Iio R) :=
    fun _ ha _ hb hab => p.cutoff_decreasing.antitoneOn (hf ha) (hf hb) (max_le_max le_rfl hab)
  have hmb : BddAbove ((m ∘ f) '' Iio R) := by
    refine ⟨R*c^2/(4*G), ?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact p.mass_bound (hf ht)
  have hub : BddBelow ((u ∘ f) '' Iio R) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t,ht,rfl⟩
    change 0 ≤ u (f t)
    rcases eq_or_lt_of_le (hf ht).1 with h | h
    · rw [← h]; exact p.huc.1.le
    exact (p.hu _ ⟨h,(hf ht).2⟩).1.le
  let M := sSup ((m ∘ f) '' Iio R)
  let U := sInf ((u ∘ f) '' Iio R)
  have he : ∀ᶠ t in 𝓝[<] R, f t = t := by
    filter_upwards [Ioo_mem_nhdsLT p.hR] with t ht
    exact max_eq_right ht.1.le
  have hM : Tendsto m (𝓝[<] R) (𝓝 M) :=
    (hm.tendsto_nhdsLT hmb).congr' (he.mono (fun _ h => congrArg m h))
  have hU : Tendsto u (𝓝[<] R) (𝓝 U) :=
    (hu.tendsto_nhdsLT hub).congr' (he.mono (fun _ h => congrArg u h))
  refine ⟨M,U,hM,hU,?_,?_,?_,?_⟩
  · obtain ⟨t,ht,htr⟩ := exists_between p.hR
    have htM := p.mass_pos t ⟨ht,htr.le⟩ (p.dm t ⟨ht,htr⟩).continuousAt
    exact htM.trans_le (le_csSup hmb ⟨t,htr,congrArg m (max_eq_right ht.le)⟩)
  · apply ge_of_tendsto hU
    filter_upwards [Ioo_mem_nhdsLT p.hR] with t ht
    exact (p.hu t ht).1.le
  · have huc : U ≤ u 0 := csInf_le hub ⟨0,p.hR,congrArg u (max_self _)⟩
    exact p.huc.2.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left huc p.hκ.le) _)
  · have := p.hR
    have := p.hc
    have hi : Tendsto (fun r => r) (𝓝[<] R) (𝓝 R) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    apply le_of_tendsto ((hM.const_mul (2*G)).div (hi.mul_const (c^2)) (by positivity))
    filter_upwards [Ioo_mem_nhdsLT p.hR] with t ht
    exact (p.radial_bounds t ht).half.le

end Branch
end KineticCMP.RAR
