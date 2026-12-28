import KineticCMP.Comparison
import KineticCMP.Global

/-!
# Testing the comparison on regular stars

For a fixed χ and positive physical scales the same interval is necessary
even if comparison is tested only along regular stellar profiles. The
centre gives the limiting ray 3. This compares the two vector fields at
the same points and does not order two different solutions.
-/

noncomputable section
namespace KineticCMP.Sharp

open RARTOV.AppendixB RARTOV.PhysicalBridge
open RARTOV (linearField nonlinearField)
open Set Filter
open scoped Topology

variable {κ χ mf G c hp k : ℝ}

theorem star_strict (hk : k ∈ Icc (kMinus M) (kPlus M))
    (p : RAR.Star κ χ mf G c hp) {s : ℝ} (hs : s < Real.log p.R) :
    deriv (Y κ χ mf G c hp p.u) s <
      linearField k (X G c p.m s) (Y κ χ mf G c hp p.u s) := by
  have t := p.branch.flow s hs
  rw [t.dy.deriv]
  exact comparison_strict hk p.branch.hκ p.branch.hχ
    (p.branch.hu _ (p.branch.inside s hs)) ⟨t.hx,t.hx1⟩
      ⟨t.hy,(p.branch.bounds s hs).wedge.le⟩

private theorem centre_limits (p : RAR.Star κ χ mf G c hp) :
    Tendsto (fun s => kineticW κ χ (p.u (Real.exp s))) atBot (𝓝 (kineticW κ χ (p.u 0))) ∧
    Tendsto (fun s => kineticSlope κ χ (p.u (Real.exp s))) atBot
      (𝓝 (kineticSlope κ χ (p.u 0))) := by
  have h := p.branch
  have hu := h.huc
  have hκ := h.hκ
  have hχ := h.hχ
  have ht := h.hu0.tendsto.comp Real.tendsto_exp_atBot
  have ha := (hasDerivAt_momentA κ χ _ hκ hχ hu.1 hu.2).continuousAt.tendsto.comp ht
  have hb := (hasDerivAt_momentB κ χ _ hκ hχ hu.1 hu.2).continuousAt.tendsto.comp ht
  have hc := (continuousAt_momentC κ χ _ hκ hχ hu).tendsto.comp ht
  have hp := momentA_pos κ χ _ hκ hχ hu.1 hu.2
  have hq := momentB_pos κ χ _ hκ hχ hu.1 hu.2
  have hr := momentC_nonneg κ χ _ hκ hχ hu.1 hu.2
  exact ⟨ha.div ((ha.add hb).const_mul 3) (by positivity),
    (((ha.const_mul 4).div_const 3).add hb).div
      (((ha.const_mul 4).add (hb.const_mul 5)).add hc) (by positivity)⟩

private theorem reverse_field {x y w a : ℝ} (hk : 0 < k) (ha : 0 < a)
    (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y)
    (h : k*(1+w)*(1+w*(y/x)) < a*(1+k)*(1+k*(y/x))) :
    linearField k x y < nonlinearField w a x y := by
  have hd := sub_pos.mpr hx1
  unfold linearField nonlinearField
  apply mul_lt_mul_of_pos_left _ hy
  apply sub_lt_sub_left
  rw [div_mul_div_comm,div_mul_div_comm,div_lt_div_iff₀ (by positivity) (by positivity)]
  field_simp at h
  linarith only [mul_lt_mul_of_pos_right h hd]

/-- If the centre violates the limiting inequality, an entire punctured
neighbourhood of the centre violates the field comparison. -/
theorem reverse_near_centre (hk : 0 < k) (p : RAR.Star κ χ mf G c hp)
    (he : ray (kineticW κ χ (p.u 0)) (kineticSlope κ χ (p.u 0)) < ray k k) :
    ∀ᶠ s in atBot, s < Real.log p.R ∧
      linearField k (X G c p.m s) (Y κ χ mf G c hp p.u s) <
        deriv (Y κ χ mf G c hp p.u) s := by
  obtain ⟨hw,ha⟩ := centre_limits p
  have ht := p.branch.center.2
  have hc := (state_bounds p.branch.hκ p.branch.hχ p.branch.huc).2
  rw [ray,ray,div_lt_div_iff₀ hc hk] at he
  have hh := ((hw.const_add 1).const_mul k).mul ((hw.mul ht).const_add 1)
  have hg := (ha.mul_const (1+k)).mul ((ht.const_mul k).const_add 1)
  have hu := hh.eventually_lt hg (by linarith only [he])
  filter_upwards [hu,eventually_lt_atBot (Real.log p.R)] with s h hs
  have hf := p.branch.flow s hs
  refine ⟨hs, ?_⟩
  rw [hf.dy.deriv]
  exact reverse_field hk hf.ha hf.hx hf.hx1 hf.hy h

/-- Outside the interval, counterexamples occur on complete stars for
arbitrarily small κ, with χ and the physical scales fixed. -/
theorem outside_star (hk : 0 < k) (ho : k ∉ Icc (kMinus M) (kPlus M))
    (hχ : 0 ≤ χ) (hmf : 0 < mf) (hG : 0 < G) (hc : 0 < c) (hhp : 0 < hp)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ κ ∈ Ioo (0:ℝ) ε, ∃ p : RAR.Star κ χ mf G c hp, ∀ᶠ s in atBot, s < Real.log p.R ∧
      linearField k (X G c p.m s) (Y κ χ mf G c hp p.u s) <
        deriv (Y κ χ mf G c hp p.u) s := by
  have hM : M < ray k k := lt_of_not_ge (fun h => ho ((interval_iff hk M_bounds.1).mp h))
  obtain ⟨f,hf,ht⟩ := ray_limit hχ vStar_mem (w := (Q vStar-3)/3) (by ring)
  obtain ⟨b,hb,he⟩ := ((show ∀ᶠ b in 𝓝[>] (0:ℝ), b ∈ Ioo (0:ℝ) ε from
    Ioo_mem_nhdsGT hε).and (ht.eventually (gt_mem_nhds hM))).exists
  obtain ⟨p,hp⟩ := RAR.exists_star hb.1 hχ hmf hG hc hhp (hf b hb.1).1
  refine ⟨b,hb,p,reverse_near_centre hk p ?_⟩
  rwa [hp]

theorem star_comparison_iff (hk : 0 < k) (hχ : 0 ≤ χ)
    (hmf : 0 < mf) (hG : 0 < G) (hc : 0 < c) (hhp : 0 < hp) :
    (∀ κ : ℝ, 0 < κ → ∀ p : RAR.Star κ χ mf G c hp, ∀ s < Real.log p.R,
      deriv (Y κ χ mf G c hp p.u) s ≤ linearField k (X G c p.m s) (Y κ χ mf G c hp p.u s)) ↔
      k ∈ Icc (kMinus M) (kPlus M) := by
  refine ⟨?_,fun h _ _ p _ hs => (star_strict h p hs).le⟩
  intro h
  by_contra hn
  obtain ⟨b,hb,p,ht⟩ := outside_star hk hn hχ hmf hG hc hhp zero_lt_one
  obtain ⟨s,hs,hh⟩ := ht.exists
  exact hh.not_ge (h b hb.1 p s hs)

end KineticCMP.Sharp
