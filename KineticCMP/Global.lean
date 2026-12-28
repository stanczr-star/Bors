import KineticCMP.Maximal
import KineticCMP.CentralData

/-!
# Corollary 1.3. Global existence, uniqueness and finite first vacuum

A star has a positive matter interval and a vacuum exterior. The cutoff is
set to zero in vacuum and the mass is held constant. Values to the left of
zero merely fix representatives of functions on the nonnegative half-line.
The separate theorem vacuum_unique does not need these conventions.
-/

noncomputable section
namespace KineticCMP.RAR
open Set Filter RARTOV
open RARTOV.AppendixB hiding enthalpy
open scoped Topology

/-- A global static cutoff star. The two exterior profiles record the physical
mass and the nonnegative cutoff, not a continuation of the fluid ODE in vacuum. -/
@[ext] structure Star (κ χ mf G c hp : ℝ) where
  R : ℝ
  m : ℝ → ℝ
  u : ℝ → ℝ
  branch : Branch κ χ mf G c hp R m u
  vacuum : Vacuum R m u
  left : ∀ r : ℝ, r ≤ 0 → m r = 0 ∧ u r = u 0
  exterior : ∀ r : ℝ, R ≤ r → m r = m R ∧ u r = 0

variable {κ χ mf G c hp uc ρ H R : ℝ} {m u : ℝ → ℝ}

private def finish (f : ℝ → ℝ) (R v t : ℝ) : ℝ := if t < R then f t else v

private theorem finish_at {f : ℝ → ℝ} {v r : ℝ} (hr : r < R) :
    finish f R v =ᶠ[𝓝 r] f := by
  filter_upwards [Iio_mem_nhds hr] with t ht
  simp [finish,show t < R from ht]

private theorem finish_cont {f : ℝ → ℝ} {v : ℝ} (h : Tendsto f (𝓝[<] R) (𝓝 v)) :
    ContinuousAt (finish f R v) R := by
  change Tendsto (finish f R v) (𝓝 R) (𝓝 (finish f R v R))
  rw [show finish f R v R = v by simp [finish], ← nhdsLT_sup_nhdsGE R]
  apply Tendsto.sup
  · apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [finish,show t < R from ht]
  · apply (tendsto_const_nhds (x := v)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [finish,not_lt.mpr (show R ≤ t from ht)]

/-- Complete the maximal branch with its vacuum limit. -/
theorem exists_star (hκ : 0 < κ) (hχ : 0 ≤ χ) (hmf : 0 < mf)
    (hG : 0 < G) (hc : 0 < c) (hhp : 0 < hp) (huc : uc ∈ kineticDomain κ) :
    ∃ a : Star κ χ mf G c hp, a.u 0 = uc := by
  have hn : (radii κ χ mf G c hp uc).Nonempty :=
    exists_regular_branch hκ hχ hmf hG hc hhp huc
  obtain ⟨R,m,u,he,p,hl,hmax⟩ := finite_maximal hn
  obtain ⟨M,_,hm,hu⟩ := maximal_vacuum_limit p (by rw [he]; exact hmax)
  let n := finish m R M
  let v := finish u R 0
  have h0 : v 0 = uc := (finish_at (f := u) (v := 0) p.hR).eq_of_nhds.trans he
  have q : Branch κ χ mf G c hp R n v := by
    refine p.transfer ?_ ?_ (p.hm.congr (finish_at p.hR).symm)
      (p.hu0.congr (finish_at p.hR).symm)
    · exact fun _ ht => (finish_at ht.2).eq_of_nhds
    · exact fun _ ht => (finish_at ht.2).eq_of_nhds
  have hv : Vacuum R n v := ⟨finish_cont hm, finish_cont hu, by simp [v,finish]⟩
  have left : ∀ r : ℝ, r ≤ 0 → n r = 0 ∧ v r = v 0 := by
    intro r hr
    rw [h0]
    simpa [n,v,finish,hr.trans_lt p.hR] using hl r hr
  have right : ∀ r : ℝ, R ≤ r → n r = n R ∧ v r = 0 := by
    intro r hr
    simp [n,v,finish,not_lt.mpr hr]
  exact ⟨⟨R,n,v,q,hv,left,right⟩,h0⟩

namespace Star

/-- Every solution of the same regular IVP agrees with this star until
its own endpoint, and cannot stay in matter beyond this star's radius. -/
theorem contains (a : Star κ χ mf G c hp) (q : Branch κ χ mf G c hp R m u)
    (he : u 0 = a.u 0) : R ≤ a.R ∧ EqOn m a.m (Ico 0 R) ∧ EqOn u a.u (Ico 0 R) := by
  have hr := radius_maximal a.branch a.vacuum q he.symm
  exact ⟨hr,fun _ ht => (overlap q a.branch he ht.1 ht.2 (ht.2.trans_le hr)).1,
    fun _ ht => (overlap q a.branch he ht.1 ht.2 (ht.2.trans_le hr)).2⟩

theorem unique (a b : Star κ χ mf G c hp) (he : a.u 0 = b.u 0) : a = b := by
  obtain ⟨hR,hm,hu⟩ := vacuum_unique a.branch a.vacuum b.branch b.vacuum he
  have hM : a.m a.R = b.m b.R := by
    rw [← hR]
    exact hm ⟨a.branch.hR.le,le_rfl⟩
  have same (r : ℝ) : a.m r = b.m r ∧ a.u r = b.u r := by
    rcases le_or_gt r 0 with h | h
    · rw [(a.left r h).1,(b.left r h).1,(a.left r h).2,(b.left r h).2,he]
      exact ⟨rfl,rfl⟩
    rcases le_or_gt r a.R with k | k
    · exact ⟨hm ⟨h.le,k⟩,hu ⟨h.le,k⟩⟩
    have kb : b.R ≤ r := hR ▸ k.le
    rw [(a.exterior r k.le).1,(b.exterior r kb).1,(a.exterior r k.le).2,
      (b.exterior r kb).2,hM]
    exact ⟨rfl,rfl⟩
  exact Star.ext hR (funext fun r => (same r).1) (funext fun r => (same r).2)

theorem first_zero (a : Star κ χ mf G c hp) {r : ℝ} (hr : 0 ≤ r) :
    a.u r = 0 ↔ a.R ≤ r := by
  refine ⟨fun hz => ?_,fun h => (a.exterior r h).2⟩
  by_contra! h
  rcases eq_or_lt_of_le hr with he | he
  · subst r; exact a.branch.huc.1.ne' hz
  exact (a.branch.hu r ⟨he,h⟩).1.ne' hz

theorem first_vacuum (a : Star κ χ mf G c hp) :
    IsLeast {r : ℝ | 0 ≤ r ∧ a.u r = 0} a.R :=
  ⟨⟨a.branch.hR.le,a.vacuum.hz⟩,fun _ h => (a.first_zero h.1).mp h.2⟩

theorem mass_pos (a : Star κ χ mf G c hp) : 0 < a.m a.R :=
  a.branch.mass_pos a.R ⟨a.branch.hR,le_rfl⟩ a.vacuum.hm

theorem radius_bound (a : Star κ χ mf G c hp) : 4*G*a.m a.R/c^2 < a.R :=
  a.branch.radius a.vacuum

theorem compactness (a : Star κ χ mf G c hp) (r : ℝ) (hr : 0 < r) :
    2*G*a.m r/(r*c^2) < 1/2 := by
  rcases lt_or_ge r a.R with ht | ht
  · exact (a.branch.radial_bounds r ⟨hr,ht⟩).half
  rw [(a.exterior r ht).1]
  linarith only [exterior_gap a.branch.hc a.branch.hR a.radius_bound ht]

end Star

/-- Global well-posedness for any admissible central cutoff. -/
theorem global_cutoff (hκ : 0 < κ) (hχ : 0 ≤ χ) (hmf : 0 < mf)
    (hG : 0 < G) (hc : 0 < c) (hhp : 0 < hp) (huc : uc ∈ kineticDomain κ) :
    ∃! a : Star κ χ mf G c hp, a.u 0 = uc := by
  obtain ⟨a,ha⟩ := exists_star hκ hχ hmf hG hc hhp huc
  exact ⟨a,ha,fun b hb => b.unique a (hb.trans ha.symm)⟩

/-- Corollary 1.3 with the central density as datum. No trajectory, radius,
continuation hypothesis or vacuum limit is supplied by the caller. -/
theorem global_density (hκ : 0 < κ) (hχ : 0 ≤ χ) (hmf : 0 < mf)
    (hG : 0 < G) (hc : 0 < c) (hhp : 0 < hp) (hρ : 0 < ρ) :
    ∃! a : Star κ χ mf G c hp, densityEnergy κ χ (a.u 0) mf c hp = ρ := by
  obtain ⟨uc,⟨hd,hval⟩,huniq⟩ := density_param hκ hχ hmf hc hhp hρ
  obtain ⟨a,ha,hunique⟩ := global_cutoff hκ hχ hmf hG hc hhp hd
  refine ⟨a,by simpa only [ha] using hval,?_⟩
  exact fun b hb => hunique b (huniq _ ⟨b.branch.huc,hb⟩)

/-- Equivalent formulation for every positive finite central enthalpy. -/
theorem global_enthalpy (hκ : 0 < κ) (hχ : 0 ≤ χ) (hmf : 0 < mf)
    (hG : 0 < G) (hc : 0 < c) (hhp : 0 < hp) (hH : 0 < H) :
    ∃! a : Star κ χ mf G c hp, enthalpy κ (a.u 0) = H := by
  obtain ⟨uc,⟨hd,hval⟩,huniq⟩ := enthalpy_param hκ hH
  obtain ⟨a,ha,hunique⟩ := global_cutoff hκ hχ hmf hG hc hhp hd
  refine ⟨a,by simpa only [ha] using hval,?_⟩
  exact fun b hb => hunique b (huniq _ ⟨b.branch.huc,hb⟩)

end KineticCMP.RAR
