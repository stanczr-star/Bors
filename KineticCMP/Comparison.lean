import KineticCMP.Extremal
import KineticCMP.Linear

/-!
# Uniform comparison with linear equations of state (Theorem 4.2)

The constant M comes from the unique minimum of L(v)/v. The upper ray
y = 3x gives the exact infimum over actual RAR states, even for one fixed
finite χ. All admissible laws give strict comparison for finite states.
For every law outside the interval there are counterexamples on open rays.
-/
noncomputable section
open RARTOV.AppendixB Filter Set
open RARTOV (nonlinearField linearField)
open scoped Topology
namespace KineticCMP.Sharp

/-- Unique squared speed minimizing the comparison quotient. -/
def vStar : ℝ := exact_minimum.choose

/-- The constant in (4.6), defined without a decimal approximation. -/
def M : ℝ := L vStar / vStar

theorem vStar_mem : vStar ∈ Ioo (0:ℝ) 1 := exact_minimum.choose_spec.1

theorem min_strict {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1) (hne : v ≠ vStar) :
    M < L v/v := exact_minimum.choose_spec.2.2 v hv hne

theorem min_le {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1) : M ≤ L v/v := by
  by_cases h : v = vStar
  · subst v; exact le_rfl
  · exact (min_strict hv h).le

theorem unique_minimizer :
    ∃! v : ℝ, v ∈ Ioc (0:ℝ) 1 ∧ ∀ z ∈ Ioc (0:ℝ) 1, L v/v ≤ L z/z := by
  have hh : vStar ∈ Ioc (0:ℝ) 1 := ⟨vStar_mem.1,vStar_mem.2.le⟩
  refine ⟨vStar, ⟨hh,fun _ hz => min_le hz⟩, ?_⟩
  intro v hv
  by_contra hn
  exact (min_strict hv.1 hn).not_ge (hv.2 vStar hh)

theorem M_bounds : 4+2*Real.sqrt 3 < M ∧ M < 8 :=
  ⟨L_lower vStar_mem,exact_minimum.choose_spec.2.1⟩

theorem endpoint_order : 1/3 < kMinus M ∧ kMinus M < kPlus M ∧ kPlus M < 1 :=
  endpoints M_bounds.1 M_bounds.2

/-- Coefficient on the ray t = 3. -/
def ray (w a : ℝ) : ℝ := (1+w)*(1+3*w)/a

theorem ray_ball {v w : ℝ} (he : Q v = 3+3*w) :
    ray w (v/3) = L v / v := by
  unfold L ray
  rw [he]
  ring

variable {κ χ u k w v : ℝ}

/-- The sharp bound forces strict separation from the limiting value. -/
theorem ray_strict (hκ : 0 < κ) (hχ : 0 ≤ χ) (hu : u ∈ kineticDomain κ) :
    M < ray (kineticW κ χ u) (kineticSlope κ χ u) := by
  obtain ⟨hw,ha⟩ := state_bounds hκ hχ hu
  obtain ⟨hv,he⟩ := ball_for_ratio hw
  have hw0 := hw.1
  refine lt_of_le_of_lt (min_le (show V (3+3*kineticW κ χ u) ∈ Ioc (0:ℝ) 1
    from ⟨hv.1,hv.2.le⟩)) ?_
  rw [← ray_ball he]
  exact div_lt_div_of_pos_left (by positivity) ha (sharp_slope hκ hχ hu).2.1

/-- The limiting value at a prescribed pressure ratio is approached
by actual kinetic solutions with exactly that ratio. -/
theorem ray_limit (hχ : 0 ≤ χ) (hv : v ∈ Ioo (0:ℝ) 1) (he : Q v = 3+3*w) :
    ∃ f : ℝ → ℝ, (∀ κ : ℝ, 0 < κ → f κ ∈ kineticDomain κ ∧ kineticW κ χ (f κ) = w) ∧
      Tendsto (fun κ => ray (kineticW κ χ (f κ)) (kineticSlope κ χ (f κ)))
        (𝓝[>] (0:ℝ)) (𝓝 (L v/v)) := by
  obtain ⟨f,hf,ht⟩ := cold_family hχ hv he
  refine ⟨f,hf,?_⟩
  rw [← ray_ball he]
  have hv0 := hv.1
  have ht' : Tendsto (fun κ => ray w (kineticSlope κ χ (f κ))) (𝓝[>] (0:ℝ))
      (𝓝 (ray w (v/3))) := tendsto_const_nhds.div ht (by positivity)
  apply ht'.congr'
  filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
  rw [(hf z hz).2]

def rayValues (χ : ℝ) : Set ℝ :=
  {b | ∃ κ u : ℝ, 0 < κ ∧ u ∈ kineticDomain κ ∧
    ray (kineticW κ χ u) (kineticSlope κ χ u) = b}

/-- Exact infimum at every fixed finite χ, without assuming the
existence of a minimizing RAR state. -/
theorem ray_infimum (hχ : 0 ≤ χ) : IsGLB (rayValues χ) M ∧ M ∉ rayValues χ := by
  have hs : ∀ b ∈ rayValues χ, M < b := by
    rintro b ⟨c,z,hc,hz,rfl⟩
    exact ray_strict hc hχ hz
  refine ⟨⟨fun b hb => (hs b hb).le, ?_⟩,fun h => (hs _ h).false⟩
  intro b hb
  obtain ⟨f,hf,ht⟩ := ray_limit hχ vStar_mem (w := (Q vStar - 3)/3) (by ring)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
  exact hb ⟨c,f c,hc,(hf c hc).1,rfl⟩

/-- At fixed χ, all microscopic parameters κ, positive enthalpies
(represented by physical cutoffs) and rays 0 < y/x ≤ 3 are tested. -/
def DominatesAt (χ k : ℝ) : Prop :=
  ∀ κ u : ℝ, 0 < κ → u ∈ kineticDomain κ →
    ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioc (0:ℝ) (3*x),
      nonlinearField (kineticW κ χ u) (kineticSlope κ χ u) x y ≤ linearField k x y

def Dominates (k : ℝ) : Prop := ∀ χ : ℝ, 0 ≤ χ → DominatesAt χ k

/-- Strict comparison on the closed interval of laws, including the two endpoints. -/
theorem comparison_strict (hk : k ∈ Icc (kMinus M) (kPlus M))
    (hκ : 0 < κ) (hχ : 0 ≤ χ) (hu : u ∈ kineticDomain κ) {x y : ℝ}
    (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioc (0:ℝ) (3*x)) :
    nonlinearField (kineticW κ χ u) (kineticSlope κ χ u) x y < linearField k x y := by
  have hk1 := endpoint_order.1.trans_le hk.1
  have hk0 : 0 < k := by linarith
  obtain ⟨hw,ha⟩ := state_bounds hκ hχ hu
  exact strict_field hk0 hw.1 ha (hw.2.trans hk1).le hx hy
    (((interval_iff hk0 M_bounds.1).mpr hk).trans_lt (ray_strict hκ hχ hu))

/-- The complete interval remains necessary when χ is held fixed. -/
theorem comparison_fixed_iff (hk : 0 < k) (hχ : 0 ≤ χ) :
    DominatesAt χ k ↔ k ∈ Icc (kMinus M) (kPlus M) := by
  constructor
  · intro h
    apply (interval_iff hk M_bounds.1).mp
    apply (ray_infimum hχ).1.2
    rintro b ⟨c,z,hc,hz,rfl⟩
    exact test_field hk (state_bounds hc hχ hz).2 (h c z hc hz (1/2) (by norm_num)
      (3/2) (by norm_num))
  · intro hi c z hc hz x hx y hy
    exact (comparison_strict hi hc hχ hz hx hy).le

/-- Theorem 4.2 for the original vertical field definitions. -/
theorem uniform_comparison_iff (hk : 0 < k) :
    Dominates k ↔ k ∈ Icc (kMinus M) (kPlus M) :=
  ⟨fun h => (comparison_fixed_iff hk (le_refl 0)).mp (h 0 le_rfl),
    fun h _ hχ => (comparison_fixed_iff hk hχ).mpr h⟩

/-- Equivalent formulation quantifying explicitly over every H > 0. -/
theorem comparison_enthalpy_iff (hk : 0 < k) :
    (∀ κ χ H : ℝ, 0 < κ → 0 ≤ χ → 0 < H →
      ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioc (0:ℝ) (3*x),
      nonlinearField (kineticW κ χ (RARTOV.AppendixC.uOfH κ H))
        (kineticSlope κ χ (RARTOV.AppendixC.uOfH κ H)) x y ≤ linearField k x y)
      ↔ k ∈ Icc (kMinus M) (kPlus M) := by
  rw [← uniform_comparison_iff hk]
  constructor
  · intro h c hc b z hb hz
    have H := h b c (RAR.enthalpy b z) hb hc (RAR.enthalpy_pos hb hz)
    rwa [RAR.cutoff_inv hb hz] at H
  · intro h b c H hb hc hh
    exact h c hc b _ hb (RARTOV.AppendixC.uOfH_physical b H hb hh)

/-- Failure outside the exact interval on an interior ray. One may
prescribe χ and force κ to be arbitrarily small. -/
theorem outside_fails (hk : 0 < k) (ho : k ∉ Icc (kMinus M) (kPlus M))
    (hχ : 0 ≤ χ) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ u y : ℝ, κ ∈ Ioo (0:ℝ) ε ∧ u ∈ kineticDomain κ ∧ y ∈ Ioo (0:ℝ) (3/2) ∧
      linearField k (1/2) y < nonlinearField (kineticW κ χ u) (kineticSlope κ χ u) (1/2) y := by
  have hM : M < ray k k := lt_of_not_ge (fun h => ho ((interval_iff hk M_bounds.1).mp h))
  obtain ⟨f,hf,ht⟩ := ray_limit hχ vStar_mem (w := (Q vStar-3)/3) (by ring)
  obtain ⟨c,hc,he⟩ := ((show ∀ᶠ c in 𝓝[>] (0:ℝ), c ∈ Ioo (0:ℝ) ε from
    Ioo_mem_nhdsGT hε).and (ht.eventually (gt_mem_nhds hM))).exists
  have hu := (hf c hc.1).1
  let F := nonlinearField (kineticW c χ (f c)) (kineticSlope c χ (f c)) (1/2)
  have hlt : linearField k (1/2) (3/2) < F (3/2) := by
    exact lt_of_not_ge (fun h => he.not_ge (test_field hk (state_bounds hc.1 hχ hu).2 h))
  have hl : Continuous (linearField k (1/2)) := by unfold linearField; fun_prop
  have hr : Continuous F := by unfold F nonlinearField; fun_prop
  have hnear : ∀ᶠ y in 𝓝[<] (3/2:ℝ), linearField k (1/2) y < F y :=
    (hl.continuousWithinAt.tendsto.eventually_lt hr.continuousWithinAt.tendsto hlt)
  obtain ⟨y,hy,hy'⟩ := (hnear.and (show ∀ᶠ y in 𝓝[<] (3/2:ℝ), y ∈ Ioo (0:ℝ) (3/2)
    from Ioo_mem_nhdsLT (by norm_num))).exists
  exact ⟨c,f c,y,hc,hu,hy',hy⟩

theorem third_fails (hχ : 0 ≤ χ) : ¬ DominatesAt χ (1/3) :=
  fun h => endpoint_order.1.not_ge (((comparison_fixed_iff (by norm_num) hχ).mp h).1)

end KineticCMP.Sharp
