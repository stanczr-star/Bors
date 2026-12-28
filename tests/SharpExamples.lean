import KineticCMP

/-!
Applications of the extremal theorems. All examples start from parameters
or a physical star. No extremal, minimizer or approximation hypotheses
are supplied by the caller.
-/
open KineticCMP.Sharp Set Filter RARTOV.AppendixB
open RARTOV (linearField nonlinearField)
open RARTOV.PhysicalBridge
open scoped Topology

variable {κ χ u w k mf G c hp : ℝ}

-- The full chain of strict bounds on the physical slope.
example (hκ : 0 < κ) (hχ : 0 ≤ χ) (hu : u ∈ kineticDomain κ) :
    let a := kineticSlope κ χ u
    let r := kineticW κ χ u
    r < a ∧ a < V (3+3*r)/3 ∧ V (3+3*r)/3 < 3*r*(1+r)/(1+9*r) :=
  sharp_slope hκ hχ hu

-- Prescribing χ as well as w leaves the supremum unchanged.
example (hχ : 0 ≤ χ) (hw : w ∈ Ioo (0:ℝ) (1/3)) :
    IsLUB (slopesAt χ w) (V (3+3*w)/3) := slope_lub_fixed hχ hw

-- Supremum and strict nonattainment over the full cutoff family.
example (hw : w ∈ Ioo (0:ℝ) (1/3)) :
    sSup (slopes w) = V (3+3*w)/3 ∧ V (3+3*w)/3 ∉ slopes w := by
  obtain ⟨u,hu,_⟩ := kineticW_param zero_lt_one (le_refl 0) hw
  exact ⟨(slope_supremum hw).1.csSup_eq
    ⟨_,0,le_refl 0,1,u,zero_lt_one,hu.1,hu.2,rfl⟩,(slope_supremum hw).2⟩

-- The enthalpy is allowed to vary, but w must be exact for every κ.
example (hχ : 0 ≤ χ) (hw : w ∈ Ioo (0:ℝ) (1/3)) :
    ∃ H : ℝ → ℝ, (∀ κ : ℝ, 0 < κ → 0 < H κ ∧
      kineticW κ χ (RARTOV.AppendixC.uOfH κ (H κ)) = w) ∧
      Tendsto (fun κ => kineticSlope κ χ (RARTOV.AppendixC.uOfH κ (H κ)))
        (𝓝[>] (0:ℝ)) (𝓝 (V (3+3*w)/3)) :=
  fixed_ratio_enthalpy hχ hw

-- The minimum is over (0,1], not a finite grid.
example : ∃! v : ℝ, v ∈ Ioc (0:ℝ) 1 ∧ ∀ z ∈ Ioc (0:ℝ) 1, L v/v ≤ L z/z :=
  unique_minimizer

-- Complete characterization of admissible positive linear laws.
example (hk : 0 < k) : Dominates k ↔ kMinus M ≤ k ∧ k ≤ kPlus M :=
  uniform_comparison_iff hk

-- Strict comparison at either endpoint, including the ray y = 3x.
example (hκ : 0 < κ) (hχ : 0 ≤ χ) (hu : u ∈ kineticDomain κ)
    (hk : k = kMinus M ∨ k = kPlus M) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    nonlinearField (kineticW κ χ u) (kineticSlope κ χ u) x (3*x) <
      linearField k x (3*x) := by
  have hm := endpoint_order.2.1.le
  have hi : k ∈ Icc (kMinus M) (kPlus M) := by
    rcases hk with rfl|rfl
    · exact left_mem_Icc.mpr hm
    · exact right_mem_Icc.mpr hm
  exact comparison_strict hi hκ hχ hu hx ⟨mul_pos (by norm_num) hx.1,le_rfl⟩

-- Two rational laws and certified intervals for the exact endpoints.
example : Dominates (2/5) ∧ ¬ Dominates (1/3) :=
  ⟨two_fifths, fun h => third_fails (le_refl 0) (h 0 le_rfl)⟩

example : 31/4 < M ∧ M < 3877/500 ∧ kMinus M ∈ Ioo (0.38457:ℝ) 0.38565 ∧
    kPlus M ∈ Ioo (0.86435:ℝ) 0.86676 := ⟨M_enclosure.1,M_enclosure.2,k_enclosure⟩

-- The physical y derivative is strictly dominated for k = 2/5.
example (p : KineticCMP.RAR.Star κ χ mf G c hp) {s : ℝ} (hs : s < Real.log p.R) :
    deriv (Y κ χ mf G c hp p.u) s <
      linearField (2/5) (X G c p.m s) (Y κ χ mf G c hp p.u s) :=
  star_strict ((uniform_comparison_iff (by norm_num)).mp two_fifths) p hs

-- In contrast, k = 1/3 fails on genuine global stars, even with κ < ε.
example (hχ : 0 ≤ χ) (hmf : 0 < mf) (hG : 0 < G) (hc : 0 < c) (hhp : 0 < hp)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ κ ∈ Ioo (0:ℝ) ε, ∃ p : KineticCMP.RAR.Star κ χ mf G c hp, ∀ᶠ s in atBot,
      s < Real.log p.R ∧ linearField (1/3) (X G c p.m s) (Y κ χ mf G c hp p.u s) <
        deriv (Y κ χ mf G c hp p.u) s :=
  outside_star (by norm_num) (fun h => endpoint_order.1.not_ge h.1) hχ hmf hG hc hhp hε
