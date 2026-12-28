import KineticCMP.Mixture
import KineticCMP.BallGap
import KineticCMP.Cold
import KineticCMP.Enthalpy

/-!
# Sharp slope at a prescribed pressure ratio (Theorem 1.1)

All states below use the original kinetic moments. The same least upper
bound holds with χ fixed arbitrarily or allowed to vary. It is not
attained by a finite state. A family attaining the prescribed ratio
exactly is exhibited in the physical enthalpy coordinate.
-/
noncomputable section
open RARTOV.AppendixB Filter Set
open scoped Topology
namespace KineticCMP.Sharp

variable {κ χ u w v : ℝ}

/-- The inverse on [3,4]. Its values outside this interval are immaterial. -/
def V : ℝ → ℝ := Function.invFunOn Q (Icc 0 1)

theorem V_Q (hv : v ∈ Icc (0:ℝ) 1) : V (Q v) = v :=
  Q_strictMono.injOn.leftInvOn_invFunOn hv

theorem V_spec {p : ℝ} (hp : p ∈ Icc (3:ℝ) 4) :
    V p ∈ Icc (0:ℝ) 1 ∧ Q (V p) = p := by
  obtain ⟨v,hv,rfl⟩ : p ∈ Q '' Icc (0:ℝ) 1 :=
    intermediate_value_Icc zero_le_one Q_cont (by rwa [Q_zero, Q_one])
  rw [V_Q hv]
  exact ⟨hv, rfl⟩

theorem ball_for_ratio (hw : w ∈ Ioo (0:ℝ) (1/3)) :
    V (3+3*w) ∈ Ioo (0:ℝ) 1 ∧ Q (V (3+3*w)) = 3+3*w := by
  obtain ⟨z,hz,he⟩ := Q_surj (show 3 + 3*w ∈ Ioo (3:ℝ) 4 by
    constructor <;> linarith [hw.1,hw.2])
  rw [← he, V_Q (Ioo_subset_Icc_self hz)]
  exact ⟨hz,rfl⟩

theorem state_bounds (hκ : 0 < κ) (hχ : 0 ≤ χ) (hu : u ∈ kineticDomain κ) :
    kineticW κ χ u ∈ Ioo (0:ℝ) (1/3) ∧ 0 < kineticSlope κ χ u := by
  let m := kineticMoments κ χ u hκ hχ hu.1 hu.2
  exact ⟨⟨m.w_pos, m.w_lt_one_third⟩, m.a_pos⟩

/-- All three inequalities in (1.4) are strict at every finite physical state. -/
theorem sharp_slope (hκ : 0 < κ) (hχ : 0 ≤ χ) (hu : u ∈ kineticDomain κ) :
    let a := kineticSlope κ χ u
    let r := kineticW κ χ u
    r < a ∧ a < V (3+3*r)/3 ∧ V (3+3*r)/3 < 3*r*(1+r)/(1+9*r) := by
  obtain ⟨hv,hq⟩ := ball_for_ratio (state_bounds hκ hχ hu).1
  exact ⟨kineticW_lt_slope hκ hχ hu, slope_lt_ball hκ hχ hu hv hq, ball_lt_envelope hv hq⟩

/-- The derivative and pressure ratios can be read directly in physical units. -/
theorem sharp_EOS {mf c hp : ℝ} (hκ : 0 < κ) (hχ : 0 ≤ χ) (hu : u ∈ kineticDomain κ)
    (hmf : 0 < mf) (hc : 0 < c) (hhp : 0 < hp) :
    let r := pressureMass κ χ u mf c hp / densityEnergy κ χ u mf c hp
    let a := deriv (fun z => pressureMass κ χ z mf c hp) u /
      deriv (fun z => densityEnergy κ χ z mf c hp) u
    r < a ∧ a < V (3+3*r)/3 ∧ V (3+3*r)/3 < 3*r*(1+r)/(1+9*r) := by
  have hk := (kineticConstant_pos mf c hp hmf hc hhp).ne'
  dsimp only
  rw [EOS_w_ratio_eq_kineticMoments κ χ u mf c hp hκ hχ hu.1 hu.2 hk,
    EOS_derivative_ratio_eq_kineticMoments κ χ u mf c hp hκ hχ hu.1 hu.2 hk]
  exact sharp_slope hκ hχ hu

def slopesAt (χ w : ℝ) : Set ℝ :=
  {a | ∃ κ u : ℝ, 0 < κ ∧ u ∈ kineticDomain κ ∧ kineticW κ χ u = w ∧
    kineticSlope κ χ u = a}

def slopes (w : ℝ) : Set ℝ := {a | ∃ χ : ℝ, 0 ≤ χ ∧ a ∈ slopesAt χ w}

/-- Sharpness with the microscopic parameter χ held fixed. -/
theorem slope_lub_fixed (hχ : 0 ≤ χ) (hw : w ∈ Ioo (0:ℝ) (1/3)) :
    IsLUB (slopesAt χ w) (V (3+3*w)/3) := by
  obtain ⟨hv,hq⟩ := ball_for_ratio hw
  constructor
  · rintro a ⟨k,z,hk,hz,he,rfl⟩
    rw [← he]
    exact (sharp_slope hk hχ hz).2.1.le
  · intro b hb
    obtain ⟨f,hf,ht⟩ := cold_family hχ hv hq
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
    exact hb ⟨k,f k,hk,(hf k hk).1,(hf k hk).2,rfl⟩

/-- The supremum over all finite RAR states, together with nonattainment. -/
theorem slope_supremum (hw : w ∈ Ioo (0:ℝ) (1/3)) :
    IsLUB (slopes w) (V (3+3*w)/3) ∧ V (3+3*w)/3 ∉ slopes w := by
  have hlt : ∀ a ∈ slopes w, a < V (3+3*w)/3 := by
    rintro a ⟨c,hc,k,z,hk,hz,he,rfl⟩
    rw [← he]
    exact (sharp_slope hk hc hz).2.1
  refine ⟨⟨fun a ha => (hlt a ha).le, ?_⟩,fun h => (hlt _ h).false⟩
  intro b hb
  exact (slope_lub_fixed (le_refl 0) hw).2 (fun a ha => hb ⟨0,le_refl 0,ha⟩)

/-- The selected H is positive and realizes w exactly at each positive κ. -/
theorem fixed_ratio_enthalpy (hχ : 0 ≤ χ) (hw : w ∈ Ioo (0:ℝ) (1/3)) :
    ∃ H : ℝ → ℝ, (∀ κ : ℝ, 0 < κ → 0 < H κ ∧
      kineticW κ χ (RARTOV.AppendixC.uOfH κ (H κ)) = w) ∧
      Tendsto (fun κ => kineticSlope κ χ (RARTOV.AppendixC.uOfH κ (H κ)))
        (𝓝[>] (0:ℝ)) (𝓝 (V (3+3*w)/3)) := by
  obtain ⟨hv,hq⟩ := ball_for_ratio hw
  obtain ⟨f,hf,ht⟩ := cold_family hχ hv hq
  refine ⟨fun k => RAR.enthalpy k (f k), ?_, ht.congr' ?_⟩
  · intro k hk
    obtain ⟨hdom,he⟩ := hf k hk
    exact ⟨RAR.enthalpy_pos hk hdom, by rw [RAR.cutoff_inv hk hdom, he]⟩
  · filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
    rw [RAR.cutoff_inv hk (hf k hk).1]

end KineticCMP.Sharp
