import KineticCMP.Radial

/-!
# Uniqueness at the regular centre

On a common short interval each regular solution satisfies the same
rescaled Picard equation. We recover the integral equations from the
differential equations using only continuity at zero. In particular no
derivative at the singular endpoint is part of the uniqueness hypothesis.
-/

noncomputable section
namespace KineticCMP.RAR
open Set Filter RARTOV RARTOV.AppendixB RARTOV.PhysicalBridge
open scoped Topology
set_option maxHeartbeats 1500000

variable {κ χ mf G c hp R S : ℝ} {m u n v : ℝ → ℝ}

private theorem same_primitive {f g : ℝ → ℝ} (hf : ContinuousOn f CenterInterval)
    (hg : ContinuousOn g CenterInterval) (h0 : f 0 = g 0)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ d, HasDerivAt f d t ∧ HasDerivAt g d t) :
    EqOn f g CenterInterval := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with h | h
  · exact h ▸ h0
  have hc : ContinuousOn (fun t => f t - g t) (Icc 0 x) :=
    (hf.sub hg).mono (Icc_subset_Icc le_rfl hx.2)
  have hz : ∀ t ∈ Ioo 0 x, HasDerivAt (fun z => f z - g z) 0 t := by
    intro t ht
    obtain ⟨d,hf',hg'⟩ := hd t ⟨ht.1,ht.2.trans_le hx.2⟩
    rw [← sub_self d]
    exact hf'.sub hg'
  obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) h hc hz
  simpa [h0, h.ne', sub_eq_zero, eq_comm] using he

private theorem scale_interior {b x : ℝ} (hb : 0 < b) (hbR : b < R)
    (hx : x ∈ Ioc (0 : ℝ) 1) : b*x ∈ Ioo 0 R :=
  ⟨mul_pos hb hx.1, (mul_le_of_le_one_right hb.le hx.2).trans_lt hbR⟩

private theorem scale_continuous {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (hbR : b < R)
    (h0 : ContinuousAt f 0) (hf : ∀ r ∈ Ioo 0 R, ContinuousAt f r) :
    ContinuousOn (fun x => f (b*x)) CenterInterval := by
  intro x hx
  have hc : ContinuousAt f (b*x) := by
    rcases eq_or_lt_of_le hx.1 with h | h
    · rwa [← h, mul_zero]
    · exact hf _ (scale_interior hb hbR ⟨h,hx.2⟩)
  exact (hc.comp (continuousAt_const.mul continuousAt_id)).continuousWithinAt

/-- A scaled mass primitive, independent of the choice of branch. -/
private def picardMass (E : CenterEOS) (G c b : ℝ) (f : CenterCurve) (x : ℝ) : ℝ :=
  (c^2 / G * b^3) * ∫ t in (0 : ℝ)..x, t^2 * E.rho (centerExtend f t)

private theorem picardMass_average (E : CenterEOS) (G c b : ℝ) (f : CenterCurve) (x : ℝ) :
    picardMass E G c b f x = c^2 / G * (b*x)^3 * centerAverage E f x := by
  have hi := intervalIntegral.smul_integral_comp_mul_left
    (fun t : ℝ => t^2 * E.rho (centerExtend f t)) (a := (0 : ℝ)) (b := 1) x
  simp only [smul_eq_mul, mul_zero, mul_one] at hi
  rw [picardMass, ← hi]
  have he : (fun t : ℝ => (x*t)^2 * E.rho (centerExtend f (x*t))) =
      (fun t : ℝ => x^2 * (t^2 * E.rho (centerExtend f (x*t)))) := by
    funext t
    ring
  rw [he, intervalIntegral.integral_const_mul]
  unfold centerAverage
  ring

private theorem Branch.picard_mass (p : Branch κ χ mf G c hp R m u)
    {b : ℝ} (hb : 0 < b) (hbR : b < R) (E : CenterEOS) (f : CenterCurve)
    (ha : ∀ x ∈ CenterInterval,
      E.values (centerExtend f x) = scaledKineticValues κ χ mf G c hp (u (b*x))) :
    EqOn (fun x => m (b*x)) (picardMass E G c b f) CenterInterval := by
  have hc : Continuous (fun t : ℝ => t^2 * E.rho (centerExtend f t)) :=
    (continuous_id.pow 2).mul (E.rho_continuous.comp (continuous_centerExtend f))
  apply same_primitive (scale_continuous hb hbR p.hm (fun r hr => (p.dm r hr).continuousAt))
  · exact (continuous_const.mul
      (intervalIntegral.continuous_primitive (fun a z => hc.intervalIntegrable a z) 0)).continuousOn
  · simp [picardMass, p.hm0]
  intro x hx
  have h := (p.dm _ (scale_interior hb hbR ⟨hx.1,hx.2.le⟩)).comp x
    ((hasDerivAt_id x).const_mul b)
  refine ⟨_,h,?_⟩
  have hi := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he := congrArg Prod.fst (ha x ⟨hx.1.le, hx.2.le⟩)
  change E.rho (centerExtend f x) =
    4 * Real.pi * G / c^2 * densityEnergy κ χ (u (b*x)) mf c hp at he
  convert hi.const_mul (c^2 / G * b^3) using 1 <;> try rfl
  rw [he]
  field_simp [p.hG.ne', p.hc.ne']

private theorem Branch.picard_solution (p : Branch κ χ mf G c hp R m u)
    {b uc : ℝ} (hb : 0 < b) (hbR : b < R) (huc : u 0 = uc) (E : CenterEOS)
    (ha : ∀ x ∈ CenterInterval,
      E.values (u (b*x)) = scaledKineticValues κ χ mf G c hp (u (b*x))) :
    ∃ f : CenterCurve, EqOn (fun x => u (b*x)) (centerExtend f) CenterInterval ∧
      EqOn (fun x => m (b*x)) (picardMass E G c b f) CenterInterval ∧
      centerPicard E (b^2) uc f = f := by
  have hc := scale_continuous hb hbR p.hu0 (fun r hr => (p.du r hr).continuousAt)
  let f : CenterCurve := ⟨_,hc.domRestrict⟩
  have hf : EqOn (fun x => u (b*x)) (centerExtend f) CenterInterval :=
    fun x hx => (centerExtend_of_mem f x hx).symm
  have he : ∀ x ∈ CenterInterval,
      E.values (centerExtend f x) = scaledKineticValues κ χ mf G c hp (u (b*x)) := by
    intro x hx
    rw [← hf hx]
    exact ha x hx
  have hm := p.picard_mass hb hbR E f he
  refine ⟨f, hf, hm, ?_⟩
  suffices hh : EqOn (fun x => u (b*x)) (centerPrimitive E (b^2) uc f) CenterInterval by
    exact ContinuousMap.ext fun x => (hh x.2).symm
  apply same_primitive hc (continuous_centerPrimitive _ _ _ _).continuousOn
  · rw [mul_zero, centerPrimitive_at_zero, huc]
  intro x hx
  have hr := scale_interior hb hbR ⟨hx.1,hx.2.le⟩
  have hi : x ∈ CenterInterval := ⟨hx.1.le, hx.2.le⟩
  have h := (p.du _ hr).comp x ((hasDerivAt_id x).const_mul b)
  refine ⟨_,h,?_⟩
  have hmass : m (b*x) = c^2 / G * (b*x)^3 * centerAverage E f x :=
    (hm hi).trans (picardMass_average _ _ _ _ _ _)
  have hcpt : 2 * b^2 * x^2 * centerAverage E f x =
      compactnessRatio G c (b*x) (m (b*x)) := by
    rw [hmass, compactnessRatio]
    field_simp [p.hG.ne', p.hc.ne', hb.ne', hx.1.ne']
  have hden : centerDenominator E (b^2) f x =
      1 - compactnessRatio G c (b*x) (m (b*x)) := by
    rw [centerDenominator, hcpt, max_eq_right]
    linarith [(p.radial_bounds _ hr).half]
  have hP := congrArg (fun z : TOVState => z.2.1) (he x hi)
  have hβ := congrArg (fun z : TOVState => z.2.2) (he x hi)
  change E.press (centerExtend f x) =
    4 * Real.pi * G / c^2 * pressureMass κ χ (u (b*x)) mf c hp at hP
  change E.invBeta (centerExtend f x) = (1 - κ * u (b*x)) / κ at hβ
  convert hasDerivAt_centerPrimitive E (b^2) uc f x using 1
  rw [centerKernel, hP, hβ, hden, beta]
  have hd := (sub_pos.mpr (p.margin _ hr)).ne'
  generalize 1 - compactnessRatio G c (b*x) (m (b*x)) = D at hd ⊢
  rw [hmass]
  field_simp [p.hκ.ne', p.hG.ne', p.hc.ne', hb.ne', hx.1.ne', (p.hu _ hr).2.ne', hd]

private theorem near_center {d : ℝ} (hd : 0 < d) (hu : ContinuousAt u 0) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ x ∈ CenterInterval, u (b*x) ∈ Icc (u 0 - d) (u 0 + d) := by
  obtain ⟨δ,hδ,he⟩ := Metric.continuousAt_iff.mp hu d hd
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds hδ).filter_mono nhdsWithin_le_nhds]
    with b hb hbδ
  intro x hx
  have h : dist (b*x) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (le_of_lt hb) hx.1)]
    exact (mul_le_of_le_one_right (le_of_lt hb) hx.2).trans_lt hbδ
  have h' := he h
  rw [Real.dist_eq, abs_lt] at h'
  exact ⟨by linarith [h'.1], by linarith [h'.2]⟩

/-- Two regular radial solutions with the same central cutoff agree on some
common right neighbourhood of the centre, even if their outer radii differ. -/
theorem center_unique (p : Branch κ χ mf G c hp R m u) (q : Branch κ χ mf G c hp S n v)
    (he : u 0 = v 0) : ∀ᶠ r in 𝓝[>] (0:ℝ), m r = n r ∧ u r = v r := by
  obtain ⟨E,d,hd,_,hag⟩ := exists_centerEOS κ χ mf G c hp (u 0) p.hκ p.hχ p.huc
  have hv := near_center hd q.hu0
  rw [← he] at hv
  have hs : ∀ᶠ b in 𝓝[>] (0:ℝ), b^2 < 1 ∧ b^2 * centerKernelLip E < 1 := by
    have hc : ContinuousAt (fun b : ℝ => b^2) 0 := continuousAt_id.pow 2
    exact ((hc.eventually (gt_mem_nhds (by norm_num : (0:ℝ)^2 < 1))).and
      ((hc.mul continuousAt_const).eventually
        (gt_mem_nhds (by norm_num : (0:ℝ)^2 * centerKernelLip E < 1)))).filter_mono
          nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hs, near_center hd p.hu0, hv,
    (gt_mem_nhds p.hR).filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds q.hR).filter_mono nhdsWithin_le_nhds] with b hb hsmall hu' hv' hR hS
  obtain ⟨f,hfu,hfm,hf⟩ := p.picard_solution hb hR rfl E (fun x hx => hag _ (hu' x hx))
  obtain ⟨g,hgv,hgn,hg⟩ := q.picard_solution hb hS he.symm E (fun x hx => hag _ (hv' x hx))
  have hlip := centerPicard_lip E (b^2) (u 0) (sq_nonneg b) hsmall.1.le f g
  rw [hf,hg] at hlip
  have hfg : f = g := by
    by_contra hne
    exact (not_lt.mpr hlip) (mul_lt_of_lt_one_left (dist_pos.mpr hne) hsmall.2)
  subst g
  have h1 : (1:ℝ) ∈ CenterInterval := ⟨zero_le_one,le_rfl⟩
  simpa only [mul_one] using And.intro ((hfm h1).trans (hgn h1).symm)
    ((hfu h1).trans (hgv h1).symm)

end KineticCMP.RAR
