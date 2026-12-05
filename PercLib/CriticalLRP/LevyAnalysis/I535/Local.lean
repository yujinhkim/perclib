/-
Compact local-L1 assembly for the actual arbitrary SourceNormData process.
The proof follows the independently checked no-jump/time-space DCT argument.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.I535.Green

/-!
# Compact local-L1 convergence for the arbitrary source stable process.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex Asymptotics
open scoped ENNReal NNReal Topology Pointwise BigOperators RealInnerProductSpace FourierTransform

namespace PercLib.CriticalLRP.LevyAnalysis.I535

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.LevyAnalysis

namespace SourceSpace

variable {d : ℕ} (S : SourceNormData d)



/-- The cutoff density killed by the exact source exponential clock. -/
noncomputable def stableKilledETransitionJointDensity [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (lam t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(lam ^ (-α) * t))) *
    piLamEJointDensity S hα hα2 (lam := lam) t x

/-- Real-valued killed cutoff transition representative. -/
noncomputable def stableKilledETransitionReal [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (lam t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (stableKilledETransitionJointDensity S hα hα2 lam t x).toReal

/-- Real-valued arbitrary-source Green density. -/
noncomputable def stableGreenEReal [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (stableGreenEJointDensity S hα hα2 x).toReal

/-- Real-valued exponentially stopped and spatially normalized source kernel. -/
noncomputable def stableScaledKappaEReal [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (stableScaledKappaEJointDensity S hα hα2 lam x).toReal

/-- Killed source domination with the exact exponential clock. -/
theorem stableKilledETransitionJointDensity_le_piInfEJointDensity
    [Nonempty (Fin d)] {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hlam : 0 < lam) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ (x : EuclideanSpace ℝ (Fin d)) ∂volume,
      stableKilledETransitionJointDensity S hα hα2 lam t x ≤
        piInfEJointDensity S hα hα2 t x := by
  have h := noJump_piLamEJointDensity_le_piInfEJointDensity S hα hα2 hlam ht
  have hr := piGapE_real_univ S hα hlam
  filter_upwards [h] with x hx
  rw [hr] at hx
  have he : -t * lam ^ (-α) = -(lam ^ (-α) * t) := by ring
  rw [he] at hx
  exact hx

/-- Killed cutoff joint transition mass is the no-jump probability. -/
theorem lintegral_stableKilledETransitionJointDensity_of_pos
    [Nonempty (Fin d)] {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hlam : 0 < lam) {t : ℝ} (ht : 0 < t) :
    (∫⁻ x, stableKilledETransitionJointDensity S hα hα2 lam t x) =
      ENNReal.ofReal (Real.exp (-(lam ^ (-α) * t))) := by
  unfold stableKilledETransitionJointDensity
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_piLamEJointDensity_of_pos S hα hα2 hlam ht, mul_one]

/-- Spatial measurability of the stable joint representative at a fixed time. -/
theorem measurable_piInfEJointDensity_section [Nonempty (Fin d)]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (t : ℝ) :
    Measurable (piInfEJointDensity S hα hα2 t) := by
  exact (measurable_piInfEJointDensity S hα hα2).comp
    (measurable_const.prodMk measurable_id)

/-- Spatial measurability of the cutoff joint representative at a fixed time. -/
theorem measurable_piLamEJointDensity_section [Nonempty (Fin d)]
    {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (t : ℝ) :
    Measurable (piLamEJointDensity S hα hα2 (lam := lam) t) := by
  exact (measurable_piLamEJointDensity S hα hα2).comp
    (measurable_const.prodMk measurable_id)

/-- Spatial measurability of the killed joint representative at a fixed time. -/
theorem measurable_stableKilledETransitionJointDensity_section
    [Nonempty (Fin d)] {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (t : ℝ) :
    Measurable (stableKilledETransitionJointDensity S hα hα2 lam t) := by
  exact measurable_const.mul
    (measurable_piLamEJointDensity_section S hα hα2 t)

/-- Positive-time stable real densities are globally integrable. -/
theorem integrable_piInfETransitionReal_of_pos
    [Nonempty (Fin d)] {α : ℝ} (hα : 0 < α) (hα2 : α < 2) {t : ℝ} (ht : 0 < t) :
    Integrable (piInfETransitionReal S hα hα2 t) volume := by
  apply integrable_toReal_of_lintegral_ne_top
    ((measurable_piInfEJointDensity_section S hα hα2 t).aemeasurable)
  rw [lintegral_piInfEJointDensity_of_pos S hα hα2 ht]
  exact ENNReal.one_ne_top

/-- Positive-time killed real densities are globally integrable. -/
theorem integrable_stableKilledETransitionReal_of_pos
    [Nonempty (Fin d)] {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hlam : 0 < lam) {t : ℝ} (ht : 0 < t) :
    Integrable (stableKilledETransitionReal S hα hα2 lam t) volume := by
  apply integrable_toReal_of_lintegral_ne_top
  · exact (measurable_stableKilledETransitionJointDensity_section S hα hα2 t).aemeasurable
  · rw [lintegral_stableKilledETransitionJointDensity_of_pos S hα hα2 hlam ht]
    exact ENNReal.ofReal_ne_top

/-- Stable real transition mass is one. -/
theorem integral_piInfETransitionReal_of_pos
    [Nonempty (Fin d)] {α : ℝ} (hα : 0 < α) (hα2 : α < 2) {t : ℝ} (ht : 0 < t) :
    (∫ x, piInfETransitionReal S hα hα2 t x) = 1 := by
  unfold piInfETransitionReal
  rw [integral_toReal
    ((measurable_piInfEJointDensity_section S hα hα2 t).aemeasurable)]
  · rw [lintegral_piInfEJointDensity_of_pos S hα hα2 ht,
      ENNReal.toReal_one]
  · apply ae_lt_top'
      ((measurable_piInfEJointDensity_section S hα hα2 t).aemeasurable)
    rw [lintegral_piInfEJointDensity_of_pos S hα hα2 ht]
    exact ENNReal.one_ne_top

/-- Killed real transition mass is the exponential no-jump probability. -/
theorem integral_stableKilledETransitionReal_of_pos
    [Nonempty (Fin d)] {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hlam : 0 < lam) {t : ℝ} (ht : 0 < t) :
    (∫ x, stableKilledETransitionReal S hα hα2 lam t x) =
      Real.exp (-(lam ^ (-α) * t)) := by
  unfold stableKilledETransitionReal
  rw [integral_toReal]
  · rw [lintegral_stableKilledETransitionJointDensity_of_pos S hα hα2 hlam ht,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
  · exact (measurable_stableKilledETransitionJointDensity_section S hα hα2 t).aemeasurable
  · apply ae_lt_top'
      (measurable_stableKilledETransitionJointDensity_section S hα hα2 t).aemeasurable
    rw [lintegral_stableKilledETransitionJointDensity_of_pos S hα hα2 hlam ht]
    exact ENNReal.ofReal_ne_top

/-- Exact global fixed-time error of the killed cutoff density. -/
theorem integral_abs_stableKilledETransitionReal_sub_piInfETransitionReal
    [Nonempty (Fin d)] {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) {t : ℝ} (ht : 0 < t)
     :
    (∫ x, |stableKilledETransitionReal S hα hα2 lam t x -
      piInfETransitionReal S hα hα2 t x|) =
        1 - Real.exp (-(lam ^ (-α) * t)) := by
  have hdom := stableKilledETransitionJointDensity_le_piInfEJointDensity S hα hα2 hlam ht
  have hIfin : ∀ᵐ (x : EuclideanSpace ℝ (Fin d)) ∂volume,
      piInfEJointDensity S hα hα2 t x < ∞ := by
    apply ae_lt_top'
      ((measurable_piInfEJointDensity_section S hα hα2 t).aemeasurable)
    rw [lintegral_piInfEJointDensity_of_pos S hα hα2 ht]
    exact ENNReal.one_ne_top
  have hreal : ∀ᵐ (x : EuclideanSpace ℝ (Fin d)) ∂volume,
      stableKilledETransitionReal S hα hα2 lam t x ≤
        piInfETransitionReal S hα hα2 t x := by
    filter_upwards [hdom, hIfin] with x hx hxfin
    exact ENNReal.toReal_mono hxfin.ne hx
  have hI := integrable_piInfETransitionReal_of_pos S hα hα2 ht
  have hK := integrable_stableKilledETransitionReal_of_pos S hα hα2 hlam ht
  calc
    (∫ x, |stableKilledETransitionReal S hα hα2 lam t x -
        piInfETransitionReal S hα hα2 t x|) =
      ∫ x, (piInfETransitionReal S hα hα2 t x -
        stableKilledETransitionReal S hα hα2 lam t x) := by
      apply integral_congr_ae
      filter_upwards [hreal] with x hx
      rw [abs_of_nonpos (sub_nonpos.mpr hx)]
      ring
    _ = (∫ x, piInfETransitionReal S hα hα2 t x) -
        ∫ x, stableKilledETransitionReal S hα hα2 lam t x :=
      integral_sub hI hK
    _ = 1 - Real.exp (-(lam ^ (-α) * t)) := by
      rw [integral_piInfETransitionReal_of_pos S hα hα2 ht,
        integral_stableKilledETransitionReal_of_pos S hα hα2 hlam ht]

/-- The stable joint density is almost everywhere finite at each positive time. -/
theorem ae_piInfEJointDensity_lt_top_of_pos
    [Nonempty (Fin d)] {α : ℝ} (hα : 0 < α) (hα2 : α < 2) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ (x : EuclideanSpace ℝ (Fin d)) ∂volume,
      piInfEJointDensity S hα hα2 t x < ∞ := by
  apply ae_lt_top'
    (measurable_piInfEJointDensity_section S hα hα2 t).aemeasurable
  rw [lintegral_piInfEJointDensity_of_pos S hα hα2 ht]
  exact ENNReal.one_ne_top

/-- Local fixed-time error is bounded by the exact global no-jump mass. -/
theorem setIntegral_abs_stableKilledETransitionReal_sub_piInfETransitionReal_le
    [Nonempty (Fin d)] {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) {t : ℝ} (ht : 0 < t)
     (D : Set (EuclideanSpace ℝ (Fin d))) :
    (∫ x in D, |stableKilledETransitionReal S hα hα2 lam t x -
      piInfETransitionReal S hα hα2 t x|) ≤
        1 - Real.exp (-(lam ^ (-α) * t)) := by
  have hK := integrable_stableKilledETransitionReal_of_pos S hα hα2 hlam ht
  have hI := integrable_piInfETransitionReal_of_pos S hα hα2 ht
  calc
    (∫ x in D, |stableKilledETransitionReal S hα hα2 lam t x -
        piInfETransitionReal S hα hα2 t x|) ≤
      ∫ x, |stableKilledETransitionReal S hα hα2 lam t x -
        piInfETransitionReal S hα hα2 t x| :=
      setIntegral_le_integral (hK.sub hI).abs
        (Eventually.of_forall fun x => abs_nonneg _)
    _ = 1 - Real.exp (-(lam ^ (-α) * t)) :=
      integral_abs_stableKilledETransitionReal_sub_piInfETransitionReal S hα hα2 hlam ht

/-- Compact-time uniform convergence is not needed as a premise: the explicit fixed-time bound
proves convergence at each positive time on every spatial set. -/
theorem tendsto_setIntegral_abs_stableKilledETransitionReal_sub_piInfETransitionReal
    [Nonempty (Fin d)] {α : ℝ} (hα : 0 < α) (hα2 : α < 2) {t : ℝ} (ht : 0 < t)
     (D : Set (EuclideanSpace ℝ (Fin d))) :
    Tendsto (fun lam : ℝ => ∫ x in D,
      |stableKilledETransitionReal S hα hα2 lam t x -
        piInfETransitionReal S hα hα2 t x|) atTop (𝓝 0) := by
  have hr : Tendsto (fun lam : ℝ => lam ^ (-α)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_neg_atTop (y := α) hα
  have harg : Tendsto (fun lam : ℝ => -(lam ^ (-α) * t)) atTop (𝓝 0) := by
    have heq : (fun lam : ℝ => -(lam ^ (-α) * t)) =
        (fun lam => (-(lam ^ (-α))) * t) := by
      funext lam
      ring
    rw [heq]
    simpa using hr.neg.mul_const t
  have hq : Tendsto (fun lam : ℝ => Real.exp (-(lam ^ (-α) * t))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto (0 : ℝ)).comp harg
  have hbound : Tendsto (fun lam : ℝ =>
      1 - Real.exp (-(lam ^ (-α) * t))) atTop (𝓝 0) := by
    convert tendsto_const_nhds.sub hq using 1
    norm_num
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun lam => integral_nonneg fun x => abs_nonneg _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  exact setIntegral_abs_stableKilledETransitionReal_sub_piInfETransitionReal_le S hα hα2 hlam ht D

/-- Uniform spatial domination by twice the stable transition density at a fixed time. -/
theorem setIntegral_abs_stableKilledETransitionReal_sub_piInfETransitionReal_le_two
    [Nonempty (Fin d)] {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) {t : ℝ} (ht : 0 < t)
     (D : Set (EuclideanSpace ℝ (Fin d))) :
    (∫ x in D, |stableKilledETransitionReal S hα hα2 lam t x -
      piInfETransitionReal S hα hα2 t x|) ≤
        2 * ∫ x in D, piInfETransitionReal S hα hα2 t x := by
  have hK := integrable_stableKilledETransitionReal_of_pos S hα hα2 hlam ht
  have hI := integrable_piInfETransitionReal_of_pos S hα hα2 ht
  have hdom := stableKilledETransitionJointDensity_le_piInfEJointDensity S hα hα2 hlam ht
  have hIfin := ae_piInfEJointDensity_lt_top_of_pos S hα hα2 ht
  rw [← integral_const_mul]
  apply setIntegral_mono_ae (hK.sub hI).abs.integrableOn (hI.const_mul 2).integrableOn
  filter_upwards [hdom, hIfin] with x hx hxfin
  have hle : stableKilledETransitionReal S hα hα2 lam t x ≤
      piInfETransitionReal S hα hα2 t x :=
    ENNReal.toReal_mono hxfin.ne hx
  have hK0 : 0 ≤ stableKilledETransitionReal S hα hα2 lam t x :=
    ENNReal.toReal_nonneg
  have hI0 : 0 ≤ piInfETransitionReal S hα hα2 t x :=
    ENNReal.toReal_nonneg
  change |stableKilledETransitionReal S hα hα2 lam t x -
    piInfETransitionReal S hα hα2 t x| ≤
      2 * piInfETransitionReal S hα hα2 t x
  rw [abs_le]
  constructor <;> linarith

/-- Compact Green finiteness gives genuine product integrability of the real stable
transition density on positive time times a compact spatial set. -/
theorem integrable_piInfETransitionReal_prod_of_compact
    [Nonempty (Fin d)] {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (hd : α < (d : ℝ))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) :
    Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      piInfETransitionReal S hα hα2 z.1 z.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict D)) := by
  have hIm : Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      piInfEJointDensity S hα hα2 z.1 z.2) :=
    measurable_piInfEJointDensity S hα hα2
  have hfin : (∫⁻ z : ℝ × EuclideanSpace ℝ (Fin d),
      piInfEJointDensity S hα hα2 z.1 z.2
        ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict D)) ≠ ∞ := by
    rw [lintegral_prod_symm _ hIm.aemeasurable]
    simpa only [stableGreenEJointDensity, mixtureDensity] using
      stableGreenEJointDensity_lintegral_compact_ne_top
        S hα hα2 hd hD
  exact integrable_toReal_of_lintegral_ne_top hIm.aemeasurable hfin

/-- Time-space dominated convergence for the compactly localized killed transition error. -/
theorem tendsto_timeIntegral_stableETransitionError
    [Nonempty (Fin d)] {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (hd : α < (d : ℝ))
    
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) :
    Tendsto (fun lam : ℝ => ∫ t in Ioi (0 : ℝ), ∫ x in D,
      |stableKilledETransitionReal S hα hα2 lam t x -
        piInfETransitionReal S hα hα2 t x|) atTop (𝓝 0) := by
  have hprod := integrable_piInfETransitionReal_prod_of_compact S hα hα2 hd hD
  have hBInt : Integrable (fun t : ℝ =>
      2 * ∫ x in D, piInfETransitionReal S hα hα2 t x)
      (volume.restrict (Ioi (0 : ℝ))) := hprod.integral_prod_left.const_mul 2
  have hlim : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun lam : ℝ => ∫ x in D,
        |stableKilledETransitionReal S hα hα2 lam t x -
          piInfETransitionReal S hα hα2 t x|) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact tendsto_setIntegral_abs_stableKilledETransitionReal_sub_piInfETransitionReal S hα hα2 ht D
  have hmeas : ∀ᶠ lam in atTop, AEStronglyMeasurable (fun t : ℝ => ∫ x in D,
      |stableKilledETransitionReal S hα hα2 lam t x -
        piInfETransitionReal S hα hα2 t x|)
      (volume.restrict (Ioi (0 : ℝ))) := by
    apply Eventually.of_forall
    intro lam
    have hjoint : Measurable (Function.uncurry fun t : ℝ => fun x : EuclideanSpace ℝ (Fin d) =>
        |stableKilledETransitionReal S hα hα2 lam t x -
          piInfETransitionReal S hα hα2 t x|) := by
      unfold stableKilledETransitionReal piInfETransitionReal
      apply Measurable.abs
      apply Measurable.sub
      · exact ((Real.continuous_exp.measurable.comp (by fun_prop)).ennreal_ofReal.mul
          (measurable_piLamEJointDensity S hα hα2)).ennreal_toReal
      · exact (measurable_piInfEJointDensity S hα hα2).ennreal_toReal
    exact hjoint.aestronglyMeasurable.integral_prod_right'
  have hbound : ∀ᶠ lam in atTop, ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖∫ x in D, |stableKilledETransitionReal S hα hα2 lam t x -
        piInfETransitionReal S hα hα2 t x|‖ ≤
      2 * ∫ x in D, piInfETransitionReal S hα hα2 t x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x => abs_nonneg _)]
    exact setIntegral_abs_stableKilledETransitionReal_sub_piInfETransitionReal_le_two
      S hα hα2 hlam ht D
  have hdct := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ))) (l := atTop)
    (F := fun lam : ℝ => fun t : ℝ => ∫ x in D,
      |stableKilledETransitionReal S hα hα2 lam t x -
        piInfETransitionReal S hα hα2 t x|)
    (f := fun _t : ℝ => (0 : ℝ))
    (fun t : ℝ => 2 * ∫ x in D,
      piInfETransitionReal S hα hα2 t x)
    hmeas hbound hBInt hlim
  simpa using hdct

/-- Finite-product-lintegral justification for commuting `toReal` with integration on almost
every fibre. -/
theorem ae_integral_toReal_of_prod_lintegral_ne_top
    {X : Type*} [MeasurableSpace X] {τ : Measure ℝ} {δ : Measure X}
    [SFinite τ] [SFinite δ] {f : ℝ × X → ℝ≥0∞} (hf : Measurable f)
    (hfin : (∫⁻ z, f z ∂τ.prod δ) ≠ ∞) :
    (fun x => (∫⁻ t, f (t, x) ∂τ).toReal) =ᵐ[δ]
      (fun x => ∫ t, (f (t, x)).toReal ∂τ) := by
  have htop : ∀ᵐ z ∂τ.prod δ, f z < ∞ := ae_lt_top' hf.aemeasurable hfin
  have hset : MeasurableSet {z : ℝ × X | f z < ∞} :=
    measurableSet_lt hf measurable_const
  have hflip : ∀ᵐ x ∂δ, ∀ᵐ t ∂τ, f (t, x) < ∞ := by
    apply (Measure.ae_ae_comm hset).mp
    exact Measure.ae_ae_of_ae_prod htop
  filter_upwards [hflip] with x hx
  exact (integral_toReal
    (hf.comp (measurable_id.prodMk measurable_const)).aemeasurable hx).symm

/-- Product form of the no-jump domination on positive time times any spatial set. -/
theorem stableKilledETransitionJointDensity_le_piInfEJointDensity_prod
    [Nonempty (Fin d)] {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam)
     (D : Set (EuclideanSpace ℝ (Fin d))) :
    ∀ᵐ z : ℝ × EuclideanSpace ℝ (Fin d) ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict D),
      stableKilledETransitionJointDensity S hα hα2 lam z.1 z.2 ≤
        piInfEJointDensity S hα hα2 z.1 z.2 := by
  have hKm : Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      stableKilledETransitionJointDensity S hα hα2 lam z.1 z.2) := by
    unfold stableKilledETransitionJointDensity
    exact (Real.continuous_exp.measurable.comp (by fun_prop)).ennreal_ofReal.mul
      (measurable_piLamEJointDensity S hα hα2)
  have hIm : Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      piInfEJointDensity S hα hα2 z.1 z.2) :=
    measurable_piInfEJointDensity S hα hα2
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hKm hIm)).2
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact ae_restrict_of_ae
    (stableKilledETransitionJointDensity_le_piInfEJointDensity S hα hα2 hlam ht)

/-- The stable extended-real density has finite product lintegral on positive time times a
compact spatial set. -/
theorem piInfEJointDensity_prod_lintegral_ne_top
    [Nonempty (Fin d)] {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (hd : α < (d : ℝ))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) :
    (∫⁻ z : ℝ × EuclideanSpace ℝ (Fin d), piInfEJointDensity S hα hα2 z.1 z.2
      ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict D)) ≠ ∞ := by
  have hIm : Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      piInfEJointDensity S hα hα2 z.1 z.2) :=
    measurable_piInfEJointDensity S hα hα2
  rw [lintegral_prod_symm _ hIm.aemeasurable]
  simpa only [stableGreenEJointDensity, mixtureDensity] using
    stableGreenEJointDensity_lintegral_compact_ne_top
      S hα hα2 hd hD

/-- Product integrability of the killed cutoff real density, inherited from no-jump domination. -/
theorem integrable_stableKilledETransitionReal_prod_of_compact
    [Nonempty (Fin d)] {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam)
    (hd : α < (d : ℝ))
    
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) :
    Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      stableKilledETransitionReal S hα hα2 lam z.1 z.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict D)) := by
  have hKm : Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      stableKilledETransitionJointDensity S hα hα2 lam z.1 z.2) := by
    unfold stableKilledETransitionJointDensity
    exact (Real.continuous_exp.measurable.comp (by fun_prop)).ennreal_ofReal.mul
      (measurable_piLamEJointDensity S hα hα2)
  have hIfin := piInfEJointDensity_prod_lintegral_ne_top S hα hα2 hd hD
  have hdom := stableKilledETransitionJointDensity_le_piInfEJointDensity_prod S hα hα2 hlam D
  have hKfin : (∫⁻ z : ℝ × EuclideanSpace ℝ (Fin d),
      stableKilledETransitionJointDensity S hα hα2 lam z.1 z.2
        ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict D)) ≠ ∞ :=
    ne_top_of_le_ne_top hIfin (lintegral_mono_ae hdom)
  exact integrable_toReal_of_lintegral_ne_top hKm.aemeasurable hKfin

/-- On a compact spatial set, almost everywhere the real Green density is the ordinary time
integral of the real stable transition density. -/
theorem stableGreenEReal_eq_integral_ae
    [Nonempty (Fin d)] {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (hd : α < (d : ℝ))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) :
    stableGreenEReal S hα hα2 =ᵐ[volume.restrict D]
      (fun x => ∫ t in Ioi (0 : ℝ),
        piInfETransitionReal S hα hα2 t x) := by
  have hIm : Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      piInfEJointDensity S hα hα2 z.1 z.2) :=
    measurable_piInfEJointDensity S hα hα2
  have hfin := piInfEJointDensity_prod_lintegral_ne_top S hα hα2 hd hD
  change (fun x : EuclideanSpace ℝ (Fin d) => (∫⁻ t in Ioi (0 : ℝ),
    piInfEJointDensity S hα hα2 t x).toReal) =ᵐ[volume.restrict D]
    (fun x => ∫ t in Ioi (0 : ℝ),
      (piInfEJointDensity S hα hα2 t x).toReal)
  exact ae_integral_toReal_of_prod_lintegral_ne_top hIm hfin

/-- On a compact spatial set, almost everywhere the real scaled stopped kernel is the ordinary
time integral of the killed cutoff density. -/
theorem stableScaledKappaEReal_eq_integral_ae
    [Nonempty (Fin d)] {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam)
    (hd : α < (d : ℝ))
    
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) :
    stableScaledKappaEReal S hα hα2 lam =ᵐ[volume.restrict D]
      (fun x => ∫ t in Ioi (0 : ℝ),
        stableKilledETransitionReal S hα hα2 lam t x) := by
  have hKm : Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      stableKilledETransitionJointDensity S hα hα2 lam z.1 z.2) := by
    unfold stableKilledETransitionJointDensity
    exact (Real.continuous_exp.measurable.comp (by fun_prop)).ennreal_ofReal.mul
      (measurable_piLamEJointDensity S hα hα2)
  have hIfin := piInfEJointDensity_prod_lintegral_ne_top S hα hα2 hd hD
  have hdom := stableKilledETransitionJointDensity_le_piInfEJointDensity_prod S hα hα2 hlam D
  have hKfin : (∫⁻ z : ℝ × EuclideanSpace ℝ (Fin d),
      stableKilledETransitionJointDensity S hα hα2 lam z.1 z.2
        ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict D)) ≠ ∞ :=
    ne_top_of_le_ne_top hIfin (lintegral_mono_ae hdom)
  have h := ae_integral_toReal_of_prod_lintegral_ne_top hKm hKfin
  filter_upwards [h] with x hx
  unfold stableScaledKappaEReal
  rw [stableScaledKappaEJointDensity_eq_killedClock
    S hα hα2 hlam]
  simpa only [stableKilledClockEJointDensity, stableKilledETransitionReal,
    stableKilledETransitionJointDensity] using hx

/-- The spatial local-`L¹` error is controlled by the time-space error for which dominated
convergence was proved above. -/
theorem setIntegral_abs_stableScaledKappaEReal_sub_stableGreenEReal_le_timeIntegral
    [Nonempty (Fin d)] {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam)
    (hd : α < (d : ℝ))
    
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) :
    (∫ x in D, |stableScaledKappaEReal S hα hα2 lam x -
      stableGreenEReal S hα hα2 x|) ≤
    ∫ t in Ioi (0 : ℝ), ∫ x in D,
      |stableKilledETransitionReal S hα hα2 lam t x -
        piInfETransitionReal S hα hα2 t x| := by
  have hprodI := integrable_piInfETransitionReal_prod_of_compact S hα hα2 hd hD
  have hprodK := integrable_stableKilledETransitionReal_prod_of_compact S hα hα2 hlam hd hD
  have hGeq := stableGreenEReal_eq_integral_ae S hα hα2 hd hD
  have hKeq := stableScaledKappaEReal_eq_integral_ae S hα hα2 hlam hd hD
  have hGint : Integrable (stableGreenEReal S hα hα2)
      (volume.restrict D) := (integrable_congr hGeq).mpr hprodI.integral_prod_right
  have hKint : Integrable (stableScaledKappaEReal S hα hα2 lam)
      (volume.restrict D) := (integrable_congr hKeq).mpr hprodK.integral_prod_right
  have hAbsProd := (hprodK.sub hprodI).abs
  have hRint := hAbsProd.integral_prod_right
  calc
    (∫ x in D, |stableScaledKappaEReal S hα hα2 lam x -
        stableGreenEReal S hα hα2 x|) ≤
      ∫ x in D, ∫ t in Ioi (0 : ℝ),
        |stableKilledETransitionReal S hα hα2 lam t x -
          piInfETransitionReal S hα hα2 t x| := by
      apply setIntegral_mono_ae_restrict (hKint.sub hGint).abs hRint
      filter_upwards [hGeq, hKeq, hprodI.prod_left_ae, hprodK.prod_left_ae] with x hG hK hIsec hKsec
      change |stableScaledKappaEReal S hα hα2 lam x -
        stableGreenEReal S hα hα2 x| ≤
        ∫ t in Ioi (0 : ℝ),
          |stableKilledETransitionReal S hα hα2 lam t x -
            piInfETransitionReal S hα hα2 t x|
      rw [hG, hK, ← integral_sub hKsec hIsec]
      exact abs_integral_le_integral_abs
    _ = ∫ t in Ioi (0 : ℝ), ∫ x in D,
        |stableKilledETransitionReal S hα hα2 lam t x -
          piInfETransitionReal S hα hα2 t x| :=
      (integral_integral_swap hAbsProd).symm

/-- **Stable clause of Lemma I.5.35 on the actual arbitrary source-norm carrier.**
The exponential clock agrees with the finite extra-jump rate by the exact
source-normalized gap computation. -/
theorem lemma_I_5_35_stable_sourceNorm
    [Nonempty (Fin d)] {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (hd : α < (d : ℝ))
    
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) :
    Tendsto (fun lam : ℝ => ∫ x in D,
      |stableScaledKappaEReal S hα hα2 lam x -
        stableGreenEReal S hα hα2 x|) atTop (𝓝 0) := by
  have htime := tendsto_timeIntegral_stableETransitionError S hα hα2 hd hD
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htime
    (Eventually.of_forall fun lam => integral_nonneg fun x => abs_nonneg _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  exact setIntegral_abs_stableScaledKappaEReal_sub_stableGreenEReal_le_timeIntegral
    S hα hα2 hlam hd hD


end SourceSpace

#print axioms SourceSpace.stableScaledKappaEJointDensity_eq_killedClock
#print axioms SourceSpace.integrable_piInfETransitionReal_prod_of_compact
#print axioms SourceSpace.tendsto_timeIntegral_stableETransitionError
#print axioms SourceSpace.ae_integral_toReal_of_prod_lintegral_ne_top
#print axioms SourceSpace.stableGreenEReal_eq_integral_ae
#print axioms SourceSpace.stableScaledKappaEReal_eq_integral_ae
#print axioms
  SourceSpace.setIntegral_abs_stableScaledKappaEReal_sub_stableGreenEReal_le_timeIntegral
#print axioms SourceSpace.lemma_I_5_35_stable_sourceNorm

end PercLib.CriticalLRP.LevyAnalysis.I535
