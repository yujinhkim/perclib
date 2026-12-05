/-
Integrated from `.ultramath/smx9u3mr3/m5/I530SourceAssembly/Laplace.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Imported from the reviewed smx9u3mr3 packet; remaining source inputs stay explicit.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.I530.SourceAssembly.Exponent

/-!
# Positive-cutoff Laplace differentiation for the actual stable source

The source exponent derivative is transported from the literal norm carrier.
The stopped-density MGF is then differentiated at cutoff one.  All conclusions
here concern genuine real exponential moments, not merely characteristic
functions or a scalar analogue of the target tree recurrence.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter ProbabilityTheory WithLp
open scoped ENNReal NNReal Topology Pointwise BigOperators RealInnerProductSpace MatrixOrder
open scoped Convolution

namespace PercLib.CriticalLRP.LevyAnalysis.I530.SourceAssembly

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.LevyAnalysis
open PercLib.CriticalLRP.LevyAnalysis.I535
open PercLib.CriticalLRP.LevyAnalysis.I535.SourceSpace
open PercLib.CriticalLRP.TreeRecurrence

/-- A positive value of a Bochner integral certifies integrability, since the
integral of a nonintegrable function is zero by definition. -/
lemma integrable_of_integral_pos {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} {c : ℝ} (hc : 0 < c)
    (hi : (∫ x, f x ∂μ) = c) : Integrable f μ := by
  by_contra h
  rw [integral_undef h] at hi
  linarith

/-- Odd integrable functions vanish against a negation-invariant measure. -/
lemma integral_eq_zero_of_odd {X G : Type*} [NormedAddCommGroup X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : Measure X}
    (hμ : Measure.map (fun x : X => -x) μ = μ) {f : X → G}
    (hf : Integrable f μ) (hodd : ∀ x, f (-x) = -f x) : ∫ x, f x ∂μ = 0 := by
  have hmap : ∫ y, f y ∂(Measure.map (fun x : X => -x) μ) = ∫ x, f (-x) ∂μ := by
    refine integral_map measurable_neg.aemeasurable ?_
    rw [hμ]
    exact hf.aestronglyMeasurable
  rw [hμ] at hmap
  have h2 : ∫ x, f (-x) ∂μ = ∫ x, -f x ∂μ := integral_congr_ae (ae_of_all _ hodd)
  have h3 : ∫ x, -f x ∂μ = -∫ x, f x ∂μ := integral_neg f
  have h4 : ∫ x, f x ∂μ = -(∫ x, f x ∂μ) := by
    calc ∫ x, f x ∂μ = ∫ x, f (-x) ∂μ := hmap
      _ = ∫ x, -f x ∂μ := h2
      _ = -(∫ x, f x ∂μ) := h3
  have h5 : ∫ x, f x ∂μ + ∫ x, f x ∂μ = 0 := by
    nth_rewrite 2 [h4]
    exact add_neg_cancel _
  have h6 : (2 : ℝ) • (∫ x, f x ∂μ) = 0 := by
    rw [two_smul]
    exact h5
  exact (smul_eq_zero.mp h6).resolve_left (by norm_num)

/-- Open and closed unit balls give equal additive-Haar restrictions. -/
lemma radial_restrict_ball_eq_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ.restrict (Metric.ball (0 : E) 1) = μ.restrict (Metric.closedBall (0 : E) 1) := by
  apply Measure.restrict_congr_set
  apply ae_eq_of_subset_of_measure_ge Metric.ball_subset_closedBall
  · rw [Measure.addHaar_closedBall_eq_addHaar_ball]
  · exact measurableSet_ball.nullMeasurableSet
  · exact measure_closedBall_lt_top.ne

/-- Closed-ball exponential identity for a continuous linear form on an
arbitrary normed carrier. -/
lemma integral_radialUnitBall_exp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) (ℓ : E →L[ℝ] ℝ) :
    (∫ x, (if ‖x‖ ≤ 1 then (1 : ℝ) else 0) * Real.exp (ℓ x) ∂μ) =
      1 + radialBallCoshDefect μ ℓ := by
  let ρ : Measure E := μ.restrict (Metric.closedBall (0 : E) 1)
  let _ : IsFiniteMeasure ρ := ⟨by
    change (μ.restrict (Metric.closedBall (0 : E) 1)) Set.univ < ⊤
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hball]
    exact ENNReal.one_lt_top⟩
  have hmass : ρ.real Set.univ = 1 := by
    dsimp [ρ]
    rw [Measure.real_def, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, hball]
    simp
  have hcosh : Integrable (fun x : E => Real.cosh (ℓ x)) ρ := by
    exact (by fun_prop : Continuous fun x : E => Real.cosh (ℓ x)).continuousOn
      |>.integrableOn_compact (isCompact_closedBall 0 1)
  have hsinh : Integrable (fun x : E => Real.sinh (ℓ x)) ρ := by
    exact (by fun_prop : Continuous fun x : E => Real.sinh (ℓ x)).continuousOn
      |>.integrableOn_compact (isCompact_closedBall 0 1)
  have hsinh_zero : (∫ x, Real.sinh (ℓ x) ∂ρ) = 0 := by
    change (∫ x in Metric.closedBall (0 : E) 1, Real.sinh (ℓ x) ∂μ) = 0
    rw [← integral_indicator measurableSet_closedBall]
    apply integral_eq_zero_of_odd (map_neg_eq_self_haar μ)
    · exact IntegrableOn.integrable_indicator hsinh measurableSet_closedBall
    · intro x
      by_cases hx : x ∈ Metric.closedBall (0 : E) 1
      · have hnx : -x ∈ Metric.closedBall (0 : E) 1 := by simpa using hx
        simp [hx, hnx, Real.sinh_neg]
      · have hnx : -x ∉ Metric.closedBall (0 : E) 1 := by simpa using hx
        simp [hx, hnx]
  have hind : (∫ x, (if ‖x‖ ≤ 1 then (1 : ℝ) else 0) * Real.exp (ℓ x) ∂μ) =
      ∫ x, Real.exp (ℓ x) ∂ρ := by
    rw [show (fun x : E => (if ‖x‖ ≤ 1 then (1 : ℝ) else 0) * Real.exp (ℓ x)) =
      (Metric.closedBall (0 : E) 1).indicator (fun x => Real.exp (ℓ x)) from by
      funext x
      by_cases hx : ‖x‖ ≤ 1
      · have hx' : x ∈ Metric.closedBall (0 : E) 1 := by simpa [Metric.mem_closedBall,
          dist_zero_right] using hx
        simp [hx, hx']
      · have hx' : x ∉ Metric.closedBall (0 : E) 1 := by simpa [Metric.mem_closedBall,
          dist_zero_right] using hx
        simp [hx, hx']]
    exact integral_indicator measurableSet_closedBall
  calc
    (∫ x, (if ‖x‖ ≤ 1 then (1 : ℝ) else 0) * Real.exp (ℓ x) ∂μ) =
        ∫ x, Real.exp (ℓ x) ∂ρ := hind
    _ = ∫ x, (Real.cosh (ℓ x) + Real.sinh (ℓ x)) ∂ρ := by
      apply integral_congr_ae
      filter_upwards with x
      exact (Real.cosh_add_sinh _).symm
    _ = ∫ x, Real.cosh (ℓ x) ∂ρ := by
      rw [integral_add hcosh hsinh, hsinh_zero, add_zero]
    _ = ρ.real Set.univ + ∫ x, (Real.cosh (ℓ x) - 1) ∂ρ := by
      have hc := hcosh.sub (integrable_const 1)
      have hdecomp := integral_add hc
        (integrable_const (1 : ℝ) : Integrable (fun _ : E => (1 : ℝ)) ρ)
      have hm : (∫ x : E, (1 : ℝ) ∂ρ) = ρ.real Set.univ := by
        rw [integral_const, smul_eq_mul, mul_one]
      rw [hm] at hdecomp
      calc
        (∫ x, Real.cosh (ℓ x) ∂ρ) =
            ∫ x, ((Real.cosh (ℓ x) - 1) + 1) ∂ρ := by
          apply integral_congr_ae
          filter_upwards with x
          ring
        _ = (∫ x, (Real.cosh (ℓ x) - 1) ∂ρ) + ρ.real Set.univ := hdecomp
        _ = _ := add_comm _ _
    _ = 1 + radialBallCoshDefect μ ℓ := by
      rw [hmass, radialBallCoshDefect, radial_restrict_ball_eq_closedBall]

section Source

variable (M : SourceModelData) [Nonempty (Fin M.d)]
local notation "E" => EuclideanSpace ℝ (Fin M.d)

/-- The production source cutoff is the pushforward of the standard cutoff on
its literal source-norm carrier. -/
theorem sourceModelPiOne_eq_map_piOne :
    sourceModelPiOne M = Measure.map (continuousLinearEquivEuclidean M.S)
      (PiOne M.α (haar M.S)) := by
  change sourceNormPiOne (sourceModelRadius M) M.α volume = _
  rw [← sourceModel_piOneE M]
  rfl

/-- Exponent transport from Euclidean coordinates to the source-norm carrier. -/
theorem levyCoshPsi_sourceModel_eq_radial (hα2 : M.α < 2) (u : E) :
    levyCoshPsi (sourceModelPiOne M) u =
      radialCoshExponent (haar M.S) M.α
        ((innerSL ℝ u).comp (continuousLinearEquivEuclidean M.S).toContinuousLinearMap) := by
  obtain ⟨C, _hC, hsupp⟩ := SourcePositive.exists_sourceModelPiOne_norm_bound M
  rw [SourcePositive.CompactSupport.levyCoshPsi_eq_integral (sourceModelPiOne M) u
    (SourcePositive.CompactSupport.integrable_cosh_sub_one (sourceModelPiOne M)
      hsupp (SourcePositive.integrable_norm_sq_sourceModelPiOne M hα2) u)]
  rw [sourceModelPiOne_eq_map_piOne M]
  rw [integral_map (continuousLinearEquivEuclidean M.S).continuous.measurable.aemeasurable]
  · simp [radialCoshExponent, innerSL_apply_apply, real_inner_comm]
  · apply Continuous.aestronglyMeasurable
    fun_prop

/-- The source-ball defect transports with exactly the source Haar measure. -/
theorem sourceBallCoshDefect_eq_radial (u : E) :
    sourceBallCoshDefect M (innerSL ℝ u) =
      radialBallCoshDefect (haar M.S)
        ((innerSL ℝ u).comp (continuousLinearEquivEuclidean M.S).toContinuousLinearMap) := by
  let hmp : MeasurePreserving (continuousLinearEquivEuclidean M.S) (haar M.S)
      (volume : Measure E) :=
    ⟨(continuousLinearEquivEuclidean M.S).continuous.measurable, map_haar M.S⟩
  have hpre : (continuousLinearEquivEuclidean M.S) ⁻¹' sourceOpenUnitBall M =
      Metric.ball (0 : SourceSpace M.S) 1 := by
    ext y
    simp only [Set.mem_preimage, sourceOpenUnitBall, Set.mem_ofPred_eq,
      sourceModelRadius, Metric.mem_ball, dist_zero_right, SourceSpace.norm_toVector]
    have hy : (EuclideanSpace.equiv (Fin M.d) ℝ)
        (continuousLinearEquivEuclidean M.S y) = y.toVector := by
      funext i
      rfl
    rw [hy]
  have h := hmp.setIntegral_preimage_emb
    (continuousLinearEquivEuclidean M.S).toHomeomorph.measurableEmbedding
    (fun x : E => Real.cosh (inner ℝ x u) - 1) (sourceOpenUnitBall M)
  rw [hpre] at h
  simpa only [sourceBallCoshDefect, radialBallCoshDefect, innerSL_apply_apply,
    real_inner_comm, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe] using h.symm

/-- **Layer-cake/Euler differentiation for the actual arbitrary source exponent.** -/
theorem hasDerivAt_levyCoshPsi_sourceModel_ray (hα2 : M.α < 2) (u : E) :
    HasDerivAt (fun s : ℝ => levyCoshPsi (sourceModelPiOne M) (s • u))
      (M.α * (levyCoshPsi (sourceModelPiOne M) u +
        sourceBallCoshDefect M (innerSL ℝ u))) 1 := by
  let ℓ : SourceSpace M.S →L[ℝ] ℝ :=
    (innerSL ℝ u).comp (continuousLinearEquivEuclidean M.S).toContinuousLinearMap
  have hrad := hasDerivAt_radialCoshExponent_smul (haar M.S) M.hα hα2 ℓ
  have hfun : (fun s : ℝ => levyCoshPsi (sourceModelPiOne M) (s • u)) =
      (fun s : ℝ => radialCoshExponent (haar M.S) M.α (s • ℓ)) := by
    funext s
    rw [levyCoshPsi_sourceModel_eq_radial M hα2]
    congr 1
    ext y
    simp [ℓ]
  rw [hfun]
  simpa only [one_smul, levyCoshPsi_sourceModel_eq_radial M hα2,
    sourceBallCoshDefect_eq_radial] using hrad

/-- Unit-cutoff MGF of the analytic source density, transferred from the
proved stopped-law Laplace identity. -/
theorem integral_exp_sourceStableKernel (hα2 : M.α < 2) (u : E)
    (hu : levyCoshPsi (sourceModelPiOne M) u < 1) :
    (∫ x, sourceStableKernel M hα2 x * Real.exp (inner ℝ x u)) =
      (1 - levyCoshPsi (sourceModelPiOne M) u)⁻¹ := by
  have hbase := SourcePositive.integral_exp_sourceStableDisplacementDensity M hα2 u hu
  rw [← hbase]
  have hK := SourceSpace.stableUnitKappaEReal_eq_sourceDisplacementDensity_ae M hα2
  apply integral_congr_ae
  filter_upwards [hK] with x hx
  exact congrArg (fun y : ℝ => y * Real.exp (inner ℝ x u)) hx

/-- Exact positive-cutoff MGF scaling for the analytic arbitrary-source kernel. -/
theorem integral_exp_stableScaledKappaEReal (hα2 : M.α < 2) {lam : ℝ}
    (hlam : 0 < lam) (u : E) (hu : levyCoshPsi (sourceModelPiOne M) (lam • u) < 1) :
    (∫ x, stableScaledKappaEReal M.S M.hα hα2 lam x * Real.exp (inner ℝ x u)) =
      lam ^ M.α * (1 - levyCoshPsi (sourceModelPiOne M) (lam • u))⁻¹ := by
  let K : ℝ → E → ℝ := stableScaledKappaEReal M.S M.hα hα2
  let f : E → ℝ := fun y => K 1 y * Real.exp (inner ℝ y (lam • u))
  have hpoint (x : E) : K lam x * Real.exp (inner ℝ x u) =
      (lam ^ ((M.d : ℝ) - M.α : ℝ))⁻¹ • f (lam⁻¹ • x) := by
    have hs := stableScaledKappaEReal_unit_eq_mul_scaled M.S M.hα hα2 hlam (lam⁻¹ • x)
    rw [smul_inv_smul₀ hlam.ne'] at hs
    change K 1 (lam⁻¹ • x) = lam ^ ((M.d : ℝ) - M.α) * K lam x at hs
    dsimp [f]
    rw [hs]
    have hinner : inner ℝ (lam⁻¹ • x) (lam • u) = inner ℝ x u := by
      rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]
    rw [hinner]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hlam _)]
  change (∫ x, K lam x * Real.exp (inner ℝ x u)) = _
  simp_rw [hpoint]
  rw [integral_smul, MeasureTheory.Measure.integral_comp_smul]
  have hmass : (∫ x, f x) = (1 - levyCoshPsi (sourceModelPiOne M) (lam • u))⁻¹ := by
    have h := integral_exp_sourceStableKernel M hα2 (lam • u) hu
    simpa only [f, K, sourceStableKernel] using h
  rw [hmass]
  simp only [abs_inv, abs_pow, abs_of_pos hlam, smul_eq_mul]
  rw [inv_pow, inv_inv, ← Real.rpow_neg hlam.le, ← Real.rpow_natCast,
    ← mul_assoc, ← Real.rpow_add hlam]
  norm_num

/-- Weighted integrability at unit cutoff, on the genuine positive MGF domain. -/
theorem integrable_exp_mul_sourceStableKernel (hα2 : M.α < 2) (u : E)
    (hu : levyCoshPsi (sourceModelPiOne M) u < 1) :
    Integrable (fun x => sourceStableKernel M hα2 x * Real.exp (inner ℝ x u)) := by
  apply integrable_of_integral_pos (inv_pos.mpr (show 0 < 1 - levyCoshPsi
    (sourceModelPiOne M) u by linarith))
  exact integral_exp_sourceStableKernel M hα2 u hu

/-- **Stopped-density positive-cutoff MGF derivative for an arbitrary source.** -/
theorem hasDerivAt_integral_exp_stableScaledKappaEReal (hα2 : M.α < 2) (u : E)
    (hu : levyCoshPsi (sourceModelPiOne M) u < 1) :
    HasDerivAt (fun lam => ∫ x, stableScaledKappaEReal M.S M.hα hα2 lam x *
      Real.exp (inner ℝ x u))
      (M.α * (1 + sourceBallCoshDefect M (innerSL ℝ u)) *
        (1 - levyCoshPsi (sourceModelPiOne M) u)⁻¹ ^ 2) 1 := by
  let C : E → ℝ := fun v => levyCoshPsi (sourceModelPiOne M) v
  let B : ℝ := sourceBallCoshDefect M (innerSL ℝ u)
  let Q : ℝ → ℝ := (fun lam : ℝ => lam ^ M.α) * (fun lam : ℝ => 1 - C (lam • u))⁻¹
  have hCne : 1 - C u ≠ 0 := by dsimp [C]; linarith
  have hcray := hasDerivAt_levyCoshPsi_sourceModel_ray M hα2 u
  have hlocal : ∀ᶠ lam in 𝓝 (1 : ℝ), C (lam • u) < 1 := by
    exact hcray.continuousAt.eventually (isOpen_Iio.mem_nhds (by simpa [C] using hu))
  have hQ : HasDerivAt Q
      (M.α * (1 - C u)⁻¹ + M.α * (C u + B) * (1 - C u)⁻¹ ^ 2) 1 := by
    have hp : HasDerivAt (fun lam : ℝ => lam ^ M.α) M.α 1 := by
      convert Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := M.α)
        (Or.inl one_ne_zero) using 1
      norm_num
    change HasDerivAt (fun s : ℝ => C (s • u))
      (M.α * (C u + B)) 1 at hcray
    have hCderiv : HasDerivAt (fun s : ℝ => 1 - C (s • u))
        (-(M.α * (C u + B))) 1 := by
      convert (hasDerivAt_const (1 : ℝ) 1).sub hcray using 1
      ring
    have hi := hCderiv.inv (by simpa only [one_smul] using hCne)
    have hprod := hp.mul hi
    simp only [one_smul, Real.one_rpow, one_mul, neg_neg, Pi.inv_apply] at hprod
    convert hprod using 1
    field_simp [hCne]
  have heq : M.α * (1 - C u)⁻¹ + M.α * (C u + B) * (1 - C u)⁻¹ ^ 2 =
      M.α * (1 + B) * (1 - C u)⁻¹ ^ 2 := by
    field_simp [hCne]
    ring
  rw [← heq]
  apply hQ.congr_of_eventuallyEq
  filter_upwards [hlocal, Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with lam hlam hpos
  exact integral_exp_stableScaledKappaEReal M hα2 hpos u hlam

end Source

end PercLib.CriticalLRP.LevyAnalysis.I530.SourceAssembly
