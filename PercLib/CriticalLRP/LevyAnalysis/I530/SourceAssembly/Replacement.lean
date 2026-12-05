/-
Integrated from `.ultramath/smx9u3mr3/m5/I530SourceAssembly/Replacement.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Imported from the reviewed smx9u3mr3 packet; remaining source inputs stay explicit.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.I530.SourceAssembly.Laplace

/-!
# Arbitrary-source stopped-kernel replacement in Laplace coordinates

This module identifies the positive-cutoff derivative of the actual stable
source stopped-kernel MGF with the MGF of the literal source-ball replacement
`κ * 1_B * κ`.  The cutoff is `sourceModelRadius`; no Euclidean-ball
substitution is made.  These are integral identities, not a pointwise or global
`L¹` kernel derivative and not the Proposition I.5.30 tree recurrence.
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

section Source

variable (M : SourceModelData) [Nonempty (Fin M.d)]
local notation "E" => EuclideanSpace ℝ (Fin M.d)

/-- The normalized source unit ball has the expected exponential integral.
Both the open-ball defect and the closed-ball indicator use the literal source
radius. -/
theorem integral_sourceBallIndicator_exp (u : E) :
    (∫ x, sourceBallIndicator M x * Real.exp (inner ℝ x u)) =
      1 + sourceBallCoshDefect M (innerSL ℝ u) := by
  let e := continuousLinearEquivEuclidean M.S
  let ℓ : SourceSpace M.S →L[ℝ] ℝ :=
    (innerSL ℝ u).comp e.toContinuousLinearMap
  let F : E → ℝ := fun x => sourceBallIndicator M x * Real.exp (inner ℝ x u)
  have hradius (x : SourceSpace M.S) : sourceModelRadius M (e x) = ‖x‖ := by
    change M.S.ρ ((EuclideanSpace.equiv (Fin M.d) ℝ) (e x)) = ‖x‖
    have hy : (EuclideanSpace.equiv (Fin M.d) ℝ) (e x) = x.toVector := by
      funext i
      rfl
    rw [hy]
    rfl
  have hFm : Measurable F := by
    apply Measurable.mul
    · exact Measurable.ite
        (measurableSet_le (sourceModelRadius_continuous M).measurable measurable_const)
        measurable_const measurable_const
    · exact Real.continuous_exp.measurable.comp (by fun_prop)
  have hmap : (∫ y, F y ∂(volume : Measure E)) =
      ∫ x, F (e x) ∂(haar M.S) := by
    have h := integral_map (μ := haar M.S) (φ := e)
      e.continuous.measurable.aemeasurable hFm.aestronglyMeasurable
    rw [map_haar M.S] at h
    exact h
  have hcomp : (∫ x, F (e x) ∂(haar M.S)) =
      ∫ x, (if ‖x‖ ≤ 1 then (1 : ℝ) else 0) * Real.exp (ℓ x) ∂(haar M.S) := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : ‖x‖ ≤ 1
    · have hr : sourceModelRadius M (e x) ≤ 1 := by rw [hradius]; exact hx
      have hx' : M.S.ρ x.toVector ≤ 1 := hx
      simp [F, sourceBallIndicator, hr, hx', ℓ, innerSL_apply_apply, real_inner_comm]
    · have hr : ¬ sourceModelRadius M (e x) ≤ 1 := by rw [hradius]; exact hx
      have hx' : ¬ M.S.ρ x.toVector ≤ 1 := hx
      simp [F, sourceBallIndicator, hr, hx']
  calc
    (∫ x, sourceBallIndicator M x * Real.exp (inner ℝ x u)) = ∫ y, F y := rfl
    _ = ∫ x, F (e x) ∂(haar M.S) := hmap
    _ = ∫ x, (if ‖x‖ ≤ 1 then (1 : ℝ) else 0) * Real.exp (ℓ x) ∂(haar M.S) := hcomp
    _ = 1 + radialBallCoshDefect (haar M.S) ℓ :=
      integral_radialUnitBall_exp (haar M.S) (haar_closedBall_zero_one M.S) ℓ
    _ = 1 + sourceBallCoshDefect M (innerSL ℝ u) := by
      rw [sourceBallCoshDefect_eq_radial]

/-- The source-ball indicator is exponentially integrable on every Fourier
direction.  Positivity of its computed nonzero integral also certifies
integrability, by the definition of the Bochner integral. -/
theorem integrable_sourceBallIndicator_mul_exp (u : E) :
    Integrable (fun x => sourceBallIndicator M x * Real.exp (inner ℝ x u)) := by
  have hdefect : 0 ≤ sourceBallCoshDefect M (innerSL ℝ u) := by
    exact integral_nonneg fun x => cosh_sub_one_nonneg' _
  apply integrable_of_integral_pos (c := 1 + sourceBallCoshDefect M (innerSL ℝ u))
  · linarith
  · exact integral_sourceBallIndicator_exp M u

/-- **The literal arbitrary-source stopped replacement has the expected MGF.**
The middle factor is the source-radius unit-ball indicator, with no ellipsoid
or transported replacement inserted. -/
theorem integral_sourceStableReplacement_exp (hα2 : M.α < 2) {u : E}
    (hu : levyCoshPsi (sourceModelPiOne M) u < 1) :
    (∫ x, sourceStableReplacement M hα2 x * Real.exp (inner ℝ x u)) =
      (1 + sourceBallCoshDefect M (innerSL ℝ u)) *
        (1 - levyCoshPsi (sourceModelPiOne M) u)⁻¹ ^ 2 := by
  let K : E → ℝ := sourceStableKernel M hα2
  let f : E → ℝ := fun x => K x * Real.exp (inner ℝ x u)
  let b : E → ℝ := fun x => sourceBallIndicator M x * Real.exp (inner ℝ x u)
  have hf : Integrable f volume := integrable_exp_mul_sourceStableKernel M hα2 u hu
  have hb : Integrable b volume := integrable_sourceBallIndicator_mul_exp M u
  have hmid : Integrable ((f ⋆[ContinuousLinearMap.mul ℝ ℝ,
      (volume : Measure E)] b)) volume :=
    hf.integrable_convolution (L := ContinuousLinearMap.mul ℝ ℝ) hb
  have hfun : (fun x => sourceStableReplacement M hα2 x * Real.exp (inner ℝ x u)) =
      ((f ⋆[ContinuousLinearMap.mul ℝ ℝ, (volume : Measure E)] b) ⋆[
        ContinuousLinearMap.mul ℝ ℝ, (volume : Measure E)] f) := by
    funext x
    have hmid_eq : (fun y => conv volume K (sourceBallIndicator M) y *
        Real.exp (inner ℝ y u)) =
        (f ⋆[ContinuousLinearMap.mul ℝ ℝ, (volume : Measure E)] b) := by
      funext y
      exact conv_mul_exp_eq_convolution K (sourceBallIndicator M) u y
    calc
      sourceStableReplacement M hα2 x * Real.exp (inner ℝ x u) =
          ((fun y => conv volume K (sourceBallIndicator M) y *
            Real.exp (inner ℝ y u)) ⋆[ContinuousLinearMap.mul ℝ ℝ,
              (volume : Measure E)] f) x := by
          change conv volume (conv volume K (sourceBallIndicator M)) K x *
            Real.exp (inner ℝ x u) = _
          exact conv_mul_exp_eq_convolution
            (conv volume K (sourceBallIndicator M)) K u x
      _ = _ := by rw [hmid_eq]
  rw [hfun, integral_convolution _ hmid hf, integral_convolution _ hf hb]
  have hK := integral_exp_sourceStableKernel M hα2 u hu
  have hB := integral_sourceBallIndicator_exp M u
  dsimp [f, b, K]
  rw [hK, hB]
  ring

/-- **Positive-cutoff Laplace-convolution identification for an arbitrary
normalized source.**  At cutoff one, the derivative of the genuine stopped
kernel MGF is `α` times the MGF of the literal `κ * 1_B * κ` replacement. -/
theorem hasDerivAt_integral_exp_eq_alpha_sourceReplacement (hα2 : M.α < 2) {u : E}
    (hu : levyCoshPsi (sourceModelPiOne M) u < 1) :
    HasDerivAt (fun lam => ∫ x, stableScaledKappaEReal M.S M.hα hα2 lam x *
      Real.exp (inner ℝ x u))
      (M.α * ∫ x, sourceStableReplacement M hα2 x * Real.exp (inner ℝ x u)) 1 := by
  rw [integral_sourceStableReplacement_exp M hα2 hu]
  simpa only [mul_assoc] using
    hasDerivAt_integral_exp_stableScaledKappaEReal M hα2 u hu

end Source

end PercLib.CriticalLRP.LevyAnalysis.I530.SourceAssembly
