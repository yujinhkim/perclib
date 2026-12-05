/-
Integrated from `.ultramath/smx9u3mr3/m5/I530SourceAssembly/Defs.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Imported from the reviewed smx9u3mr3 packet; remaining source inputs stay explicit.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.I530.SourcePositive.Main
public import PercLib.CriticalLRP.LevyAnalysis.I530.CovarianceRecurrence.Basic
public import PercLib.CriticalLRP.LevyAnalysis.I535.SourceTreeScaling.Basic

/-!
# Definitions for the arbitrary-source I.5.30 assembly

The stable cutoff ball below is the literal source-radius ball.  The auxiliary
series is phrased for a normed space, without adding an inner-product or an
ellipsoid structure to `I535.SourceSpace`.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter ProbabilityTheory WithLp
open scoped ENNReal NNReal Topology Pointwise BigOperators RealInnerProductSpace MatrixOrder

namespace PercLib.CriticalLRP.LevyAnalysis.I530.SourceAssembly

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.LevyAnalysis
open PercLib.CriticalLRP.LevyAnalysis.I535
open PercLib.CriticalLRP.LevyAnalysis.I535.SourceSpace
open PercLib.CriticalLRP.TreeRecurrence

/-- The `2p+2` displacement term on an arbitrary normed carrier. -/
noncomputable def radialBallSeriesTerm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] (μ : Measure E) (ℓ : E →L[ℝ] ℝ) (p : ℕ) : ℝ :=
  (∫ x in Metric.ball (0 : E) 1, (ℓ x) ^ (2 * p + 2) ∂μ) /
    ((2 * p + 2).factorial : ℝ)

/-- The unweighted exponential defect of the literal norm unit ball. -/
noncomputable def radialBallCoshDefect {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] (μ : Measure E) (ℓ : E →L[ℝ] ℝ) : ℝ :=
  ∫ x in Metric.ball (0 : E) 1, (Real.cosh (ℓ x) - 1) ∂μ

/-- The real `cosh` exponent of a standard cutoff measure. -/
noncomputable def radialCoshExponent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] (μ : Measure E) (α : ℝ) (ℓ : E →L[ℝ] ℝ) : ℝ :=
  ∫ x, (Real.cosh (ℓ x) - 1) ∂(PiOne α μ)

/-- The closed unit ball for the actual source radius. -/
def sourceClosedUnitBall (M : SourceModelData) : Set (EuclideanSpace ℝ (Fin M.d)) :=
  {x | sourceModelRadius M x ≤ 1}

/-- The open unit ball for the actual source radius. -/
def sourceOpenUnitBall (M : SourceModelData) : Set (EuclideanSpace ℝ (Fin M.d)) :=
  {x | sourceModelRadius M x < 1}

/-- The unscaled indicator of the source-radius closed unit ball. -/
def sourceBallIndicator (M : SourceModelData) (x : EuclideanSpace ℝ (Fin M.d)) : ℝ :=
  if sourceModelRadius M x ≤ 1 then 1 else 0

/-- The source-ball exponential defect on the Euclidean Fourier carrier. -/
noncomputable def sourceBallCoshDefect (M : SourceModelData)
    (ℓ : EuclideanSpace ℝ (Fin M.d) →L[ℝ] ℝ) : ℝ :=
  ∫ x in sourceOpenUnitBall M, (Real.cosh (ℓ x) - 1)

/-- The unit-cutoff analytic stable source kernel. -/
noncomputable def sourceStableKernel (M : SourceModelData) (hα2 : M.α < 2)
    [Nonempty (Fin M.d)] : EuclideanSpace ℝ (Fin M.d) → ℝ :=
  stableScaledKappaEReal M.S M.hα hα2 1

/-- The stable replacement in (I.5.39), with the actual source ball. -/
noncomputable def sourceStableReplacement (M : SourceModelData) (hα2 : M.α < 2)
    [Nonempty (Fin M.d)] : EuclideanSpace ℝ (Fin M.d) → ℝ :=
  conv volume (conv volume (sourceStableKernel M hα2) (sourceBallIndicator M))
    (sourceStableKernel M hα2)

/-- The explicit real representative of the source Gaussian displacement density. -/
noncomputable def sourceGaussianKernel {M : SourceModelData} (G : SourceGaussianRegime M) :
    EuclideanSpace ℝ (Fin M.d) → ℝ :=
  transportedKappaReal (matrixCovarianceMap G.covariance)
    (det_sqrt_toEuclideanCLM_ne_zero G.covariance_posDef)

/-- The source Gaussian kernel pulled back to the production plain carrier. -/
noncomputable def plainSourceGaussianKernel {M : SourceModelData} (G : SourceGaussianRegime M)
    (x : Fin M.d → ℝ) : ℝ := sourceGaussianKernel G (toLp 2 x)

/-- The source Gaussian self-convolution, transported to the plain carrier. -/
noncomputable def plainSourceGaussianSelfConvolution {M : SourceModelData}
    (G : SourceGaussianRegime M) (x : Fin M.d → ℝ) : ℝ :=
  conv volume (sourceGaussianKernel G) (sourceGaussianKernel G) (toLp 2 x)

end PercLib.CriticalLRP.LevyAnalysis.I530.SourceAssembly
