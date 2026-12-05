/-
# Explicit I.5.13 coefficient-normalization errors

Definitions used by the final source-leading replacement.  The first and second
coefficients have different normalizations: the first contains the lattice-ball
count, while the second contains the bare kernel derivative error.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I513.NormalizedAssembly.Main

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory Measure Finset Filter
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.Orchestration.I513.CoefficientAssembly

open PercLib.CriticalLRP Orchestration CriticalLRPConv
open PercLib.CriticalLRP.I58FluxTransport I58Canonical
open PercLib.CriticalLRP.I58Covariance I58Aggregation I58Factoring

/-- The literal four-term I.5.8/I.5.13 source-ball bracket. -/
noncomputable def fourTermBracket (M : SourceModelData) (u : Fin M.d → ℝ) (r : ℝ) : ℝ :=
  (∑ y ∈ (M.finite_ball r).toFinset,
      ∫ ω, sixTermA (fun _ => 1) u y ω ∂(M.cutLaw r)) +
    2 * (∑ y ∈ (M.finite_ball r).toFinset,
      ∫ ω, sixTermC (fun _ => 1) u y ω ∂(M.cutLaw r)) -
    2 * (∑ y ∈ (M.finite_ball r).toFinset,
      I58Covariance.SourceModelData.crossT3 M r u y) -
    4 * (∑ y ∈ (M.finite_ball r).toFinset,
      I58Covariance.SourceModelData.crossT4 M r u y)

/-- The two raw leading terms before coefficient normalization. -/
noncomputable def rawLeading (M : SourceModelData) (u : Fin M.d → ℝ) (r : ℝ) : ℝ :=
  (2 * ((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal *
      (M2.displacementMoment M 1 r u).toReal +
    (M.cutMoment 1 r).toReal ^ 2 *
      ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2)

/-- The literal I.5.13 source leading sum. -/
noncomputable def sourceLeading (M : SourceModelData) (u : Fin M.d → ℝ) (r : ℝ) : ℝ :=
  (2 * M.α / r) * (M2.displacementMoment M 1 r u).toReal +
    (M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) *
      M2.DirectionalCovariance.sourceBallMoment M.S u

/-- A chosen representative of the model's actual kernel-derivative error. -/
noncomputable def kernelError (M : SourceModelData) : ℝ → ℝ :=
  Classical.choose M.exists_error

/-- The relative error in the quadratic lattice-ball Riemann sum.  At `u = 0`
this expression is not used for a coefficient factorization; the zero direction
is proved separately. -/
noncomputable def riemannRatioError (M : SourceModelData)
    (u : Fin M.d → ℝ) (r : ℝ) : ℝ :=
  (∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2) /
      (r ^ (M.d + 2) * M2.DirectionalCovariance.sourceBallMoment M.S u) - 1

/-- Error in replacing the first raw leading coefficient by `2 * α / r`. -/
noncomputable def firstCoefficientError (M : SourceModelData) (r : ℝ) : ℝ :=
  (1 - PivotFlux.cutE0 M r) * (1 + M.p2H r) - 1

/-- Error in replacing the second raw leading coefficient by
`(α² / βc) * r^(α+1) * ∫_B〈y,u〉²dy`. -/
noncomputable def secondCoefficientError (M : SourceModelData)
    (u : Fin M.d → ℝ) (r : ℝ) : ℝ :=
  (1 + kernelError M r) * (1 + M.p2H r) ^ 2 * (1 + riemannRatioError M u r) - 1

/-- Explicit three-channel remainder against the source leading sum. -/
noncomputable def sourceError (C D : ℝ) (M : SourceModelData)
    (u : Fin M.d → ℝ) (r : ℝ) : ℝ :=
  C * I58.uNormSq u * ((M2.gyrationMoment M r).toReal *
      (r ^ (-1 : ℝ) * (Real.log r) ^ (-2 : ℝ))) +
    ((2 * M.α / r) * (I58.uNormSq u * (M2.gyrationMoment M r).toReal)) *
      |firstCoefficientError M r| +
    (D * I58.uNormSq u * ((M2.gyrationMoment M r).toReal * r ^ (1 - M.α))) *
      |secondCoefficientError M u r|

end PercLib.CriticalLRP.Orchestration.I513.CoefficientAssembly

end
