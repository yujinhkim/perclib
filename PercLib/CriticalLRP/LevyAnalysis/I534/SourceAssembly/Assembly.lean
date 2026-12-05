/-
Integration source:
`.ultramath/smx9xhkmx/m7/src/PercLib/CriticalLRP/LevyAnalysis/I534/SourceAssembly/Assembly.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Remaining source/maths inputs stay explicit at their conditional scope.
-/

/-
Conditional Riesz and Brownian capstones for Lemma I.5.34.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.I534.SourceAssembly.Stable

/-! Real-test factorial capstones at the proved Riesz and Brownian kernels. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal BigOperators RealInnerProductSpace MatrixOrder

namespace PercLib.CriticalLRP.Orchestration.I534SourceAssembly

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.Orchestration.I534Canonical
open PercLib.CriticalLRP.Orchestration.I534Brownian
open PercLib.CriticalLRP.LevyAnalysis.I535

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Conditional Riesz-kernel Lemma I.5.34.**  The only probabilistic input is
the exact nonnegative numbered moment formula for the supplied candidate. -/
theorem exists_realAbsTestMoment_factorial_bound_riesz
    {β : ℝ} (hβ0 : 0 < β) (hβ2 : 2 * β < (Module.finrank ℝ E : ℝ))
    (N : Measure (I111.ExcursionCarrier E))
    (hN : I111.HasCanonicalMomentFormula N volume (I534.rieszKernel β))
    (φ : E → ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    ∃ C : ℝ≥0, ∀ p : ℕ, 1 ≤ p →
      realAbsTestMoment N φ p ≤ (C : ℝ≥0∞) ^ p * (p.factorial : ℝ≥0∞) := by
  apply exists_realAbsTestMoment_factorial_bound N φ hφ hφc
  exact exists_repeatedSourceTestMoment_factorial_bound_riesz
    hβ0 hβ2 N hN (absSourceTest φ hφ hφc)

/-- **Conditional covariance-transported Brownian Lemma I.5.34.**  The actual
norm-equivalent Brownian Green density, the labelled non-plane diagrams and all
real compactly supported continuous tests are used. -/
theorem exists_realAbsTestMoment_factorial_bound_brownian
    {ι : Type*} [Fintype ι]
    (hd : 4 < Fintype.card ι)
    (f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) (hf : LinearMap.det f ≠ 0)
    (i : ι) (N : Measure (I111.ExcursionCarrier (EuclideanSpace ℝ ι)))
    (hN : I111.HasCanonicalMomentFormula N volume (transportedBrownianGreenKernel f hf))
    (φ : EuclideanSpace ℝ ι → ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    ∃ C : ℝ≥0, ∀ p : ℕ, 1 ≤ p →
      realAbsTestMoment N φ p ≤ (C : ℝ≥0∞) ^ p * (p.factorial : ℝ≥0∞) := by
  apply exists_realAbsTestMoment_factorial_bound N φ hφ hφc
  exact exists_repeatedSourceTestMoment_factorial_bound_brownian
    hd f hf i N hN (absSourceTest φ hφ hφc)

end PercLib.CriticalLRP.Orchestration.I534SourceAssembly

end
