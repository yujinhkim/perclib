/-
Integration source: `.ultramath/smx9xhkmx/m4/I521M4/MomentLinearity.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Remaining source/maths inputs stay explicit at their conditional scope.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.I521.PolynomialAssembly.Expansion

/-!
# Bochner-integral linearity of cutoff polynomial moments
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

attribute [local instance] Classical.propDecidable Classical.decEq

open MeasureTheory Filter Finset
open scoped BigOperators Topology

namespace PercLib.CriticalLRP.I521

open PercLib.CriticalLRP
open PercLib.CriticalLRP.Orchestration

/-- The ordered tuple definition is exactly the totalized sum of its summands. -/
theorem scaledClusterMonomial_eq_tsum_summand (M : SourceModelData)
    {ι : Type} [Fintype ι] (σ : ℝ) (P : ι → Monomial M.d) (ω : Config M.V) :
    scaledClusterMonomial M σ P ω =
      ∑' x, scaledClusterMonomialSummand M σ P ω x := rfl

/-- Finite linearity after expectation against the actual cutoff law. The
summability and integrability inputs are only for signed supporting monomials. -/
theorem sourceScaledPolynomialMoment_eq_sum (M : SourceModelData)
    {ι : Type} [Fintype ι] (P : ι → SourcePolynomial M.d)
    (hsum : ∀ r : ℝ, ∀ᵐ ω ∂(M.cutLaw r), ∀ ρ : PolynomialChoice P,
      Summable (scaledClusterMonomialSummand M (I527.i527Scale M r)
        (polynomialChoiceMonomial P ρ) ω))
    (hint : ∀ (r : ℝ) (ρ : PolynomialChoice P),
      Integrable (scaledClusterMonomial M (I527.i527Scale M r)
        (polynomialChoiceMonomial P ρ)) (M.cutLaw r)) :
    ∀ r : ℝ, sourceScaledPolynomialMoment M P r =
      ∑ ρ : PolynomialChoice P, polynomialChoiceCoeff P ρ *
        sourceScaledMoment M (polynomialChoiceMonomial P ρ) r := by
  classical
  intro r
  unfold sourceScaledPolynomialMoment
  calc
    (∫ ω, scaledClusterPolynomial M (I527.i527Scale M r) P ω ∂(M.cutLaw r)) =
        ∫ ω, ∑ ρ : PolynomialChoice P, polynomialChoiceCoeff P ρ *
          scaledClusterMonomial M (I527.i527Scale M r)
            (polynomialChoiceMonomial P ρ) ω ∂(M.cutLaw r) := by
      apply integral_congr_ae
      filter_upwards [hsum r] with ω hω
      apply scaledClusterPolynomial_eq_sum
      intro ρ
      unfold scaledClusterMonomialSummand at hω
      exact hω ρ
    _ = ∑ ρ : PolynomialChoice P, ∫ ω, polynomialChoiceCoeff P ρ *
          scaledClusterMonomial M (I527.i527Scale M r)
            (polynomialChoiceMonomial P ρ) ω ∂(M.cutLaw r) := by
      apply integral_finsetSum
      intro ρ hρ
      exact (hint r ρ).const_mul (polynomialChoiceCoeff P ρ)
    _ = ∑ ρ : PolynomialChoice P, polynomialChoiceCoeff P ρ *
          sourceScaledMoment M (polynomialChoiceMonomial P ρ) r := by
      apply Finset.sum_congr rfl
      intro ρ hρ
      rw [integral_const_mul]
      rfl

/-- The polynomial and every supporting monomial use the same mass normalizer. -/
theorem sourcePolynomialMassNormalizer_eq_monomial (M : SourceModelData)
    {ι : Type} [Fintype ι] (P : ι → SourcePolynomial M.d)
    (ρ : PolynomialChoice P) (r : ℝ) :
    sourcePolynomialMassNormalizer M P r =
      sourceScaledMassNormalizer M (polynomialChoiceMonomial P ρ) r := rfl

/-- Explicit finite decomposition of the normalized polynomial moment. -/
theorem sourceScaledPolynomial_ratio_eq_sum (M : SourceModelData)
    {ι : Type} [Fintype ι] (P : ι → SourcePolynomial M.d)
    (hsum : ∀ r : ℝ, ∀ᵐ ω ∂(M.cutLaw r), ∀ ρ : PolynomialChoice P,
      Summable (scaledClusterMonomialSummand M (I527.i527Scale M r)
        (polynomialChoiceMonomial P ρ) ω))
    (hint : ∀ (r : ℝ) (ρ : PolynomialChoice P),
      Integrable (scaledClusterMonomial M (I527.i527Scale M r)
        (polynomialChoiceMonomial P ρ)) (M.cutLaw r)) :
    ∀ r : ℝ, sourceScaledPolynomialMoment M P r /
        sourcePolynomialMassNormalizer M P r =
      ∑ ρ : PolynomialChoice P, polynomialChoiceCoeff P ρ *
        (sourceScaledMoment M (polynomialChoiceMonomial P ρ) r /
          sourceScaledMassNormalizer M (polynomialChoiceMonomial P ρ) r) := by
  intro r
  rw [sourceScaledPolynomialMoment_eq_sum M P hsum hint r]
  change (∑ ρ : PolynomialChoice P, polynomialChoiceCoeff P ρ *
      sourceScaledMoment M (polynomialChoiceMonomial P ρ) r) /
      sourceScaledPrefactor M r =
    ∑ ρ : PolynomialChoice P, polynomialChoiceCoeff P ρ *
      (sourceScaledMoment M (polynomialChoiceMonomial P ρ) r /
        sourceScaledPrefactor M r)
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ρ hρ
  ring

end PercLib.CriticalLRP.I521
