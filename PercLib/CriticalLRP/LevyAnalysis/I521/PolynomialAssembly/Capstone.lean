/-
Integration source: `.ultramath/smx9xhkmx/m4/I521M4/Capstone.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Remaining source/maths inputs stay explicit at their conditional scope.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.I521.PolynomialAssembly.PolynomialTree
public import PercLib.CriticalLRP.LevyAnalysis.I521.PolynomialAssembly.MomentLinearity

/-!
# Conditional arbitrary-polynomial capstones for Theorem I.5.21

The finite polynomial lift is proved once from arbitrary supporting-monomial
limits. Stable and Brownian wrappers only supply those limits from production's
actual scaled-monomial I.5.44 induction. No polynomial-shaped limit is assumed.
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
open PercLib.CriticalLRP.TreeExpansion

/-- Lift arbitrary finite supporting-monomial limits to the actual scaled
polynomial-moment ratio. The other premises are only finite integrability. -/
theorem source_scaled_polynomial_tendsto_of_monomial (M : SourceModelData)
    (μ : Measure (Fin M.d → ℝ)) (G : (Fin M.d → ℝ) → ℝ)
    {ι : Type} [Fintype ι] (P : ι → SourcePolynomial M.d)
    (hsum : ∀ r : ℝ, ∀ᵐ ω ∂(M.cutLaw r), ∀ ρ : PolynomialChoice P,
      Summable (scaledClusterMonomialSummand M (I527.i527Scale M r)
        (polynomialChoiceMonomial P ρ) ω))
    (hint : ∀ (r : ℝ) (ρ : PolynomialChoice P),
      Integrable (scaledClusterMonomial M (I527.i527Scale M r)
        (polynomialChoiceMonomial P ρ)) (M.cutLaw r))
    (hinner : ∀ t : RTree ι, RTree.FullyLabelled t →
      TreeExpansionInnerIntegrable μ (fun v x => G (v - x))
        (fun i => (P i).support) zeroTreeTest (polynomialTreeTest P) t)
    (houter : ∀ t : RTree ι, RTree.FullyLabelled t →
      TreeExpansionOuterIntegrable μ (fun v x => G (v - x))
        (fun i => (P i).support) zeroTreeTest (polynomialTreeTest P) t)
    (hmono : ∀ ρ : PolynomialChoice P, Tendsto
      (fun r => sourceScaledMoment M (polynomialChoiceMonomial P ρ) r /
        sourceScaledMassNormalizer M (polynomialChoiceMonomial P ρ) r)
      atTop (𝓝 (signedTreeCoefficient μ G (polynomialChoiceMonomial P ρ)))) :
    Tendsto (fun r => sourceScaledPolynomialMoment M P r /
      sourcePolynomialMassNormalizer M P r) atTop
      (𝓝 (polynomialSignedTreeCoefficient μ G P)) := by
  classical
  have hlim : Tendsto (fun r => ∑ ρ : PolynomialChoice P,
      polynomialChoiceCoeff P ρ *
        (sourceScaledMoment M (polynomialChoiceMonomial P ρ) r /
          sourceScaledMassNormalizer M (polynomialChoiceMonomial P ρ) r)) atTop
      (𝓝 (∑ ρ : PolynomialChoice P, polynomialChoiceCoeff P ρ *
        signedTreeCoefficient μ G (polynomialChoiceMonomial P ρ))) := by
    apply tendsto_finsetSum
    intro ρ hρ
    exact (hmono ρ).const_mul (polynomialChoiceCoeff P ρ)
  rw [← polynomialSignedTreeCoefficient_eq_sum μ G P hinner houter] at hlim
  apply hlim.congr'
  filter_upwards [] with r
  exact (sourceScaledPolynomial_ratio_eq_sum M P hsum hint r).symm

/-- Printed signed little-`o` form of an arbitrary-polynomial ratio limit. -/
theorem source_scaled_polynomial_isLittleO_of_tendsto (M : SourceModelData)
    (μ : Measure (Fin M.d → ℝ)) (G : (Fin M.d → ℝ) → ℝ)
    {ι : Type} [Fintype ι] (P : ι → SourcePolynomial M.d)
    (hpos : ∀ᶠ r : ℝ in atTop, 0 < sourcePolynomialMassNormalizer M P r)
    (hlim : Tendsto (fun r => sourceScaledPolynomialMoment M P r /
      sourcePolynomialMassNormalizer M P r) atTop
      (𝓝 (polynomialSignedTreeCoefficient μ G P))) :
    (fun r => sourceScaledPolynomialMoment M P r -
      polynomialSignedTreeCoefficient μ G P * sourcePolynomialMassNormalizer M P r)
      =o[atTop] sourcePolynomialMassNormalizer M P := by
  exact isLittleO_of_tendsto_div (polynomialSignedTreeCoefficient μ G P) hpos hlim

/-- **Conditional stable Theorem I.5.21 for arbitrary real polynomials.** The
conclusion is on the actual scaled `MvPolynomial` expectation at `M.cutLaw r`.
All percolation inputs remain the documented monomial predecessor steps. -/
theorem source_stable_scaled_polynomial_tendsto_of_I544 (M : SourceModelData)
    (μ : Measure (Fin M.d → ℝ)) (B : Set (Fin M.d → ℝ))
    (G : (Fin M.d → ℝ) → ℝ) {α : ℝ} (hα : 0 < α)
    (F' : RadialCoeff M.d)
    (D : ∀ {κ : Type} [Fintype κ] (Q : κ → Monomial M.d),
      Analysis.RVPosData (sourceUnscaledNormalizer M Q) (stableIndex M.d α Q))
    (hderiv : ∀ {κ : Type} [Fintype κ] (Q : κ → Monomial M.d)
      (x : ℝ), 0 < x → HasDerivAt (sourceInductionMoment M Q) (F' Q x) x)
    (hI527 : ∀ {κ : Type} [Fintype κ] (Q : κ → Monomial M.d),
      ∃ C : ℝ, ∀ᶠ r : ℝ in atTop,
        |sourceInductionMoment M Q r| ≤ C * sourceUnscaledNormalizer M Q r)
    (hBoundary : ∀ {κ : Type} [Fintype κ] (Q : κ → Monomial M.d),
      IsBoundary Q → Tendsto
        (fun r => sourceInductionMoment M Q r / sourceUnscaledNormalizer M Q r)
        atTop (𝓝 (signedTreeCoefficient μ G Q)))
    (hI544 : ∀ {κ : Type} [Fintype κ] (Q : κ → Monomial M.d),
      ¬ IsBoundary Q → ∀ A : Coeff M.d,
        HasLowerLimits (sourceInductionMoment M) (sourceUnscaledNormalizer M) A Q →
        Tendsto (fun r => (r * F' Q r - stableSelf M.d α Q * sourceInductionMoment M Q r) /
          sourceUnscaledNormalizer M Q r) atTop
          (𝓝 (stableODEDrive α (ballSplitWeight μ B) A Q)))
    (hTree : StableRecurrence M.d α (signedTreeCoefficient μ G)
      (ballSplitWeight μ B))
    (hσ : ∀ᶠ r : ℝ in atTop, I527.i527Scale M r ≠ 0)
    {ι : Type} [Fintype ι] (P : ι → SourcePolynomial M.d)
    (hsum : ∀ r : ℝ, ∀ᵐ ω ∂(M.cutLaw r), ∀ ρ : PolynomialChoice P,
      Summable (scaledClusterMonomialSummand M (I527.i527Scale M r)
        (polynomialChoiceMonomial P ρ) ω))
    (hint : ∀ (r : ℝ) (ρ : PolynomialChoice P),
      Integrable (scaledClusterMonomial M (I527.i527Scale M r)
        (polynomialChoiceMonomial P ρ)) (M.cutLaw r))
    (hinner : ∀ t : RTree ι, RTree.FullyLabelled t →
      TreeExpansionInnerIntegrable μ (fun v x => G (v - x))
        (fun i => (P i).support) zeroTreeTest (polynomialTreeTest P) t)
    (houter : ∀ t : RTree ι, RTree.FullyLabelled t →
      TreeExpansionOuterIntegrable μ (fun v x => G (v - x))
        (fun i => (P i).support) zeroTreeTest (polynomialTreeTest P) t) :
    Tendsto (fun r => sourceScaledPolynomialMoment M P r /
      sourcePolynomialMassNormalizer M P r) atTop
      (𝓝 (polynomialSignedTreeCoefficient μ G P)) := by
  classical
  apply source_scaled_polynomial_tendsto_of_monomial M μ G P hsum hint hinner houter
  intro ρ
  exact source_stable_scaled_monomial_tendsto_of_I544 M μ B G hα F'
    D hderiv hI527 hBoundary hI544 hTree hσ (polynomialChoiceMonomial P ρ)

/-- **Conditional Brownian Theorem I.5.21 for arbitrary real polynomials,**
retaining exactly the zero bridge-degree recurrence of (I.5.46). -/
theorem source_brownian_scaled_polynomial_tendsto_of_I544 (M : SourceModelData)
    (μ : Measure (Fin M.d → ℝ)) (B : Set (Fin M.d → ℝ))
    (G : (Fin M.d → ℝ) → ℝ) (F' : RadialCoeff M.d)
    (D : ∀ {κ : Type} [Fintype κ] (Q : κ → Monomial M.d),
      Analysis.RVPosData (sourceUnscaledNormalizer M Q) (brownianIndex M.d Q))
    (hderiv : ∀ {κ : Type} [Fintype κ] (Q : κ → Monomial M.d)
      (x : ℝ), 0 < x → HasDerivAt (sourceInductionMoment M Q) (F' Q x) x)
    (hI527 : ∀ {κ : Type} [Fintype κ] (Q : κ → Monomial M.d),
      ∃ C : ℝ, ∀ᶠ r : ℝ in atTop,
        |sourceInductionMoment M Q r| ≤ C * sourceUnscaledNormalizer M Q r)
    (hBoundary : ∀ {κ : Type} [Fintype κ] (Q : κ → Monomial M.d),
      IsBoundary Q → Tendsto
        (fun r => sourceInductionMoment M Q r / sourceUnscaledNormalizer M Q r)
        atTop (𝓝 (signedTreeCoefficient μ G Q)))
    (hI544 : ∀ {κ : Type} [Fintype κ] (Q : κ → Monomial M.d),
      ¬ IsBoundary Q → ∀ A : Coeff M.d,
        HasLowerLimits (sourceInductionMoment M) (sourceUnscaledNormalizer M) A Q →
        Tendsto (fun r => (r * F' Q r - brownianSelf M.d Q * sourceInductionMoment M Q r) /
          sourceUnscaledNormalizer M Q r) atTop
          (𝓝 (brownianODEDrive (ballSplitWeight μ B) A Q)))
    (hTree : BrownianRecurrence M.d (signedTreeCoefficient μ G)
      (ballSplitWeight μ B))
    (hσ : ∀ᶠ r : ℝ in atTop, I527.i527Scale M r ≠ 0)
    {ι : Type} [Fintype ι] (P : ι → SourcePolynomial M.d)
    (hsum : ∀ r : ℝ, ∀ᵐ ω ∂(M.cutLaw r), ∀ ρ : PolynomialChoice P,
      Summable (scaledClusterMonomialSummand M (I527.i527Scale M r)
        (polynomialChoiceMonomial P ρ) ω))
    (hint : ∀ (r : ℝ) (ρ : PolynomialChoice P),
      Integrable (scaledClusterMonomial M (I527.i527Scale M r)
        (polynomialChoiceMonomial P ρ)) (M.cutLaw r))
    (hinner : ∀ t : RTree ι, RTree.FullyLabelled t →
      TreeExpansionInnerIntegrable μ (fun v x => G (v - x))
        (fun i => (P i).support) zeroTreeTest (polynomialTreeTest P) t)
    (houter : ∀ t : RTree ι, RTree.FullyLabelled t →
      TreeExpansionOuterIntegrable μ (fun v x => G (v - x))
        (fun i => (P i).support) zeroTreeTest (polynomialTreeTest P) t) :
    Tendsto (fun r => sourceScaledPolynomialMoment M P r /
      sourcePolynomialMassNormalizer M P r) atTop
      (𝓝 (polynomialSignedTreeCoefficient μ G P)) := by
  classical
  apply source_scaled_polynomial_tendsto_of_monomial M μ G P hsum hint hinner houter
  intro ρ
  exact source_brownian_scaled_monomial_tendsto_of_I544 M μ B G F'
    D hderiv hI527 hBoundary hI544 hTree hσ (polynomialChoiceMonomial P ρ)

end PercLib.CriticalLRP.I521
