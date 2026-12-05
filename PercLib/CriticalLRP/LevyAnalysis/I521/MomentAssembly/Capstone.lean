module

public import PercLib.CriticalLRP.LevyAnalysis.I521.MomentAssembly.SourceScaling

/-! # Corrected scaled-monomial conditional capstones for I.5.21 -/

set_option autoImplicit false
set_option linter.style.longLine false

@[expose] public section

noncomputable section

open MeasureTheory Filter Finset
open scoped BigOperators Topology

namespace PercLib.CriticalLRP.I521

open PercLib.CriticalLRP
open PercLib.CriticalLRP.Orchestration

/-- **Stable Theorem I.5.21, conditional on the explicitly named upstream
steps.** The conclusion is the actual `x/σ(r)` monomial moment divided by the
mass prefactor, not the unscaled induction ratio. -/
theorem source_stable_scaled_monomial_tendsto_of_I544 (M : SourceModelData)
    (μ : Measure (Fin M.d → ℝ)) (B : Set (Fin M.d → ℝ))
    (G : (Fin M.d → ℝ) → ℝ) {α : ℝ} (hα : 0 < α)
    (F' : RadialCoeff M.d)
    (D : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial M.d),
      Analysis.RVPosData (sourceUnscaledNormalizer M P) (stableIndex M.d α P))
    (hderiv : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial M.d)
      (x : ℝ), 0 < x → HasDerivAt (sourceInductionMoment M P) (F' P x) x)
    (hI527 : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial M.d),
      ∃ C : ℝ, ∀ᶠ r : ℝ in atTop,
        |sourceInductionMoment M P r| ≤ C * sourceUnscaledNormalizer M P r)
    (hBoundary : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial M.d),
      IsBoundary P → Tendsto
        (fun r => sourceInductionMoment M P r / sourceUnscaledNormalizer M P r)
        atTop (𝓝 (signedTreeCoefficient μ G P)))
    (hI544 : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial M.d),
      ¬ IsBoundary P → ∀ A : Coeff M.d,
        HasLowerLimits (sourceInductionMoment M) (sourceUnscaledNormalizer M) A P →
        Tendsto (fun r => (r * F' P r - stableSelf M.d α P * sourceInductionMoment M P r) /
          sourceUnscaledNormalizer M P r) atTop
          (𝓝 (stableODEDrive α (ballSplitWeight μ B) A P)))
    (hTree : StableRecurrence M.d α (signedTreeCoefficient μ G)
      (ballSplitWeight μ B))
    (hσ : ∀ᶠ r : ℝ in atTop, I527.i527Scale M r ≠ 0) :
    ∀ {ι : Type} [Fintype ι] (P : ι → Monomial M.d),
      Tendsto (fun r => sourceScaledMoment M P r / sourceScaledMassNormalizer M P r)
        atTop (𝓝 (signedTreeCoefficient μ G P)) := by
  intro ι _ P
  apply source_scaled_monomial_tendsto_of_unscaled M P _ hσ
  exact source_stable_unscaled_monomial_tendsto_of_I544 M μ B G hα F'
    D hderiv hI527 hBoundary hI544 hTree P

/-- **Brownian Theorem I.5.21 at the same corrected scaled interface.** -/
theorem source_brownian_scaled_monomial_tendsto_of_I544 (M : SourceModelData)
    (μ : Measure (Fin M.d → ℝ)) (B : Set (Fin M.d → ℝ))
    (G : (Fin M.d → ℝ) → ℝ) (F' : RadialCoeff M.d)
    (D : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial M.d),
      Analysis.RVPosData (sourceUnscaledNormalizer M P) (brownianIndex M.d P))
    (hderiv : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial M.d)
      (x : ℝ), 0 < x → HasDerivAt (sourceInductionMoment M P) (F' P x) x)
    (hI527 : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial M.d),
      ∃ C : ℝ, ∀ᶠ r : ℝ in atTop,
        |sourceInductionMoment M P r| ≤ C * sourceUnscaledNormalizer M P r)
    (hBoundary : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial M.d),
      IsBoundary P → Tendsto
        (fun r => sourceInductionMoment M P r / sourceUnscaledNormalizer M P r)
        atTop (𝓝 (signedTreeCoefficient μ G P)))
    (hI544 : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial M.d),
      ¬ IsBoundary P → ∀ A : Coeff M.d,
        HasLowerLimits (sourceInductionMoment M) (sourceUnscaledNormalizer M) A P →
        Tendsto (fun r => (r * F' P r - brownianSelf M.d P * sourceInductionMoment M P r) /
          sourceUnscaledNormalizer M P r) atTop
          (𝓝 (brownianODEDrive (ballSplitWeight μ B) A P)))
    (hTree : BrownianRecurrence M.d (signedTreeCoefficient μ G)
      (ballSplitWeight μ B))
    (hσ : ∀ᶠ r : ℝ in atTop, I527.i527Scale M r ≠ 0) :
    ∀ {ι : Type} [Fintype ι] (P : ι → Monomial M.d),
      Tendsto (fun r => sourceScaledMoment M P r / sourceScaledMassNormalizer M P r)
        atTop (𝓝 (signedTreeCoefficient μ G P)) := by
  intro ι _ P
  apply source_scaled_monomial_tendsto_of_unscaled M P _ hσ
  exact source_brownian_unscaled_monomial_tendsto_of_I544 M μ B G F'
    D hderiv hI527 hBoundary hI544 hTree P

end PercLib.CriticalLRP.I521
