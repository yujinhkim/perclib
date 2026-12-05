module

public import PercLib.CriticalLRP.LevyAnalysis.I521.MomentAssembly.SourceDefs

/-!
# Actual cutoff-law monomial capstones for conditional I.5.21

The conclusions concern `sourceScaledMoment` at `M.cutLaw r` and its exact
source normalizer. Every remaining premise is a named preceding proof step;
none asserts a current or final cluster-moment limit.
-/

set_option autoImplicit false
set_option linter.style.longLine false

@[expose] public section

noncomputable section

open MeasureTheory Filter Finset
open scoped BigOperators Topology

namespace PercLib.CriticalLRP.I521

open PercLib.CriticalLRP
open PercLib.CriticalLRP.Orchestration

/-- **Conditional stable I.5.21 for actual scaled cluster monomials.** The
inputs are, respectively: source regular variation, differentiability and the
normalized I.5.27 domination, the I.4.20/I.5.14 boundary ratios, the folded
I.5.44 derivative drivers, and the signed non-plane tree recurrence following
from I.5.30 plus the arbitrary-edge atlas. No infinite Russo formula or final
cluster limit is assumed here. -/
theorem source_stable_unscaled_monomial_tendsto_of_I544 (M : SourceModelData)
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
      (ballSplitWeight μ B)) :
    ∀ {ι : Type} [Fintype ι] (P : ι → Monomial M.d),
      Tendsto (fun r => sourceInductionMoment M P r / sourceUnscaledNormalizer M P r)
        atTop (𝓝 (signedTreeCoefficient μ G P)) :=
  tendsto_stableRecurrence_of_normalized_derivative hα
    (sourceInductionMoment M) F' (sourceUnscaledNormalizer M)
    (signedTreeCoefficient μ G) (ballSplitWeight μ B)
    D hderiv hI527 hBoundary hI544 hTree

/-- **Conditional Brownian I.5.21 for actual scaled cluster monomials**, with
the exact `q(S)=0` restriction in the tree and percolation recurrences. -/
theorem source_brownian_unscaled_monomial_tendsto_of_I544 (M : SourceModelData)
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
      (ballSplitWeight μ B)) :
    ∀ {ι : Type} [Fintype ι] (P : ι → Monomial M.d),
      Tendsto (fun r => sourceInductionMoment M P r / sourceUnscaledNormalizer M P r)
        atTop (𝓝 (signedTreeCoefficient μ G P)) :=
  tendsto_brownianRecurrence_of_normalized_derivative
    (sourceInductionMoment M) F' (sourceUnscaledNormalizer M)
    (signedTreeCoefficient μ G) (ballSplitWeight μ B)
    D hderiv hI527 hBoundary hI544 hTree

/-- Convert a source-normalized ratio limit to the printed signed
`(tree coefficient ± o(1)) * normalizer` statement. -/
theorem source_unscaled_monomial_isLittleO_of_tendsto (M : SourceModelData)
    {ι : Type} [Fintype ι] (P : ι → Monomial M.d) (b A : ℝ)
    (D : Analysis.RVPosData (sourceUnscaledNormalizer M P) b)
    (hlim : Tendsto
      (fun r => sourceInductionMoment M P r / sourceUnscaledNormalizer M P r)
      atTop (𝓝 A)) :
    (fun r => sourceInductionMoment M P r - A * sourceUnscaledNormalizer M P r) =o[atTop]
      sourceUnscaledNormalizer M P := by
  apply isLittleO_of_tendsto_div A
  · filter_upwards [eventually_ge_atTop D.threshold] with r hr
    exact D.pos_above r hr
  · exact hlim

end PercLib.CriticalLRP.I521
