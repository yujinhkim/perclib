/-
Accepted and independently rebuilt from Ultramath `smx51hdph`, member `m6`.
Production review base `48c5a9ad61eb34bde13a7f05180d9c0381f9c513`;
reviewed scratch source `.ultramath/smx51hdph/m6/LevyTransition/TreeAdapter.lean`.

Adapter from the explicitly constructed cutoff Levy densities to the production
stopped-kernel and spatial-tree scaling theorems.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.LevyTransition.Scaling
public import PercLib.CriticalLRP.Analysis.TreeRecurrence.Scaling

/-!
# Source transition scaling instantiated

The explicitly constructed RN representatives discharge the generic process-scaling
premise for the `α < 2` family. Absolute continuity of the unit-cutoff marginals remains
a separate explicit premise of `withDensity_piLamDensity`; the algebraic representative
identity alone does not assert the corresponding source-density interpretation.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex
open scoped ENNReal NNReal Topology Pointwise BigOperators

namespace PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.TreeRecurrence

/-- The production stopped-kernel substitution, now driven by the explicit source densities
rather than by a `hprocess` hypothesis. -/
theorem stoppedKernel_eq_piLamDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) (x : E) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-t) * piOneDensity μ hα hα2 t x) =
      lam ^ ((finrank ℝ E : ℝ) - α) *
        ∫ s in Ioi (0 : ℝ), Real.exp (-(lam ^ (-α)) * s) *
          piLamDensity μ hα hα2 lam s (lam • x) := by
  have h := stoppedKernel_eq_of_transition_scaling
    (piLamDensity μ hα hα2) α lam hlam x (fun t y => by
      rw [piLamDensity_one]
      exact piOneDensity_eq_piLamDensity μ hα hα2 hlam t y)
  simpa only [piLamDensity_one] using h

/-- Full production spatial-tree/Haar/stopped-clock scaling for the explicit `Π_λ` densities.
The `NeZero d` side condition supplies the nontrivial source vector space. -/
theorem spatialIntegral_stopped_scaling_piLamDensity {d k : ℕ} [NeZero d]
    (G : SimpleGraph (Fin (k + 1))) (hG : G.IsTree)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2)
    (w : Fin k → Fin d → ℕ) (p : ℕ) (hp : ∑ i, monomialDegree (w i) = p) :
    ∀ lam : ℝ, 0 < lam →
      spatialIntegral G (fun x => ∫ t in Ioi (0 : ℝ),
          Real.exp (-t) * piLamDensityOnPi μ hα hα2 1 t x)
        (fun i => coordinateMonomial (w i)) (piLebesgue d k) =
        lam ^ (-(p : ℝ) - α * (k : ℝ)) *
          parametricIntegral G
            (fun lam x => ∫ s in Ioi (0 : ℝ), Real.exp (-(lam ^ (-α)) * s) *
              piLamDensityOnPi μ hα hα2 lam s x)
            (fun i => coordinateMonomial (w i)) (piLebesgue d k) lam := by
  intro lam hlam
  refine spatialIntegral_stopped_scaling_of_transition_scaling G hG
    (piLamDensityOnPi μ hα hα2) w p hp α ?_ lam hlam
  intro lam' hlam' t y
  have h := piOneDensity_eq_piLamDensity μ hα hα2 hlam' t
    ((WithLp.equiv 2 (Fin d → ℝ)).symm y)
  simpa [piLamDensityOnPi, piLamDensity_one] using h

#print axioms stoppedKernel_eq_piLamDensity
#print axioms spatialIntegral_stopped_scaling_piLamDensity

end PercLib.CriticalLRP.LevyAnalysis
