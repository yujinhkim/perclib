/-
Supplementary work for direction C of Proposition I.5.30.
Only new carrier definitions live here; theorems are in `Basic.lean`.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.I530.Brownian.Defs

/-! Carrier definitions for the supplementary I.5.30 stopped-ball analysis. -/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory Metric Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology Pointwise BigOperators ProbabilityTheory

namespace PercLib.CriticalLRP.LevyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The genuine time-indexed Markov kernel `t ↦ 1_B * p_t`, realized by
mapping addition on the product of the unit-ball law and the source transition
kernel. -/
noncomputable def piOneBallTransitionKernel (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) : Kernel ℝ E :=
  ((Kernel.const ℝ (μ.restrict (Metric.closedBall (0 : E) 1)) ×ₖ
    piOneKernel μ hα hα2).map (fun p : E × E => p.1 + p.2))

/-- The positive-time unit-ball/transition mixture with the actual Gamma(2,1)
clock. -/
noncomputable def piOneGammaTwoBallMeasure (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) : Measure E :=
  (piOneBallTransitionKernel μ hα hα2) ∘ₘ gammaTwoTime

/-- A jointly measurable extension by zero of the canonical density of
`1_B * p_t`. On positive times its real representative is exactly
`piOneBallFourierDensity`. -/
noncomputable def piOneBallFourierJointDensity (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (t : ℝ) (x : E) : ℝ≥0∞ :=
  if 0 < t then ENNReal.ofReal
    (piOneBallFourierDensity μ hα hα2 t.toNNReal x) else 0

end PercLib.CriticalLRP.LevyAnalysis
