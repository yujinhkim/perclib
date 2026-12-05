/-
Conditional I.5.22 development for Ultramath smx9q905o, member m3.
Source: Hutchcroft, *Critical long-range percolation I*, PDF p.81.
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Bounded spatial evaluations on finite measures

These evaluations are the continuous generators used by the moment-method implementation. Their
products include arbitrary finite mixed moments of a random finite measure, including total-mass
moments through the constant test function.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped BoundedContinuousFunction

namespace PercLib.CriticalLRP.I522

/-- Integration of a bounded continuous spatial test function, viewed as a (generally unbounded)
continuous function on the finite-measure carrier. The constant test `1` also records total mass. -/
noncomputable def randomMeasureEvaluation
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (f : E →ᵇ ℝ) : C(FiniteMeasure E, ℝ) where
  toFun μ := ∫ x, f x ∂(μ : Measure E)
  continuous_toFun := FiniteMeasure.continuous_integral_boundedContinuousFunction f

@[simp] theorem randomMeasureEvaluation_apply
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (f : E →ᵇ ℝ) (μ : FiniteMeasure E) :
    randomMeasureEvaluation f μ = ∫ x, f x ∂(μ : Measure E) := rfl

end PercLib.CriticalLRP.I522
