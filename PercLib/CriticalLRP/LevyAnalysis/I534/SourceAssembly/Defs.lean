/-
Integration source:
`.ultramath/smx9xhkmx/m7/src/PercLib/CriticalLRP/LevyAnalysis/I534/SourceAssembly/Defs.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Remaining source/maths inputs stay explicit at their conditional scope.
-/

/-
Conditional source assembly for Lemma I.5.34: real tests and stable Green data.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.I534.Brownian.Assembly
public import PercLib.CriticalLRP.LevyAnalysis.I534.StableGreen.Basic

/-! Real-test moments and the actual stable Green kernel for Lemma I.5.34. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace PercLib.CriticalLRP.Orchestration.I534SourceAssembly

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.LevyAnalysis.I535
open PercLib.CriticalLRP.LevyAnalysis.I535.SourceSpace

set_option autoImplicit false

variable {E : Type*} [MeasurableSpace E] [TopologicalSpace E]

/-- The nonnegative source test obtained by taking the absolute value of a real
continuous compactly supported test. -/
def absSourceTest (φ : E → ℝ) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) : I111.SourceTest E where
  toFun x := ‖φ x‖₊
  continuous_toFun := hφ.nnnorm
  hasCompactSupport_toFun := by
    simpa only [Function.comp_def] using
      (HasCompactSupport.comp_left hφc (g := fun r : ℝ => ‖r‖₊) nnnorm_zero)

/-- The literal nonnegative extended-real canonical moment of
`|μ[φ]|^p`.  Using a lintegral avoids assigning the Bochner junk value zero to
an infinite moment. -/
def realAbsTestMoment (N : Measure (I111.ExcursionCarrier E))
    (φ : E → ℝ) (p : ℕ) : ℝ≥0∞ :=
  ∫⁻ m, ENNReal.ofReal (|∫ x, φ x ∂m.1| ^ p) ∂N

/-- The translation kernel associated with the actual real source-stable Green
representative. -/
def stableGreenKernel {d : ℕ} (S : SourceNormData d) [Nonempty (Fin d)]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
  fun x y => ENNReal.ofReal (stableGreenEReal S hα hα2 (x - y))

end PercLib.CriticalLRP.Orchestration.I534SourceAssembly

end
