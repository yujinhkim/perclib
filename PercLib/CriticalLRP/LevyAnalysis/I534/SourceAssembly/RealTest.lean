/-
Integration source:
`.ultramath/smx9xhkmx/m7/src/PercLib/CriticalLRP/LevyAnalysis/I534/SourceAssembly/RealTest.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Remaining source/maths inputs stay explicit at their conditional scope.
-/

/-
Real compactly supported tests for Lemma I.5.34.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.I534.SourceAssembly.Defs

/-! The nonnegative moment formula controls arbitrary real tests. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace PercLib.CriticalLRP.Orchestration.I534SourceAssembly

open PercLib.CriticalLRP.Orchestration

set_option autoImplicit false

variable {E : Type*} [MeasurableSpace E] [TopologicalSpace E]

/-- Pointwise domination by the repeated moment of the absolute-value test.
This uses only the norm inequality for the Bochner integral, not a signed
canonical moment formula or a signed Fubini hypothesis. -/
theorem realAbsTestMoment_le_randomProductMoment
    (N : Measure (I111.ExcursionCarrier E))
    (φ : E → ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (p : ℕ) :
    realAbsTestMoment N φ p ≤
      I111.randomProductMoment N (fun _ : Fin p => absSourceTest φ hφ hφc) := by
  calc
    realAbsTestMoment N φ p =
        ∫⁻ m, (‖∫ x, φ x ∂m.1‖ₑ) ^ p ∂N := by
      unfold realAbsTestMoment
      apply lintegral_congr
      intro m
      rw [ENNReal.ofReal_pow (abs_nonneg _), ← Real.enorm_eq_ofReal_abs]
    _ ≤ ∫⁻ m, (∫⁻ x, ‖φ x‖ₑ ∂m.1) ^ p ∂N := by
      apply lintegral_mono
      intro m
      exact pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) p
    _ = I111.randomProductMoment N
        (fun _ : Fin p => absSourceTest φ hφ hφc) := by
      unfold I111.randomProductMoment
      apply lintegral_congr
      intro m
      simp [I111.testWeight, absSourceTest, enorm_eq_nnnorm]

/-- Convert any proved repeated nonnegative-test factorial estimate into the
literal Lemma I.5.34 estimate for an arbitrary real continuous compactly
supported test.  The finite constant is an actual NNReal. -/
theorem exists_realAbsTestMoment_factorial_bound
    (N : Measure (I111.ExcursionCarrier E))
    (φ : E → ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hbound : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ p : ℕ, 1 ≤ p →
      I111.randomProductMoment N (fun _ : Fin p => absSourceTest φ hφ hφc) ≤
        C ^ p * (p.factorial : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ p : ℕ, 1 ≤ p →
      realAbsTestMoment N φ p ≤ (C : ℝ≥0∞) ^ p * (p.factorial : ℝ≥0∞) := by
  obtain ⟨C, hC, hbound⟩ := hbound
  refine ⟨C.toNNReal, fun p hp => ?_⟩
  calc
    realAbsTestMoment N φ p ≤
        I111.randomProductMoment N (fun _ : Fin p => absSourceTest φ hφ hφc) :=
      realAbsTestMoment_le_randomProductMoment N φ hφ hφc p
    _ ≤ C ^ p * (p.factorial : ℝ≥0∞) := hbound p hp
    _ = (C.toNNReal : ℝ≥0∞) ^ p * (p.factorial : ℝ≥0∞) := by
      rw [ENNReal.coe_toNNReal hC]

end PercLib.CriticalLRP.Orchestration.I534SourceAssembly

end
