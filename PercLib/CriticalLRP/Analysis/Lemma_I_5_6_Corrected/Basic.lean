/-
Source-fidelity audit for Hutchcroft Lemma I.5.6 (arXiv:2508.18807v1).
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480.

The printed statement omits a hypothesis on the second error.  This module
exports the corrected two-error theorem under the explicitly added measurable
vanishing-error reading; it adds no definitions.
-/
module

public import PercLib.CriticalLRP.Analysis.Lemma_I_5_6_Driver.Driver

/-! # Corrected two-error form of Lemma I.5.6 -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

@[expose] public section

open Filter Set MeasureTheory Real
open scoped Topology

namespace PercLib.CriticalLRP.Analysis.I56Corrected

/-- **Corrected Lemma I.5.6.**  The source functions `f`, `h`, `δ₁` and `δ₂`
are kept literally.  The repair to the printed statement is exactly the pair
`Measurable δ₂` and `Tendsto δ₂ atTop (𝓝 0)`.  The divergent and logarithmically
integrable branches are both included in the conjunction.

This is a direct public wrapper around the checked driver-interface theorem:
no replacement driver, or asymptotic hypothesis about a replacement driver, is
quantified here. -/
theorem lemma_I_5_6_corrected {f f' h δ₁ δ₂ : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hhm : Measurable h) (hhrv : RegularlyVaryingAtTop h a)
    (hpos : ∀ᶠ x in atTop, 0 < h x) (hfpos : ∀ x, 0 < x → 0 < f x)
    (hderiv : ∀ x, 0 < x → HasDerivAt f (f' x) x)
    (hδ₁ : IsLogErrorFunction δ₁) (hδ₂m : Measurable δ₂)
    (hδ₂0 : Tendsto δ₂ atTop (𝓝 0))
    (hode : ∀ x, 0 < x →
      f' x = ((1 - δ₁ x) * a * f x + (1 - δ₂ x) * h x) / x) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      (∀ x y : ℝ, r₀ ≤ x → x ≤ y →
        IntervalIntegrable (fun s => h s / s ^ (a + 1)) volume x y) ∧
      ((¬ LogarithmicallyIntegrable (fun r => h r / r ^ a)) →
        Tendsto (fun r => f r / (r ^ a * ∫ s in r₀..r, h s / s ^ (a + 1)))
          atTop (𝓝 1)) ∧
      (LogarithmicallyIntegrable (fun r => h r / r ^ a) →
        ∃ A : ℝ, 0 < A ∧ Tendsto (fun r => f r / r ^ a) atTop (𝓝 A)) :=
  I56Driver.lemma_I_5_6_of_errors_of_driver ha hhm hhrv hpos hfpos hderiv
    hδ₁ hδ₂m hδ₂0 hode

end PercLib.CriticalLRP.Analysis.I56Corrected
