/-
Final corrected-source assembly for Hutchcroft Lemma I.5.6.

The unrestricted printed second-error statement is false.  This module only
assembles the proved theorem with the explicit measurable-vanishing repair,
and its stronger logarithmic-error specialization used later in the paper.
-/
module

public import PercLib.CriticalLRP.Analysis.Lemma_I_5_6_Corrected.Main

/-! # Corrected I.5.6: statement and logarithmic consequence -/

set_option autoImplicit false

@[expose] public section

open Filter Set MeasureTheory Real
open scoped Topology

namespace PercLib.CriticalLRP.Analysis.I56Corrected

/-- **Corrected source assembly for Lemma I.5.6.**  Under exactly the
source ODE and the documented repair `Measurable δ₂` and `δ₂ → 0`, the first
component gives both alternatives of the numbered theorem at a common
sufficiently large initial radius.  The second component gives its
logarithmic specialization with the literal coefficient `A`; positivity of
`A` is derived, not assumed.

The first component is not a replacement-driver interface: `f`, `h`, `δ₁`
and `δ₂` are the original functions in the displayed ODE.  No conclusion or
replacement-driver asymptotic is taken as a premise. -/
theorem lemma_I_5_6_source_corrected {f f' h δ₁ δ₂ : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hhm : Measurable h) (hhrv : RegularlyVaryingAtTop h a)
    (hpos : ∀ᶠ x in atTop, 0 < h x) (hfpos : ∀ x, 0 < x → 0 < f x)
    (hderiv : ∀ x, 0 < x → HasDerivAt f (f' x) x)
    (hδ₁ : IsLogErrorFunction δ₁) (hδ₂m : Measurable δ₂)
    (hδ₂0 : Tendsto δ₂ atTop (𝓝 0))
    (hode : ∀ x, 0 < x →
      f' x = ((1 - δ₁ x) * a * f x + (1 - δ₂ x) * h x) / x) :
    (∃ r₀ : ℝ, 0 < r₀ ∧
      (∀ x y : ℝ, r₀ ≤ x → x ≤ y →
        IntervalIntegrable (fun s => h s / s ^ (a + 1)) volume x y) ∧
      ((¬ LogarithmicallyIntegrable (fun r => h r / r ^ a)) →
        Tendsto (fun r => f r / (r ^ a * ∫ s in r₀..r, h s / s ^ (a + 1)))
          atTop (𝓝 1)) ∧
      (LogarithmicallyIntegrable (fun r => h r / r ^ a) →
        ∃ A : ℝ, 0 < A ∧ Tendsto (fun r => f r / r ^ a) atTop (𝓝 A))) ∧
    (∀ {A : ℝ}, Tendsto (fun r => h r / (A * r ^ a)) atTop (𝓝 1) →
      Tendsto (fun r => f r / (A * r ^ a * Real.log r)) atTop (𝓝 1)) := by
  refine ⟨lemma_I_5_6_corrected ha hhm hhrv hpos hfpos hderiv hδ₁ hδ₂m hδ₂0 hode,
    fun {A} hhA => ?_⟩
  exact lemma_I_5_6_log_corrected ha hhm hhrv hpos hfpos hderiv hδ₁ hδ₂m hδ₂0
    hode hhA

/-- **Logarithmic-error form used downstream of I.5.6.**  If both error
functions are logarithmically integrable error functions in the source's
sense, the second one is measurable and tends to zero.  Hence the corrected
numbered theorem and its logarithmic consequence apply without any further
hypothesis on `δ₂`. -/
theorem lemma_I_5_6_of_logErrors_source {f f' h δ₁ δ₂ : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hhm : Measurable h) (hhrv : RegularlyVaryingAtTop h a)
    (hpos : ∀ᶠ x in atTop, 0 < h x) (hfpos : ∀ x, 0 < x → 0 < f x)
    (hderiv : ∀ x, 0 < x → HasDerivAt f (f' x) x)
    (hδ₁ : IsLogErrorFunction δ₁) (hδ₂ : IsLogErrorFunction δ₂)
    (hode : ∀ x, 0 < x →
      f' x = ((1 - δ₁ x) * a * f x + (1 - δ₂ x) * h x) / x) :
    (∃ r₀ : ℝ, 0 < r₀ ∧
      (∀ x y : ℝ, r₀ ≤ x → x ≤ y →
        IntervalIntegrable (fun s => h s / s ^ (a + 1)) volume x y) ∧
      ((¬ LogarithmicallyIntegrable (fun r => h r / r ^ a)) →
        Tendsto (fun r => f r / (r ^ a * ∫ s in r₀..r, h s / s ^ (a + 1)))
          atTop (𝓝 1)) ∧
      (LogarithmicallyIntegrable (fun r => h r / r ^ a) →
        ∃ A : ℝ, 0 < A ∧ Tendsto (fun r => f r / r ^ a) atTop (𝓝 A))) ∧
    (∀ {A : ℝ}, Tendsto (fun r => h r / (A * r ^ a)) atTop (𝓝 1) →
      Tendsto (fun r => f r / (A * r ^ a * Real.log r)) atTop (𝓝 1)) := by
  exact lemma_I_5_6_source_corrected ha hhm hhrv hpos hfpos hderiv hδ₁
    hδ₂.1.1 hδ₂.2 hode

end PercLib.CriticalLRP.Analysis.I56Corrected
