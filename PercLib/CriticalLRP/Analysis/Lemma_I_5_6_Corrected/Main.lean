/-
Corrected logarithmic specialization of Hutchcroft Lemma I.5.6.
No positivity premise on the limiting constant is needed: it follows from
positivity of h and the unit asymptotic ratio.
-/
module

public import PercLib.CriticalLRP.Analysis.Lemma_I_5_6_Corrected.Basic

/-! # Corrected logarithmic form of Lemma I.5.6 -/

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

/-- If an eventually positive `h` satisfies `h r / (A * r ^ a) → 1`, then
`0 < A`.  In particular the paper's `h(r) ∼ A r^a` notation already entails
the positivity required by the logarithmic-corollary proof. -/
theorem pos_of_tendsto_div_mul_rpow {h : ℝ → ℝ} {a A : ℝ}
    (hpos : ∀ᶠ r in atTop, 0 < h r)
    (hhA : Tendsto (fun r => h r / (A * r ^ a)) atTop (𝓝 1)) : 0 < A := by
  have hev : ∀ᶠ _r : ℝ in atTop, 0 < A := by
    filter_upwards [hpos, hhA.eventually (eventually_gt_nhds zero_lt_one),
      eventually_gt_atTop (0 : ℝ)] with r hr hratio hr0
    have hden : 0 < A * r ^ a := (div_pos_iff_of_pos_left hr).mp hratio
    have hpow : 0 < r ^ a := Real.rpow_pos_of_pos hr0 a
    by_contra hA
    have hAn : A ≤ 0 := le_of_not_gt hA
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hAn hpow.le)) hden
  rcases hev.exists with ⟨_, hA⟩
  exact hA

/-- **Corrected logarithmic specialization of Lemma I.5.6.**  If
`h(r) ∼ A r^a`, then `f(r) ∼ A r^a log r`.  Unlike the existing lower-level
API, this wrapper derives `0 < A` from the source's positivity and asymptotic
hypotheses rather than adding it as an independent premise. -/
theorem lemma_I_5_6_log_corrected {f f' h δ₁ δ₂ : ℝ → ℝ} {a A : ℝ}
    (ha : 0 < a) (hhm : Measurable h)
    (hhrv : RegularlyVaryingAtTop h a) (hpos : ∀ᶠ x in atTop, 0 < h x)
    (hfpos : ∀ x, 0 < x → 0 < f x)
    (hderiv : ∀ x, 0 < x → HasDerivAt f (f' x) x)
    (hδ₁ : IsLogErrorFunction δ₁) (hδ₂m : Measurable δ₂)
    (hδ₂0 : Tendsto δ₂ atTop (𝓝 0))
    (hode : ∀ x, 0 < x →
      f' x = ((1 - δ₁ x) * a * f x + (1 - δ₂ x) * h x) / x)
    (hhA : Tendsto (fun r => h r / (A * r ^ a)) atTop (𝓝 1)) :
    Tendsto (fun r => f r / (A * r ^ a * Real.log r)) atTop (𝓝 1) := by
  have hA : 0 < A := pos_of_tendsto_div_mul_rpow hpos hhA
  exact I56Driver.lemma_I_5_6_log_of_errors_of_driver ha hA hhm hhrv hpos
    hfpos hderiv hδ₁ hδ₂m hδ₂0 hode hhA

end PercLib.CriticalLRP.Analysis.I56Corrected
