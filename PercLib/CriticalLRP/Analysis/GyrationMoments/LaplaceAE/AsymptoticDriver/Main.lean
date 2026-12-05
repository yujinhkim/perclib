/-
Integrated from member packet `smx9gn1vj/m1` after coordinator source review
and independent strict compilation. The full member-relative source mapping is
retained in this batch's integration documentation. This is PARTIAL support,
not a FULL numbered-row promotion.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.LaplaceAE.StableMoment.Basic

/-!
# The driven ODE with an asymptotic, almost-everywhere driver

Source: T. Hutchcroft, *Critical long-range percolation I: High effective dimension*,
arXiv:2508.18807v1, Lemma I.4.21 and its use in Proposition I.5.14.

`DrivenODEAE.driven_ode_ae` treats an exact equation whose driver is already known
to be regularly varying and eventually positive. The spatial asymptotic ODE in
I.5.18 instead supplies an actual driver whose ratio to a regularly varying model
tends to one. This module makes that transition explicitly. The solution `f` is
allowed to change sign; no every-radius derivative at an attained cutoff radius is
asserted.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace PercLib.CriticalLRP.EvenMoment

open PercLib.CriticalLRP.Analysis

noncomputable section

/-- **Driven a.e. ODE with an asymptotic driver.** If the actual measurable
Driver `h` satisfies `h / H → 1`, where `H` is regularly varying of index `b > a`
and is eventually positive, then the solution of
`f' = (a f + h) / r` almost everywhere satisfies `f ∼ H / (b-a)`.
Only compact absolute continuity and an a.e. derivative are required. -/
theorem driven_ode_ae_of_tendsto_div_one {f h H : ℝ → ℝ} {a b r₀ : ℝ}
    (ha : 0 < a) (hab : a < b) (hr₀ : 0 < r₀)
    (hac : ∀ R, r₀ ≤ R → AbsolutelyContinuousOnInterval f r₀ R)
    (hae : ∀ᵐ t ∂(volume.restrict (Ici r₀)), HasDerivAt f ((a * f t + h t) / t) t)
    (hmeas : Measurable h)
    (hbound : ∀ R, r₀ ≤ R → ∃ C, ∀ s, r₀ ≤ s → s ≤ R → |h s| ≤ C)
    (hH : RegularlyVaryingAtTop H b) (hHpos : ∀ᶠ t in atTop, 0 < H t)
    (hratio : Tendsto (fun r => h r / H r) atTop (𝓝 1)) :
    Tendsto (fun r => f r / (H r / (b - a))) atTop (𝓝 1) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hh : RegularlyVaryingAtTop h b :=
    RegularlyVaryingAtTop.of_tendsto_div_one hH hratio
  have hpos : ∀ᶠ t in atTop, 0 < h t := by
    have hq : ∀ᶠ t in atTop, 0 < h t / H t :=
      hratio.eventually (eventually_gt_nhds zero_lt_one)
    filter_upwards [hq, hHpos] with t ht hHt
    rcases (div_pos_iff.mp ht) with h | h
    · exact h.1
    · linarith
  have hlim : Tendsto (fun r => f r / (h r / (b - a))) atTop (𝓝 1) :=
    driven_ode_ae ha hab hr₀ hac hae hmeas hbound hh hpos
  have hmul : Tendsto
      (fun r => (f r / (h r / (b - a))) * (h r / H r)) atTop (𝓝 1) := by
    simpa using hlim.mul hratio
  apply hmul.congr'
  filter_upwards [hpos, hHpos] with r hr hHr
  field_simp [hr.ne', hHr.ne', hba.ne']

/-- The asymptotic-driver solver also gives regular variation of the solution.
No positivity or nonvanishing assumption on `f` is needed. -/
theorem regularlyVarying_of_driven_ode_ae_of_tendsto_div_one
    {f h H : ℝ → ℝ} {a b r₀ : ℝ}
    (ha : 0 < a) (hab : a < b) (hr₀ : 0 < r₀)
    (hac : ∀ R, r₀ ≤ R → AbsolutelyContinuousOnInterval f r₀ R)
    (hae : ∀ᵐ t ∂(volume.restrict (Ici r₀)), HasDerivAt f ((a * f t + h t) / t) t)
    (hmeas : Measurable h)
    (hbound : ∀ R, r₀ ≤ R → ∃ C, ∀ s, r₀ ≤ s → s ≤ R → |h s| ≤ C)
    (hH : RegularlyVaryingAtTop H b) (hHpos : ∀ᶠ t in atTop, 0 < H t)
    (hratio : Tendsto (fun r => h r / H r) atTop (𝓝 1)) :
    RegularlyVaryingAtTop f b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hscale : RegularlyVaryingAtTop (fun r => H r / (b - a)) b := by
    constructor
    · filter_upwards [hH.1] with r hr
      exact div_ne_zero hr hba.ne'
    · intro l hl
      apply (hH.2 l hl).congr'
      filter_upwards [hH.1] with r hr
      field_simp [hr, hba.ne']
  exact RegularlyVaryingAtTop.of_tendsto_div_one hscale
    (driven_ode_ae_of_tendsto_div_one ha hab hr₀ hac hae hmeas hbound hH hHpos hratio)

/-- The asymptotic-driver solver derives eventual positivity of the possibly
signed solution from positivity of the model driver and `b > a`. -/
theorem eventually_pos_of_driven_ode_ae_of_tendsto_div_one
    {f h H : ℝ → ℝ} {a b r₀ : ℝ}
    (ha : 0 < a) (hab : a < b) (hr₀ : 0 < r₀)
    (hac : ∀ R, r₀ ≤ R → AbsolutelyContinuousOnInterval f r₀ R)
    (hae : ∀ᵐ t ∂(volume.restrict (Ici r₀)), HasDerivAt f ((a * f t + h t) / t) t)
    (hmeas : Measurable h)
    (hbound : ∀ R, r₀ ≤ R → ∃ C, ∀ s, r₀ ≤ s → s ≤ R → |h s| ≤ C)
    (hH : RegularlyVaryingAtTop H b) (hHpos : ∀ᶠ t in atTop, 0 < H t)
    (hratio : Tendsto (fun r => h r / H r) atTop (𝓝 1)) :
    ∀ᶠ r in atTop, 0 < f r := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hlim := driven_ode_ae_of_tendsto_div_one ha hab hr₀ hac hae hmeas hbound hH hHpos hratio
  have hq : ∀ᶠ r in atTop, 0 < f r / (H r / (b - a)) :=
    hlim.eventually (eventually_gt_nhds zero_lt_one)
  filter_upwards [hq, hHpos] with r hr hHr
  rcases (div_pos_iff.mp hr) with h | h
  · exact h.1
  · have : 0 < H r / (b - a) := div_pos hHr hba
    linarith

end
end PercLib.CriticalLRP.EvenMoment

#print axioms PercLib.CriticalLRP.EvenMoment.driven_ode_ae_of_tendsto_div_one
#print axioms PercLib.CriticalLRP.EvenMoment.regularlyVarying_of_driven_ode_ae_of_tendsto_div_one
#print axioms PercLib.CriticalLRP.EvenMoment.eventually_pos_of_driven_ode_ae_of_tendsto_div_one
