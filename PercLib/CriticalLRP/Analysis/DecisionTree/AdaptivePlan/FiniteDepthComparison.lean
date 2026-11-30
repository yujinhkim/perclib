/-
# The source's two-intensity event comparison at finite exploration depth

arXiv:2106.06400v3, Theorem 3.1, instantiated at **finite depth** for the canonical adaptive
plan of the checkout, assembled from the repository's own divergence bound.

Feeding `LRP.AdaptivePlan.klDiv_ans_le`

  `klDiv (P₁.map (ans T e₀ · n)) (P₂.map (ans T e₀ · n)) ≤ ofReal ((β₂-β₁)²/(2β₁) · ∑_e J_e Rev)`

into `LRP.KLBern.abs_sub_le_of_klDiv_le` gives

  `|P₁^n(A) - P₂^n(A)|² ≤ |β₁-β₂|²/min{β₁,β₂} · max{P₁^n(A), P₂^n(A)} · ∑_e J_e Rev_{β₁}(T,e)`

— the source's display, with `min{β₁,β₂} = β₁` because the repository's bound is stated for
`β₁ ≤ β₂`, and with the `2` of the two-point Pinsker exactly cancelling the `1/2` in
`(β₂-β₁)²/(2β₁)`.

**Scope.**  `A` is an event determined by the first `n` answers, i.e. a measurable subset of
`Fin n → Bool`.  Nothing here says anything about an event of the whole infinite answer
stream; that step is *not* taken (see `REPORT.md`).
-/
module
public import Mathlib
public import PercLib.CriticalLRP.CountableProduct.Marks
public import PercLib.CriticalLRP.Analysis.DecisionTree.AdaptivePlan.FiniteKL
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Window.Adaptive
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Entropy.TranscriptKL
public import PercLib.CriticalLRP.Analysis.RelativeEntropy.EventComparison

/-! # Two-intensity comparison at finite answer depth -/

set_option autoImplicit false
set_option linter.hashCommand false

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace LRP
namespace AdaptivePlan

open LRP.Tree LRP.Window

variable {V : Type*} [Countable V] [Fintype V] [DecidableEq V]

/-- **Theorem 3.1 at finite depth.**  For the canonical adaptive answer law of a
non-repeating, everywhere-defined decision tree, the two intensities `β₁ ≤ β₂` predict any
depth-`n` event `A` with probabilities differing by at most the source's bound, whose constant
is `1/min{β₁,β₂} = 1/β₁` times `max` of the two probabilities times the normalised revealment
sum. -/
theorem finite_depth_event_comparison
    (J : Sym2 V → ℝ) (β₁ β₂ : ℝ) (T : DecisionTree (Sym2 V)) (e₀ : Sym2 V)
    (hT : ∀ L, T.step L ≠ none) (hNR : NonRepeating T) (hJ : ∀ e, 0 < J e)
    (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂) (n : ℕ)
    (A : Set (Fin n → Bool)) (hA : MeasurableSet A) :
    ((((PercLib.CriticalLRP.longRangeMeasure J (fun e => hJ e |>.le)
            ⟨β₁, hβ₁.le⟩).map
          (fun ω : PercLib.CriticalLRP.Config V =>
            ans (toQueryPlan T e₀) (bitOf ω) n)) A).toReal -
        (((PercLib.CriticalLRP.longRangeMeasure J (fun e => hJ e |>.le)
            ⟨β₂, (hβ₁.trans_le hβ).le⟩).map
          (fun ω : PercLib.CriticalLRP.Config V =>
            ans (toQueryPlan T e₀) (bitOf ω) n)) A).toReal) ^ 2
      ≤ ((β₂ - β₁) ^ 2 / β₁) *
          max
            (((PercLib.CriticalLRP.longRangeMeasure J (fun e => hJ e |>.le)
                ⟨β₁, hβ₁.le⟩).map
              (fun ω : PercLib.CriticalLRP.Config V =>
                ans (toQueryPlan T e₀) (bitOf ω) n)) A).toReal
            (((PercLib.CriticalLRP.longRangeMeasure J (fun e => hJ e |>.le)
                ⟨β₂, (hβ₁.trans_le hβ).le⟩).map
              (fun ω : PercLib.CriticalLRP.Config V =>
                ans (toQueryPlan T e₀) (bitOf ω) n)) A).toReal *
          ∑ e, J e * rev J β₁ (toQueryPlan T e₀) n e := by
  classical
  set β₁' : NNReal := ⟨β₁, hβ₁.le⟩ with hβ₁'
  set β₂' : NNReal := ⟨β₂, (hβ₁.trans_le hβ).le⟩ with hβ₂'
  set P : Measure (Fin n → Bool) :=
    (PercLib.CriticalLRP.longRangeMeasure J (fun e => hJ e |>.le) β₁').map
      (fun ω : PercLib.CriticalLRP.Config V => ans (toQueryPlan T e₀) (bitOf ω) n) with hP
  set Q : Measure (Fin n → Bool) :=
    (PercLib.CriticalLRP.longRangeMeasure J (fun e => hJ e |>.le) β₂').map
      (fun ω : PercLib.CriticalLRP.Config V => ans (toQueryPlan T e₀) (bitOf ω) n) with hQ
  set S : ℝ := ∑ e, J e * rev J β₁ (toQueryPlan T e₀) n e with hS
  have hPprob : IsProbabilityMeasure P := by
    rw [hP]
    exact inferInstance
  have hQprob : IsProbabilityMeasure Q := by
    rw [hQ]
    exact inferInstance
  have hSnn : 0 ≤ S := by
    rw [hS]
    exact Finset.sum_nonneg fun e _ => mul_nonneg (hJ e).le (rev_nonneg hJ hβ₁ n e)
  have hc : (0 : ℝ) ≤ (β₂ - β₁) ^ 2 / (2 * β₁) * S :=
    mul_nonneg (div_nonneg (sq_nonneg _) (by linarith)) hSnn
  have hbound := klDiv_ans_le J β₁ β₂ T e₀ hT hNR hJ hβ₁ hβ n
  rw [← hβ₁', ← hβ₂', ← hP, ← hQ, ← hS] at hbound
  have hmain := @KLBern.abs_sub_le_of_klDiv_le _ _ P Q hPprob hQprob A hA _ hc hbound
  refine le_trans hmain (le_of_eq ?_)
  field_simp

set_option linter.hashCommand false in
#print axioms LRP.AdaptivePlan.finite_depth_event_comparison

end AdaptivePlan
end LRP
