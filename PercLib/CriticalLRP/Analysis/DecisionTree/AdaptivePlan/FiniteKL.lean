/-
Coordinator development on production revision 22cae2928f5a5f22e28640707b0082c860f61f06.
-/
module

public import PercLib.CriticalLRP.Analysis.DecisionTree.AdaptivePlan.CanonicalFibre
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Entropy.TranscriptEntropy

/-!
# Conditional KL for a faithful infinite-root adaptive plan

The finite-dimensional `klDiv` of the actual canonical answer law is the elementary `klPath` of
`TranscriptKL`. On finite vertices, the existing conditional chain therefore applies without
adding an entropy-bound hypothesis. Weighted-infinite-edge revealment normalization is not claimed.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace LRP.AdaptivePlan

open LRP.Tree LRP.Window

variable {V : Type*} [Countable V]

/-- The exact finite-dimensional KL divergence of the actual canonical adaptive answer law. -/
theorem klDiv_ans_eq_klPath (J : Sym2 V → ℝ) (β₁ β₂ : ℝ) (T : DecisionTree (Sym2 V))
    (e₀ : Sym2 V) (hT : ∀ L, T.step L ≠ none) (hNR : NonRepeating T)
    (hJ : ∀ e, 0 < J e) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (n : ℕ) :
    InformationTheory.klDiv
      ((PercLib.CriticalLRP.longRangeMeasure J (fun e => hJ e |>.le) ⟨β₁, hβ₁.le⟩).map
        (fun ω : PercLib.CriticalLRP.Config V => ans (toQueryPlan T e₀) (bitOf ω) n))
      ((PercLib.CriticalLRP.longRangeMeasure J (fun e => hJ e |>.le) ⟨β₂, hβ₂.le⟩).map
        (fun ω : PercLib.CriticalLRP.Config V => ans (toQueryPlan T e₀) (bitOf ω) n)) =
      ENNReal.ofReal (klPath J β₁ β₂ (toQueryPlan T e₀) n) := by
  rw [answerLaw_eq_diracSum J β₁ T e₀ hT hNR hJ hβ₁,
    answerLaw_eq_diracSum J β₂ T e₀ hT hNR hJ hβ₂]
  rw [KLFin.klDiv_diracSum_of_sum_eq]
  · rfl
  · intro x
    exact wordMass_pos J β₂ (toQueryPlan T e₀) hJ hβ₂ x
  · exact sum_wordMass J β₁ (toQueryPlan T e₀) hJ hβ₁ n
  · exact sum_wordMass J β₂ (toQueryPlan T e₀) hJ hβ₂ n

section Finite

variable [Fintype V] [DecidableEq V]

/-- The source-oriented bound at every finite depth of the canonical adaptive answer law. -/
theorem klDiv_ans_le (J : Sym2 V → ℝ) (β₁ β₂ : ℝ) (T : DecisionTree (Sym2 V))
    (e₀ : Sym2 V) (hT : ∀ L, T.step L ≠ none) (hNR : NonRepeating T)
    (hJ : ∀ e, 0 < J e) (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂) (n : ℕ) :
    InformationTheory.klDiv
      ((PercLib.CriticalLRP.longRangeMeasure J (fun e => hJ e |>.le) ⟨β₁, hβ₁.le⟩).map
        (fun ω : PercLib.CriticalLRP.Config V => ans (toQueryPlan T e₀) (bitOf ω) n))
      ((PercLib.CriticalLRP.longRangeMeasure J (fun e => hJ e |>.le) ⟨β₂, (hβ₁.trans_le hβ).le⟩).map
        (fun ω : PercLib.CriticalLRP.Config V => ans (toQueryPlan T e₀) (bitOf ω) n)) ≤
      ENNReal.ofReal (((β₂ - β₁) ^ 2 / (2 * β₁)) *
        ∑ e, J e * rev J β₁ (toQueryPlan T e₀) n e) := by
  classical
  have hβ₂ : 0 < β₂ := hβ₁.trans_le hβ
  rw [klDiv_ans_eq_klPath J β₁ β₂ T e₀ hT hNR hJ hβ₁ hβ₂]
  apply ENNReal.ofReal_le_ofReal
  exact LRP.kl_le_unconditional (σ := toQueryPlan T e₀) hJ hβ₁ hβ n

end Finite

set_option linter.hashCommand false in
#print axioms LRP.AdaptivePlan.klDiv_ans_eq_klPath

set_option linter.hashCommand false in
#print axioms LRP.AdaptivePlan.klDiv_ans_le

end LRP.AdaptivePlan
