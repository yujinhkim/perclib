/-
Coordinator development on production revision 22cae2928f5a5f22e28640707b0082c860f61f06.
-/
module

public import PercLib.CriticalLRP.Analysis.DecisionTree.AdaptivePlan.FiniteKL

/-!
# The canonical adaptive KL bound by expected queried weight at finite depth
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace LRP.AdaptivePlan

open LRP.Tree LRP.Window

variable {V : Type*} [Countable V]

/-- At every finite depth, the source's conditional KL chain and Lemma 3.3 bound the actual
canonical answer-law divergence by an expected total weight of queried edges. No finite vertex
type or summability assumption is imposed. -/
theorem klDiv_ans_le_expectedQueryWeight (J : Sym2 V → ℝ) (β₁ β₂ : ℝ)
    (T : DecisionTree (Sym2 V)) (e₀ : Sym2 V)
    (hT : ∀ L, T.step L ≠ none) (hNR : NonRepeating T)
    (hJ : ∀ e, 0 < J e) (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂) (n : ℕ) :
    InformationTheory.klDiv
      ((PercLib.CriticalLRP.longRangeMeasure J (fun e => hJ e |>.le) ⟨β₁, hβ₁.le⟩).map
        (fun ω : PercLib.CriticalLRP.Config V => ans (toQueryPlan T e₀) (bitOf ω) n))
      ((PercLib.CriticalLRP.longRangeMeasure J (fun e => hJ e |>.le)
          ⟨β₂, (hβ₁.trans_le hβ).le⟩).map
        (fun ω : PercLib.CriticalLRP.Config V => ans (toQueryPlan T e₀) (bitOf ω) n)) ≤
      ENNReal.ofReal (((β₂ - β₁) ^ 2 / (2 * β₁)) *
        ∑ i ∈ Finset.range n, ∑ y : Fin i → Bool,
          prefMass J β₁ (toQueryPlan T e₀) i y * J (toQueryPlan T e₀ i y)) := by
  have hβ₂ : 0 < β₂ := hβ₁.trans_le hβ
  rw [klDiv_ans_eq_klPath J β₁ β₂ T e₀ hT hNR hJ hβ₁ hβ₂]
  apply ENNReal.ofReal_le_ofReal
  rw [klPath_eq_sum hJ hβ₁ hβ₂]
  have hstep : ∀ i : ℕ, ∀ y : Fin i → Bool,
      prefMass J β₁ (toQueryPlan T e₀) i y *
        bkl (bem J β₁ (toQueryPlan T e₀ i y) true)
          (bem J β₂ (toQueryPlan T e₀ i y) true) ≤
      prefMass J β₁ (toQueryPlan T e₀) i y *
        ((β₂ - β₁) ^ 2 / (2 * β₁) * J (toQueryPlan T e₀ i y)) := by
    intro i y
    have he := bkl_openProb_le_min (J := J) (β₁ := β₁) (β₂ := β₂)
      (e := toQueryPlan T e₀ i y) (hJ _) hβ₁ hβ
    calc
      _ ≤ prefMass J β₁ (toQueryPlan T e₀) i y *
          ((β₂ - β₁) ^ 2 * J (toQueryPlan T e₀ i y) / (2 * β₁)) := by
        apply mul_le_mul_of_nonneg_left _ (prefMass_pos hJ hβ₁ i y).le
        simpa only [bem, ite_true] using he
      _ = _ := by ring
  calc
    (∑ i ∈ Finset.range n, ∑ y : Fin i → Bool,
        prefMass J β₁ (toQueryPlan T e₀) i y *
          bkl (bem J β₁ (toQueryPlan T e₀ i y) true)
            (bem J β₂ (toQueryPlan T e₀ i y) true)) ≤
        ∑ i ∈ Finset.range n, ∑ y : Fin i → Bool,
          prefMass J β₁ (toQueryPlan T e₀) i y *
            ((β₂ - β₁) ^ 2 / (2 * β₁) * J (toQueryPlan T e₀ i y)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun y _ => hstep i y
    _ = ((β₂ - β₁) ^ 2 / (2 * β₁)) *
        ∑ i ∈ Finset.range n, ∑ y : Fin i → Bool,
          prefMass J β₁ (toQueryPlan T e₀) i y * J (toQueryPlan T e₀ i y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring

#print axioms LRP.AdaptivePlan.klDiv_ans_le_expectedQueryWeight

end LRP.AdaptivePlan
