/-
Coordinator development on production revision fb2a075f08764b93605e145ad140733a2750a850.
-/
module
public import PercLib.CriticalLRP.Analysis.DecisionTree.Revealment.BudgetFibre
public import PercLib.CriticalLRP.Analysis.DecisionTree.AdaptivePlan.StreamKL
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.ClusterDecides.RevealmentBound

/-! # The finite adaptive KL bound in canonical revealment form
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

namespace LRP.ClusterReplay.AdaptiveSequence.StreamKL

open MeasureTheory Set
open LRP.ClusterReveal
open LRP.Tree LRP.Window LRP.ClusterReplay.RevealmentCharge
open scoped ENNReal NNReal

variable {V : Type*} [Countable V]

/-- The real expected query weight converted directly into canonical weighted revealment. -/
theorem ofReal_budget_eq_revealment (T : DecisionTree (Sym2 V))
    (hNR : NonRepeating T) (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) (n : ℕ) :
    ENNReal.ofReal (budget T J hJ β n) =
      ∑' e : Sym2 V, ENNReal.ofReal (J e) *
        PercLib.CriticalLRP.longRangeMeasure J hJ β (RevSet T n e) :=
  ofReal_budget_eq_tsum_revSet hNR J hJ β n

/-- The quadratic conditional-KL bound in the exact measured edge-step and revealment form. -/
theorem ofReal_klStream_le_revealment (T : DecisionTree (Sym2 V))
    (hNR : NonRepeating T) (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (hJpos : ∀ e, 0 < J e)
    {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂) (n : ℕ) :
    ENNReal.ofReal (klStream T J hJ β₁ β₂ n) ≤
      ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) *
        ∑' e : Sym2 V, ENNReal.ofReal (J e) *
          PercLib.CriticalLRP.longRangeMeasure J hJ β₁ (RevSet T n e) := by
  calc
    ENNReal.ofReal (klStream T J hJ β₁ β₂ n)
        ≤ ENNReal.ofReal ((((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) *
            budget T J hJ β₁ n) := by
      apply ENNReal.ofReal_le_ofReal
      exact klStream_le_budget T (freshAlong_of_nonRepeating hNR)
        J hJ hJpos hβ₁ hβ n
    _ = ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) *
        ENNReal.ofReal (budget T J hJ β₁ n) := by
      rw [ENNReal.ofReal_mul (by positivity)]
    _ = _ := by rw [ofReal_budget_eq_tsum_revSet (T := T) (hT := hNR)]

#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_budget_eq_revealment
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_klStream_le_revealment

/-- The finite canonical KL/revealment bound, specialized to the cluster exploration. -/
theorem ofReal_replay_klStream_le_clusterTail {V : Type*} [Countable V] [Encodable V]
    [DecidableEq V] [Encodable (Sym2 V)] [Infinite V]
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (hJpos : ∀ e, 0 < J e)
    {β₁ β₂ : ℝ≥0} {A : ℝ≥0∞} (hA : ∀ v : V,
      LRP.ClusterReplay.RevealmentCharge.Budget.weightAtE LRP.ClusterReveal.lftSym
        LRP.ClusterReveal.rgtSym J v = A)
    (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂) {n : ℕ} (hn : 1 ≤ n) (root : V) (k : ℕ) :
    ENNReal.ofReal (klStream (LRP.ClusterReplay.replayTree
      LRP.ClusterReveal.lftSym LRP.ClusterReveal.rgtSym n root) J hJ β₁ β₂ k) ≤
      ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) * A *
        ∑ j ∈ Finset.Icc 1 n, PercLib.CriticalLRP.longRangeMeasure J hJ β₁
          {ω : PercLib.CriticalLRP.Config V |
            (j : ℝ≥0∞) ≤ min (n : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω root)} := by
  have hNR := LRP.ClusterReplay.RevealmentCharge.nonRepeating_replayTree lftSym rgtSym n root
  calc
    _ ≤ ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) *
          ∑' e : Sym2 V, ENNReal.ofReal (J e) *
            PercLib.CriticalLRP.longRangeMeasure J hJ β₁
              (RevSet (LRP.ClusterReplay.replayTree lftSym rgtSym n root) k e) :=
      ofReal_klStream_le_revealment _ hNR J hJ hJpos hβ₁ hβ k
    _ ≤ ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) * (A *
          ∑ j ∈ Finset.Icc 1 n, PercLib.CriticalLRP.longRangeMeasure J hJ β₁
            {ω : PercLib.CriticalLRP.Config V |
              (j : ℝ≥0∞) ≤ min (n : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω root)}) := by
      exact mul_le_mul_of_nonneg_left
        (LRP.ClusterReplay.RevealmentCharge.Budget.revealment_budget_clusterTail
          (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) n root k J hA hn) (by positivity)
    _ = _ := by rw [mul_assoc]

#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_replay_klStream_le_clusterTail

end LRP.ClusterReplay.AdaptiveSequence.StreamKL
