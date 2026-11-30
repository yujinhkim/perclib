/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Coordinator assembly of focused, independently elaborated proof components.
-/

module
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Window.Adaptive

/-! # The adaptive answer stream, reconstructed one query at a time -/

set_option autoImplicit false
@[expose] public section
namespace LRP.ClusterReplay.AdaptiveSequence

open LRP.Tree

variable {E : Type*}

/-- The bit at transcript position `k`, obtained from the prefix through the next step. -/
def seq (T : LRP.Tree.DecisionTree E) (u : E → Bool) (k : ℕ) : Option Bool :=
  ((LRP.Tree.transcriptFrom T u [] (k+1))[k]?).map Prod.snd

/-- At `k`, the next step of the tree yields the actual answer at `k`. -/
theorem seq_of_step_some (T : LRP.Tree.DecisionTree E) (u : E → Bool)
    {k : ℕ} {e : E} (h : T.step (LRP.Tree.transcriptFrom T u [] k) = some e) :
    seq T u k = some (u e) := by
  have hf : ∀ j < k, T.step (LRP.Tree.transcriptFrom T u [] j) ≠ none := by
    intro j hj hstop
    have hstable : LRP.Tree.transcriptFrom T u [] k = LRP.Tree.transcriptFrom T u [] j :=
      LRP.Tree.transcriptFrom_halted T u [] hstop (Nat.le_of_lt hj)
    rw [← hstable] at hstop
    simp_all
  have hl0 := LRP.Tree.transcriptFrom_length_eq_of_not_halted T u [] (k := k) hf
  have hl : (LRP.Tree.transcriptFrom T u [] k).length = k := by
    simpa only [List.length_nil, Nat.zero_add] using hl0
  have hr : k < (LRP.Tree.transcriptFrom T u [] k ++ [(e, u e)]).length := by
    rw [List.length_append, hl]
    simp
  rw [seq, LRP.Tree.transcriptFrom_succ_some T u [] k e h,
    List.getElem?_eq_getElem hr, List.getElem_concat_length hl.symm hr]
  rfl

/-- At a stopping position, querying the next position produces no answer. -/
theorem seq_of_step_none (T : LRP.Tree.DecisionTree E) (u : E → Bool)
    {k : ℕ} (h : T.step (LRP.Tree.transcriptFrom T u [] k) = none) :
    seq T u k = none := by
  rw [seq, LRP.Tree.transcriptFrom_succ_none T u [] k h]
  have hle : (LRP.Tree.transcriptFrom T u [] k).length ≤ k := by
    simpa using LRP.Tree.transcriptFrom_length_le T u [] k
  rw [List.getElem?_eq_none hle]
  rfl

set_option linter.hashCommand false in
#print axioms seq_of_step_some

set_option linter.hashCommand false in
#print axioms seq_of_step_none

end LRP.ClusterReplay.AdaptiveSequence
