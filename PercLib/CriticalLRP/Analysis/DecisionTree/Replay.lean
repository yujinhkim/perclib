/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Coordinator assembly of focused, independently elaborated proof components.
-/

module
public import PercLib.CriticalLRP.Analysis.DecisionTree.History

/-! # Replaying canonical cluster history as an adaptive decision tree -/

set_option autoImplicit false
@[expose] public section
namespace LRP.ClusterReplay

open LRP.Reveal LRP.Tree LRP.Reveal.Inf

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Encodable E]

/-- The cap-aware next edge selected by a transcript history. -/
noncomputable def replayTree (lft rgt : E → V) (n : ℕ) (root : V) :
    LRP.Tree.DecisionTree E where
  step L :=
    let st := historyState lft rgt root L
    if n ≤ st.disc.card then none else Inf.nextEdge lft rgt st.disc st.quer

/-- The replay-tree step is the cap-aware canonical next-edge rule. -/
theorem replayTree_step (lft rgt : E → V) (n : ℕ) (root : V) (L : List (E × Bool)) :
    (replayTree lft rgt n root).step L =
      if n ≤ (historyState lft rgt root L).disc.card then none
      else Inf.nextEdge lft rgt (historyState lft rgt root L).disc
        (historyState lft rgt root L).quer := rfl

/-- The replay tree does not repeat an edge, even on an arbitrary recorded list. -/
theorem replayTree_nonRepeating (lft rgt : E → V) (n : ℕ) (root : V) :
    LRP.Tree.NonRepeating (replayTree lft rgt n root) := by
  intro L e he
  rw [replayTree_step] at he
  by_cases hcap : n ≤ (historyState lft rgt root L).disc.card
  · rw [ite_eq_left hcap] at he
    exact False.elim ((Option.some_ne_none e) he.symm)
  · rw [ite_eq_right hcap] at he
    have hfresh := (Inf.nextEdge_isCand he).2
    intro q hq hqfst
    have hmem := mem_history_quer lft rgt root hq
    exact hfresh (by simpa [hqfst] using hmem)

omit [Encodable E] in
/-- Appending a recorded edge performs exactly the corresponding history update. -/
theorem historyState_append (lft rgt : E → V) (root : V)
    (L : List (E × Bool)) (q : E × Bool) :
    historyState lft rgt root (L ++ [q]) =
      replayUpdate lft rgt (historyState lft rgt root L) q := by
  simp [historyState]

/-- Replaying an actual trajectory is running the canonical exploration. -/
theorem historyState_transcript (lft rgt : E → V) (n : ℕ) (ω : E → Bool)
    (root : V) (k : ℕ) :
    historyState lft rgt root (LRP.Tree.transcript (replayTree lft rgt n root) ω k) =
      Inf.istate lft rgt n ω root k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih' : historyState lft rgt root
        (LRP.Tree.transcriptFrom (replayTree lft rgt n root) ω [] k) =
        Inf.istate lft rgt n ω root k := ih
    change historyState lft rgt root
        (LRP.Tree.transcriptFrom (replayTree lft rgt n root) ω [] (k + 1)) =
        Inf.istate lft rgt n ω root (k + 1)
    rw [LRP.Tree.transcriptFrom_succ, Inf.istate_succ,
      replayTree_step, ih']
    by_cases hcap : n ≤ (Inf.istate lft rgt n ω root k).disc.card
    · rw [ite_eq_left hcap, Inf.istep_of_ge hcap]
      exact ih'
    · rw [ite_eq_right hcap, Inf.istep_of_lt hcap]
      cases hnext : Inf.nextEdge lft rgt (Inf.istate lft rgt n ω root k).disc
          (Inf.istate lft rgt n ω root k).quer with
      | none =>
        rw [ih']
        exact (Inf.istepAux_none (lft := lft) (rgt := rgt) (ω := ω)
          (st := Inf.istate lft rgt n ω root k)).symm
      | some e => rw [historyState_append, ih', replayUpdate, Inf.istepAux_some, Inf.istepAux_some]

end LRP.ClusterReplay
