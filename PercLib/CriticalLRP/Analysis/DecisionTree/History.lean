/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Coordinator assembly of the focused, independently elaborated proof components.
-/

module
public import
  PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Entropy.InfiniteExplore
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Window.Adaptive

/-! # Exact queried-edge sets in replayed histories -/

set_option autoImplicit false
@[expose] public section
namespace LRP.ClusterReplay

open LRP.Reveal LRP.Tree LRP.Reveal.Inf

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- The state updater at the bit recorded in a transcript entry. -/
noncomputable def replayUpdate (lft rgt : E → V) (st : Reveal.State V E) (q : E × Bool) :
    Reveal.State V E :=
  Inf.istepAux lft rgt (fun _ => q.2) st (some q.1)

/-- Replaying the actual transcript history. -/
noncomputable def historyState (lft rgt : E → V) (root : V) (L : List (E × Bool)) :
    Reveal.State V E :=
  L.foldl (replayUpdate lft rgt) ⟨{root}, ∅⟩

@[simp] theorem replayUpdate_quer (lft rgt : E → V) (st : Reveal.State V E)
    (q : E × Bool) : (replayUpdate lft rgt st q).quer = insert q.1 st.quer := by
  cases h : q.2 <;> simp [replayUpdate, Inf.istepAux, h]

/-- A folded replay inserts precisely the history's edge labels into the starting queries. -/
theorem foldQuery_quer (lft rgt : E → V) (st : Reveal.State V E) (L : List (E × Bool)) :
    (L.foldl (replayUpdate lft rgt) st).quer = st.quer ∪ L.toFinset.image Prod.fst := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L a ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, replayUpdate_quer, ih]
    ext e
    simp

/-- The queried set is exactly the set of edges recorded in the history. -/
theorem historyState_quer (lft rgt : E → V) (root : V) (L : List (E × Bool)) :
    (historyState lft rgt root L).quer = L.toFinset.image Prod.fst := by
  rw [historyState, foldQuery_quer]
  simp

/-- Every entry of a lawful prefix is queried in the replayed state. -/
theorem mem_history_quer (lft rgt : E → V) (root : V) {L : List (E × Bool)}
    {q : E × Bool} (hq : q ∈ L) : q.1 ∈ (historyState lft rgt root L).quer := by
  rw [historyState_quer]
  exact Finset.mem_image.2 ⟨q, List.mem_toFinset.2 hq, rfl⟩

end LRP.ClusterReplay
