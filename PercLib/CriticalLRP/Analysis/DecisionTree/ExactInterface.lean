module

public import PercLib.CriticalLRP.Analysis.DecisionTree.PrefixIdentity

/-!
# The exact per-step interface between the adaptive answer stream and the canonical history

`LRP.ClusterReplay.AdaptiveSequence.seq T u k` is the `k`-th answer of the adaptive decision tree
`T` on the Boolean configuration `u`; `LRP.Tree.transcript T u k` is the canonical finite history
(transcript) after `k` queries, the object on which
`LRP.Window.longRangeMeasure_transcript_of_lawful` computes the exact product mass.

This file proves the interface between the two, in three layers.

* `seq_step` (and its `iff` forms `seq_eq_some_iff`, `seq_eq_none_iff`): the one-step commutation
  identity `seq T u k = (T.step (transcript T u k)).map u`.  This is the minimal per-step input
  any induction over `k` has to consume; everything below is derived from it plus the transcript
  recursion and the length bound `transcriptFrom_length_le`.
* `seq_reads_history`: the exact finite-prefix identity.  For every `k` and every position
  `i < (transcript T u k).length`, the `i`-th answer is the `i`-th entry of the canonical history,
  `seq T u i = ((transcript T u k)[i]?).map Prod.snd`.  No freshness, determinacy or halting
  hypothesis is used, and both sides are the same for every `k` past the halting index.
* `seq_eq_none_of_halted`: the padding clause.  Once the canonical history halts, every later
  answer is `none`; with `seq_eq_none_iff` this says the answer stream carries `none` exactly at
  and after the halting index, and at no earlier position.

Nothing here mentions a measure, so nothing here assumes that `T` halts: a nonhalting transcript
keeps answering at every index, which is exactly the case the padding clause excludes.
-/

set_option autoImplicit false
@[expose] public section

namespace LRP.ClusterReplay.AdaptiveSequence
namespace ExactPrefix

open LRP.Tree

variable {E : Type*}

/-! ## The interface -/

/-- **The one-step commutation identity.**  The `k`-th answer is the edge chosen by the tree at the
canonical finite history of length `k`, read through the configuration `u`. -/
theorem seq_step (T : DecisionTree E) (u : E → Bool) (k : ℕ) :
    seq T u k = (T.step (transcript T u k)).map (fun e => u e) := by
  rcases hs : T.step (transcript T u k) with _ | e
  · exact seq_of_step_none T u hs
  · exact seq_of_step_some T u hs

/-- **The per-step interface, `some` form**: an answer `b` at time `k` is exactly a chosen edge
whose bit in `u` is `b`. -/
theorem seq_eq_some_iff (T : DecisionTree E) (u : E → Bool) (k : ℕ) (b : Bool) :
    seq T u k = some b ↔ ∃ e : E, T.step (transcript T u k) = some e ∧ u e = b := by
  rw [seq_step]
  exact Option.map_eq_some_iff

/-- **The per-step interface, `none` form**: there is no answer at time `k` exactly when the tree
halts at the canonical history of length `k`. -/
theorem seq_eq_none_iff (T : DecisionTree E) (u : E → Bool) (k : ℕ) :
    seq T u k = none ↔ T.step (transcript T u k) = none := by
  rw [seq_step]
  cases h : T.step (transcript T u k) with
  | none => simp
  | some e => simp

/-- **Nonhalting is preserved**: the answer stream has no `none` at a step at which the tree does
not halt.  In particular an exploration that never halts produces a total `ℕ → Option Bool`
stream with no padding at all. -/
theorem seq_ne_none_iff (T : DecisionTree E) (u : E → Bool) (k : ℕ) :
    seq T u k ≠ none ↔ T.step (transcript T u k) ≠ none := by
  simp only [ne_eq, seq_eq_none_iff]

/-! ## Transcript facts, restated for `transcript` rather than `transcriptFrom` -/

/-- The canonical history is empty at time zero. -/
theorem transcript_zero (T : DecisionTree E) (u : E → Bool) : transcript T u 0 = [] := rfl

/-- The canonical history grows by at most one entry per step. -/
theorem transcript_length_le (T : DecisionTree E) (u : E → Bool) (k : ℕ) :
    (transcript T u k).length ≤ k := by
  simpa [transcript] using transcriptFrom_length_le T u [] k

/-- Once halted, the canonical history is stable. -/
theorem transcript_halted (T : DecisionTree E) (u : E → Bool) {k : ℕ}
    (h : T.step (transcript T u k) = none) {i : ℕ} (hik : k ≤ i) :
    transcript T u i = transcript T u k := by
  simpa [transcript] using transcriptFrom_halted T u ([] : List (E × Bool)) h hik

/-- Either the canonical history has grown by `k` entries, or the tree has halted before step
`k`. -/
theorem transcript_halt_or_length (T : DecisionTree E) (u : E → Bool) (k : ℕ) :
    (transcript T u k).length = k ∨ ∃ j < k, T.step (transcript T u j) = none := by
  simpa [transcript] using exists_halt_or_length T u ([] : List (E × Bool)) k

/-- If the tree never halts before step `k`, the canonical history has grown by `k` entries. -/
theorem transcript_length_eq_of_not_halted (T : DecisionTree E) (u : E → Bool) {k : ℕ}
    (h : ∀ j < k, T.step (transcript T u j) ≠ none) : (transcript T u k).length = k := by
  simpa [transcript] using transcriptFrom_length_eq_of_not_halted T u ([] : List (E × Bool)) h

/-- If the tree does not halt at step `k`, the canonical history has grown by exactly `k`
entries. -/
theorem length_transcript_of_step_some (T : DecisionTree E) (u : E → Bool) {k : ℕ} {e : E}
    (h : T.step (transcript T u k) = some e) : (transcript T u k).length = k := by
  refine transcript_length_eq_of_not_halted T u ?_
  intro j hj hnone
  have hstab : transcript T u k = transcript T u j := transcript_halted T u hnone (le_of_lt hj)
  rw [hstab] at h
  rw [h] at hnone
  exact absurd hnone (by simp)

/-- The canonical history at time `i` is a prefix of the canonical history at every later time. -/
theorem exists_append_transcript (T : DecisionTree E) (u : E → Bool) (i : ℕ) :
    ∀ d : ℕ, ∃ y : List (E × Bool), transcript T u (i + d) = transcript T u i ++ y
  | 0 => ⟨[], by simp⟩
  | d + 1 => by
      obtain ⟨y, hy⟩ := exists_append_transcript T u i d
      rcases hs : T.step (transcript T u (i + d)) with _ | e
      · exact ⟨y, by rw [Nat.add_succ, transcript_succ_none T u (i + d) hs, hy]⟩
      · exact ⟨y ++ [(e, u e)],
          by rw [Nat.add_succ, transcript_succ_some T u (i + d) e hs, hy, List.append_assoc]⟩

/-- The length of the canonical history is monotone in time. -/
theorem length_transcript_mono (T : DecisionTree E) (u : E → Bool) {i k : ℕ} (h : i ≤ k) :
    (transcript T u i).length ≤ (transcript T u k).length := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨y, hy⟩ := exists_append_transcript T u i d
  rw [hy, List.length_append]
  exact Nat.le_add_right _ _

/-- A canonical history shorter than its own index has already halted, so it is stable. -/
theorem transcript_eq_of_length_lt (T : DecisionTree E) (u : E → Bool) {i k : ℕ} (hik : i ≤ k)
    (h : (transcript T u i).length < i) : transcript T u k = transcript T u i := by
  have hno : ¬ (transcript T u i).length = i := by omega
  obtain ⟨j, hj, hjs⟩ := (transcript_halt_or_length T u i).resolve_left hno
  have hji : j ≤ i := le_of_lt hj
  have h1 : transcript T u i = transcript T u j := transcript_halted T u hjs hji
  have h2 : transcript T u k = transcript T u j :=
    transcript_halted T u hjs (le_trans hji hik)
  rw [h2, h1]

/-- Before its final length the canonical history has grown one entry per step, so passing the
`i`-th entry means the tree has not halted before step `i`. -/
theorem length_transcript_eq_of_lt (T : DecisionTree E) (u : E → Bool) {k i : ℕ}
    (h : i < (transcript T u k).length) : (transcript T u i).length = i := by
  have hik : i ≤ k := le_of_lt (lt_of_lt_of_le h (transcript_length_le T u k))
  rcases Nat.lt_or_ge (transcript T u i).length i with hlt | hge
  · rw [transcript_eq_of_length_lt T u hik hlt] at h
    omega
  · have hle : (transcript T u i).length ≤ i := transcript_length_le T u i
    omega

/-! ## The finite-prefix identity -/

/-- **The exact finite-prefix identity.**  Every answer at a position the canonical history has
reached is the answer recorded in that history.  This is the entry-by-entry form of the identity
between `seq T u` and the finite history of the canonical product prefix theorem. -/
theorem seq_reads_history (T : DecisionTree E) (u : E → Bool) {k i : ℕ}
    (h : i < (transcript T u k).length) :
    seq T u i = ((transcript T u k)[i]?).map Prod.snd := by
  induction k generalizing i with
  | zero => rw [transcript_zero, List.length_nil] at h; omega
  | succ k ih =>
      rcases hs : T.step (transcript T u k) with _ | e
      · have h' : i < (transcript T u k).length := by
          rwa [transcript_succ_none T u k hs] at h
        rw [transcript_succ_none T u k hs]
        exact ih h'
      · have hlen : (transcript T u k).length = k := length_transcript_of_step_some T u hs
        have hsucc : transcript T u (k + 1) = transcript T u k ++ [(e, u e)] :=
          transcript_succ_some T u k e hs
        have hle : i ≤ (transcript T u k).length := by
          rw [hsucc, List.length_append] at h
          simp only [List.length_singleton] at h
          omega
        rcases lt_or_eq_of_le hle with hlt | heq
        · rw [ih hlt, hsucc, List.getElem?_append_left hlt]
        · have hik : i = k := by omega
          have hstep : T.step (transcript T u i) = some e := by rw [hik]; exact hs
          have hcl : (transcript T u k ++ [(e, u e)])[k]? = some (e, u e) := by
            rw [List.getElem?_append_right (by omega)]
            rw [show k - (transcript T u k).length = 0 by omega]
            rfl
          rw [seq_of_step_some T u hstep, hsucc, hik, hcl]
          rfl

/-- **The padding clause.**  Once the canonical history halts, no later answer exists. -/
theorem seq_eq_none_of_halted (T : DecisionTree E) (u : E → Bool) {k i : ℕ}
    (h : T.step (transcript T u k) = none) (hik : k ≤ i) : seq T u i = none := by
  have hstab : transcript T u i = transcript T u k := transcript_halted T u h hik
  rw [seq_eq_none_iff, hstab]
  exact h

/-- The `k`-th answer read off the canonical history of length `k + 1`: the reference form of the
finite-prefix identity, in which a halted history simply has no `k`-th entry. -/
theorem seq_eq_history_entry (T : DecisionTree E) (u : E → Bool) (k : ℕ) :
    seq T u k = ((transcript T u (k + 1))[k]?).map Prod.snd := rfl

set_option linter.hashCommand false in
#print axioms seq_step
set_option linter.hashCommand false in
#print axioms seq_eq_some_iff
set_option linter.hashCommand false in
#print axioms seq_eq_none_iff
set_option linter.hashCommand false in
#print axioms seq_reads_history
set_option linter.hashCommand false in
#print axioms seq_eq_none_of_halted

end ExactPrefix
end LRP.ClusterReplay.AdaptiveSequence
