/-
m2 / swarm smx3a0vub / direction d3.

# The cap-`n` replays are nested: the cap-`n` transcript is a prefix of the cap-`n'` one

`LRP.ClusterReplay.replayTree lftSym rgtSym n root` is the canonical exploration of the cluster of
`root` whose step function is

  `step L = if n ≤ (historyState L).disc.card then none else nextEdge (disc) (quer)`,

i.e. the *next edge* it queries depends only on the recorded history, and the cap `n` enters only
through the halting test `n ≤ disc.card`.  Consequently, for `n ≤ n'` the two explorations run
identically until the *smaller* cap halts, after which the cap-`n` transcript is frozen while the
cap-`n'` exploration continues from it.  Concretely, for every Boolean configuration `u` and every
depth `k`,

  `transcriptFrom (replayTree n root) u [] k  <+:  transcriptFrom (replayTree n' root) u [] k`.

and consequently (`historyState_quer_subset_of_replayTree_prefix`) the cap-`n` exploration has
queried a *subset* of the edges the cap-`n'` exploration has queried, at every common depth.

This is the structural fact a limit in the cap direction has to use, and it makes the difference
between the bounded cap-`n` model and the unbounded cluster explicit: the cap-`n` answer stream is a
coarsening of the cap-`n'` one.  It does **not** by itself compare `klStream` at the two caps —
that needs a data-processing inequality for the coarsening, which is not proved here.

Compile from the production checkout with
`lake env lean -DwarningAsError=true -DautoImplicit=false -Dweak.linter.mathlibStandardSet=true`.
-/
module

public import PercLib.CriticalLRP.Analysis.DecisionTree.AdaptivePlan.KLRevLE

/-! # Nesting of capped replay transcripts and queried-edge sets -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace LRP.ClusterReplay.AdaptiveSequence.StreamKL

open LRP.ClusterReveal

variable {V : Type*} [Countable V] [Encodable V] [DecidableEq V] [Infinite V]
  [DecidableEq (Sym2 V)] [Encodable (Sym2 V)]

/-- **The cap-`n` step halts exactly when the discovered set has reached size `n`.** -/
theorem replayTree_step_of_le (root : V) {n : ℕ} {L : List (Sym2 V × Bool)}
    (h : n ≤ (LRP.ClusterReplay.historyState lftSym rgtSym root L).disc.card) :
    (LRP.ClusterReplay.replayTree lftSym rgtSym n root).step L = none := by
  rw [LRP.ClusterReplay.replayTree_step]
  exact ite_eq_left h

/-- **Otherwise the cap-`n` step is the canonical next edge**, which does not mention `n`. -/
theorem replayTree_step_of_not_le (root : V) {n : ℕ} {L : List (Sym2 V × Bool)}
    (h : ¬ n ≤ (LRP.ClusterReplay.historyState lftSym rgtSym root L).disc.card) :
    (LRP.ClusterReplay.replayTree lftSym rgtSym n root).step L =
      LRP.Reveal.Inf.nextEdge lftSym rgtSym
        (LRP.ClusterReplay.historyState lftSym rgtSym root L).disc
        (LRP.ClusterReplay.historyState lftSym rgtSym root L).quer := by
  rw [LRP.ClusterReplay.replayTree_step]
  exact ite_eq_right h

/-- **The two caps query the same edge at a shared history** as long as the smaller cap has not
halted: the next-edge rule does not depend on the cap. -/
theorem replayTree_step_eq_of_not_halt (root : V) {n n' : ℕ} (hnn' : n ≤ n')
    {L : List (Sym2 V × Bool)}
    (h : ¬ n ≤ (LRP.ClusterReplay.historyState lftSym rgtSym root L).disc.card) :
    (LRP.ClusterReplay.replayTree lftSym rgtSym n' root).step L =
      (LRP.ClusterReplay.replayTree lftSym rgtSym n root).step L := by
  have h' : ¬ n' ≤ (LRP.ClusterReplay.historyState lftSym rgtSym root L).disc.card :=
    fun hh => h (le_trans hnn' hh)
  rw [replayTree_step_of_not_le (root := root) h,
    replayTree_step_of_not_le (root := root) h']

/-- **Nestedness of the cap explorations.**  The auxiliary invariant: the cap-`n'` transcript is
the cap-`n` transcript followed by some suffix at every depth, and whenever the two transcripts
differ the cap-`n` exploration has already halted. -/
theorem transcriptFrom_replayTree_nesting_aux (root : V) {n n' : ℕ} (hnn' : n ≤ n')
    (u : Sym2 V → Bool) :
    ∀ k : ℕ,
      (∃ t : List (Sym2 V × Bool),
        LRP.Tree.transcriptFrom (LRP.ClusterReplay.replayTree lftSym rgtSym n' root) u [] k
          = LRP.Tree.transcriptFrom (LRP.ClusterReplay.replayTree lftSym rgtSym n root)
            u [] k ++ t) ∧
      (LRP.Tree.transcriptFrom (LRP.ClusterReplay.replayTree lftSym rgtSym n root) u [] k ≠
          LRP.Tree.transcriptFrom
            (LRP.ClusterReplay.replayTree lftSym rgtSym n' root) u [] k →
        (LRP.ClusterReplay.replayTree lftSym rgtSym n root).step
          (LRP.Tree.transcriptFrom (LRP.ClusterReplay.replayTree lftSym rgtSym n root)
            u [] k) = none) := by
  intro k
  induction k with
  | zero =>
    refine ⟨⟨[], ?_⟩, ?_⟩
    · rfl
    · intro h
      exact absurd rfl h
  | succ k ih =>
    obtain ⟨⟨t, ht⟩, hhalt⟩ := ih
    set Tn := LRP.Tree.transcriptFrom (LRP.ClusterReplay.replayTree lftSym rgtSym n root) u [] k
      with hTn
    set Tn' := LRP.Tree.transcriptFrom (LRP.ClusterReplay.replayTree lftSym rgtSym n' root) u [] k
      with hTn'
    -- the two one-step alternatives
    have hn_step := (LRP.Tree.transcriptFrom_succ
      (LRP.ClusterReplay.replayTree lftSym rgtSym n root) u [] k)
    have hn'_step := (LRP.Tree.transcriptFrom_succ
      (LRP.ClusterReplay.replayTree lftSym rgtSym n' root) u [] k)
    by_cases hc : (LRP.ClusterReplay.replayTree lftSym rgtSym n root).step Tn = none
    · -- the cap-`n` exploration is halted (now or earlier): its transcript freezes
      have hLn : LRP.Tree.transcriptFrom (LRP.ClusterReplay.replayTree lftSym rgtSym n root)
          u [] (k + 1) = Tn :=
        LRP.Tree.transcriptFrom_succ_none _ _ _ _ hc
      have hMn : LRP.Tree.transcriptFrom (LRP.ClusterReplay.replayTree lftSym rgtSym n' root)
            u [] (k + 1) = Tn' ∨
          ∃ e : Sym2 V, LRP.Tree.transcriptFrom
              (LRP.ClusterReplay.replayTree lftSym rgtSym n' root) u [] (k + 1)
            = Tn' ++ [(e, u e)] := by
        rcases hs : (LRP.ClusterReplay.replayTree lftSym rgtSym n' root).step Tn' with _ | e
        · exact Or.inl (LRP.Tree.transcriptFrom_succ_none _ _ _ _ hs)
        · exact Or.inr ⟨e, LRP.Tree.transcriptFrom_succ_some _ _ _ _ _ hs⟩
      refine ⟨?_, ?_⟩
      · rw [hLn]
        rcases hMn with hMn | ⟨e, hMn⟩
        · exact ⟨t, by rw [hMn, ht]⟩
        · exact ⟨t ++ [(e, u e)], by rw [hMn, ht, List.append_assoc]⟩
      · intro _
        rw [hLn]
        exact hc
    · -- cap-`n` queries a further edge, so the two transcripts coincide and both extend identically
      obtain ⟨e, he⟩ : ∃ e, (LRP.ClusterReplay.replayTree lftSym rgtSym n root).step Tn =
          some e := by
        rcases hs : (LRP.ClusterReplay.replayTree lftSym rgtSym n root).step Tn with _ | e
        · exact absurd hs hc
        · exact ⟨e, rfl⟩
      have hnle : ¬ n ≤ (LRP.ClusterReplay.historyState lftSym rgtSym root Tn).disc.card := by
        intro hge
        exact hc (replayTree_step_of_le (root := root) hge)
      have heq : Tn' = Tn := by
        by_contra hne
        exact hc (hhalt (Ne.symm hne))
      have hstep' : (LRP.ClusterReplay.replayTree lftSym rgtSym n' root).step Tn' = some e := by
        rw [heq, replayTree_step_eq_of_not_halt (root := root) hnn' hnle, he]
      have hLn : LRP.Tree.transcriptFrom (LRP.ClusterReplay.replayTree lftSym rgtSym n root)
          u [] (k + 1) = Tn ++ [(e, u e)] :=
        LRP.Tree.transcriptFrom_succ_some _ _ _ _ _ he
      have hMn : LRP.Tree.transcriptFrom (LRP.ClusterReplay.replayTree lftSym rgtSym n' root)
          u [] (k + 1) = Tn' ++ [(e, u e)] :=
        LRP.Tree.transcriptFrom_succ_some _ _ _ _ _ hstep'
      refine ⟨?_, ?_⟩
      · exact ⟨[], by rw [hMn, hLn, heq, List.append_nil]⟩
      · intro hne
        exact absurd (by rw [hMn, hLn, heq]) hne

/-- **The cap-`n` transcript is a prefix of the cap-`n'` transcript** for `n ≤ n'`. -/
theorem transcriptFrom_replayTree_prefix (root : V) {n n' : ℕ} (hnn' : n ≤ n')
    (u : Sym2 V → Bool) (k : ℕ) :
    (LRP.Tree.transcriptFrom (LRP.ClusterReplay.replayTree lftSym rgtSym n root) u [] k).IsPrefix
      (LRP.Tree.transcriptFrom
        (LRP.ClusterReplay.replayTree lftSym rgtSym n' root) u [] k) := by
  obtain ⟨t, ht⟩ := (transcriptFrom_replayTree_nesting_aux (root := root) hnn' u k).1
  exact ⟨t, ht.symm⟩

/-- **The cap-`n` exploration has queried a subset of the edges the cap-`n'` one has queried**
at every common depth: the queried set of a replayed history is the set of edge labels in it, and
the transcript of the smaller cap is a prefix. -/
theorem historyState_quer_subset_of_replayTree_prefix (root : V) {n n' : ℕ} (hnn' : n ≤ n')
    (u : Sym2 V → Bool) (k : ℕ) :
    (LRP.ClusterReplay.historyState lftSym rgtSym root
        (LRP.Tree.transcriptFrom (LRP.ClusterReplay.replayTree lftSym rgtSym n root) u [] k)).quer
      ⊆ (LRP.ClusterReplay.historyState lftSym rgtSym root
        (LRP.Tree.transcriptFrom
          (LRP.ClusterReplay.replayTree lftSym rgtSym n' root) u [] k)).quer := by
  rw [LRP.ClusterReplay.historyState_quer, LRP.ClusterReplay.historyState_quer]
  intro q hq
  rw [Finset.mem_image] at hq ⊢
  obtain ⟨a, ha, rfl⟩ := hq
  obtain ⟨t, ht⟩ := transcriptFrom_replayTree_prefix (root := root) hnn' u k
  refine ⟨a, ?_, rfl⟩
  rw [List.mem_toFinset] at ha ⊢
  rw [← ht]
  exact List.mem_append_left t ha

#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.replayTree_step_of_le
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.replayTree_step_of_not_le
#print axioms
  LRP.ClusterReplay.AdaptiveSequence.StreamKL.replayTree_step_eq_of_not_halt
#print axioms
  LRP.ClusterReplay.AdaptiveSequence.StreamKL.transcriptFrom_replayTree_nesting_aux
#print axioms
  LRP.ClusterReplay.AdaptiveSequence.StreamKL.transcriptFrom_replayTree_prefix
#print axioms
  LRP.ClusterReplay.AdaptiveSequence.StreamKL.historyState_quer_subset_of_replayTree_prefix

end LRP.ClusterReplay.AdaptiveSequence.StreamKL
