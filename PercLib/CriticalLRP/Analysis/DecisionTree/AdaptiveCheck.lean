/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Ultramath swarm `smx2j9yfk`, member `m4`, direction (A): a check of the answer stream's law on the
infinite adaptive transcript.

# The answer stream's law is a probability law

`AdaptiveStream.edgeMeasure_seq_adapt` computes the mass of the event that the first `k` answers of
the adaptive tree are a prescribed word.  This file checks that the computation is not vacuous:
those `2^k` events are pairwise disjoint and cover the whole configuration space, so their masses
sum to `1`.  This is the answer-stream counterpart of `tsum_edgeMeasure_transcript` (the history
prefixes at depth `k` are a countable partition), and it uses the totality of `seq` on the
nonhalting adaptive tree (`AdaptiveStream.seq_adapt_total`) in an essential way.
-/
module
public import PercLib.CriticalLRP.Analysis.DecisionTree.AdaptiveStream

/-!
# The masses of the answer words sum to one
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace LRP
namespace ClusterReplay
namespace AdaptiveStream

open LRP.Tree LRP.Window LRP.Window.Adaptive

/-- The word `bs : Fin k → Bool` read as an infinite answer stream. -/
def bsExt (k : ℕ) (bs : Fin k → Bool) : ℕ → Bool :=
  fun j => if h : j < k then bs ⟨j, h⟩ else true

theorem bsExt_of_lt {k : ℕ} (bs : Fin k → Bool) {j : ℕ} (hj : j < k) :
    bsExt k bs j = bs ⟨j, hj⟩ := by
  simp only [bsExt, hj, dite_eq_left]

theorem bsExt_ext {k : ℕ} {bs bs' : Fin k → Bool} (h : ∀ j < k, bsExt k bs j = bsExt k bs' j) :
    bs = bs' := by
  funext j
  exact (bsExt_of_lt bs j.2).symm.trans ((h j j.2).trans (bsExt_of_lt bs' j.2))

/-- The event that the first `k` answers of the adaptive tree are the word `bs`. -/
def wordSet (k : ℕ) (bs : Fin k → Bool) : Set (PercLib.CriticalLRP.Config ℕ) :=
  {ω | ∀ j < k, AdaptiveSequence.seq adaptTree (bitOf ω) j = some (bsExt k bs j)}

theorem wordSet_eq_transcript (k : ℕ) (bs : Fin k → Bool) :
    wordSet k bs = {ω : PercLib.CriticalLRP.Config ℕ |
      transcript adaptTree (bitOf ω) k = adaptHist (bsExt k bs) k} :=
  seq_prefix_event_adapt (bsExt k bs) k

theorem measurableSet_wordSet (k : ℕ) (bs : Fin k → Bool) : MeasurableSet (wordSet k bs) := by
  rw [wordSet_eq_transcript]
  exact measurableSet_transcript adaptTree k _

theorem pairwiseDisjoint_wordSet (k : ℕ) :
    Pairwise (Function.onFun Disjoint (wordSet k)) := by
  intro bs bs' hne
  refine disjoint_left.2 fun ω h1 h2 => hne (bsExt_ext fun j hj => ?_)
  rw [wordSet_eq_transcript] at h1 h2
  simp only [Set.mem_ofPred_eq] at h1 h2
  have hbits := adaptHist_snd (bsExt k bs) hj
  have hbits' := adaptHist_snd (bsExt k bs') hj
  rw [← h1] at hbits
  rw [← h2] at hbits'
  exact Option.some.inj (hbits.symm.trans hbits')

theorem iUnion_wordSet (k : ℕ) :
    (⋃ bs : Fin k → Bool, wordSet k bs) = univ := by
  ext ω
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  refine ⟨fun j => answerStream (bitOf ω) j, ?_⟩
  rw [wordSet_eq_transcript]
  simp only [Set.mem_ofPred_eq]
  rw [transcript_adapt_eq (bitOf ω) k]
  refine adaptHist_congr (bs := answerStream (bitOf ω))
    (bs' := bsExt k fun j => answerStream (bitOf ω) j) (k := k) fun j hj => ?_
  rw [bsExt_of_lt (fun j => answerStream (bitOf ω) j) hj]

/-- **The answer-stream masses are a probability law**: the `2^k` words' masses sum to `1`. -/
theorem tsum_edgeMeasure_seq_adapt (π : Sym2 ℕ → unitInterval) (k : ℕ) :
    (∑ bs : Fin k → Bool, PercLib.CriticalLRP.edgeMeasure π (wordSet k bs)) = 1 := by
  have h := measure_iUnion (μ := PercLib.CriticalLRP.edgeMeasure π)
    (pairwiseDisjoint_wordSet k) (measurableSet_wordSet k)
  rw [iUnion_wordSet, measure_univ, tsum_fintype] at h
  exact h.symm

/-- The same identity with the mass of each word written as its product of one-edge weights. -/
theorem sum_edgeMeasure_seq_adapt_eq_prod (π : Sym2 ℕ → unitInterval) (k : ℕ) :
    (∑ bs : Fin k → Bool, ((List.range k).map fun j =>
        propWeight (π (natEdge (j, prevBit (bsExt k bs) j)))
          (bsExt k bs j = true)).prod) = 1 := by
  have h : ∀ bs : Fin k → Bool,
      PercLib.CriticalLRP.edgeMeasure π (wordSet k bs)
        = ((List.range k).map fun j =>
            propWeight (π (natEdge (j, prevBit (bsExt k bs) j)))
              (bsExt k bs j = true)).prod :=
    fun bs => edgeMeasure_seq_adapt π (bsExt k bs) k
  rw [← tsum_edgeMeasure_seq_adapt π k]
  exact Finset.sum_congr rfl fun bs _ => (h bs).symm

/-- **A computed instance**: the mass of the event that the adaptive tree's first answer is `open`
is exactly the one-edge weight at its first query `natEdge (0, true)` — the same number production
computes for the history event `adapt_mass_one`, now read on the answer stream. -/
theorem edgeMeasure_seq_adapt_first (π : Sym2 ℕ → unitInterval) :
    PercLib.CriticalLRP.edgeMeasure π
        {ω : PercLib.CriticalLRP.Config ℕ |
          AdaptiveSequence.seq adaptTree (bitOf ω) 0 = some true}
      = propWeight (π (natEdge (0, true))) True := by
  have h := edgeMeasure_seq_adapt π (fun _ => true) 1
  simpa [prevBit, List.range_succ] using h

end AdaptiveStream
end ClusterReplay
end LRP
