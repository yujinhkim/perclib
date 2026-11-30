/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Direction (A) of swarm `smx3b3o7d`, member `m1`.

# Borel-computability of the canonical cap-`n` cluster exploration

Source: T. Hutchcroft, *On the derivation of mean-field percolation critical exponents from the
triangle condition* (arXiv:2106.06400v3), Section 3, p. 16, and the proof of Theorem 1.3
(pp. 18--19).

The source's Theorem 3.1 is stated for a decision tree `T` that **Borel-computes** an event `A`:
there is a Borel subset `𝔸 ⊆ {0,1,∅}^ℕ` of the ternary answer space such that `ω ∈ A` if and only
if the infinite ternary answer sequence `(ω(T_i))_i` of `ω` belongs to `𝔸`.  The proof of the
theorem then puts the two intensities' infinite answer sequences into the generalised Pinsker
inequality *on that space*, so the identity `P_β(A) = P_β(X ∈ 𝔸)` with `X` infinite is the hinge
between the model event and the relative-entropy estimate.

The library states the halting of the canonical cap-`n` replay tree as an identity of
*configuration* sets (`LRP.ClusterReveal.canonical_haltingSet`,
`model_lawTailAt_eq`), but with halting expressed by the tree's **step function**,
`∃ k, T.step (T.transcriptFrom u [] k) = none`, never by the answer stream.  This file supplies
exactly the missing bridge, and nothing more:

* `exists_step_none_iff_exists_seq_none` — the tree halts iff some answer of its ternary stream is
  `none`; this is the only content of "the answer stream decides the event";
* `measurableSet_haltingStream` — `{f : ℕ → Option Bool | ∃ k, f k = none}` is Borel for the
  product of the discrete structure on the three-letter alphabet `Option Bool`;
* `streamMap_preimage_haltingSet`, `measurableSet_haltingConfig` — the halting set of the tree on
  configuration space is the preimage of that Borel set, hence Borel;
* `replayTree_borelComputes` — the canonical cap-`n` cluster exploration Borel-computes
  `{|K_root| ≥ n}`, with the single explicit witness `𝔸 = {f | ∃ k, f k = none}`;
* `measure_haltingSet_eq_streamLaw` and `model_lawTailAt_eq_streamLaw` — the source model's tail
  `P_β(|K_0| ≥ n)` **is** the `streamLaw` of that Borel `𝔸`, i.e. the probability of the very
  object on which the source applies Pinsker.

The depth here is genuinely infinite: `𝔸` is a countable union of depth-`k` cylinders and no
uniform bound on the halting time is assumed or asserted.  This file proves no limit in the depth
and no comparison of intensities; it only fixes the event/stream interface that those steps
consume.
-/
module
public import PercLib.CriticalLRP.Analysis.DecisionTree.StreamLaw
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.ClusterDecides.HaltingLaw

public import PercLib.CriticalLRP.Analysis.DecisionTree.BorelComputes.Defs

/-! # Borel computation of halting and cluster tail events -/

/-! # Borel computation of halting and cluster tail events -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option warn.classDefReducibility false
set_option linter.unusedDecidableInType false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace LRP
namespace ClusterReveal

/-! `Option Bool` is the three-point alphabet `{open, closed, halted}`.  It carries no global
`MeasurableSpace` instance in this library, so the discrete one is declared locally, exactly as in
`Analysis/DecisionTree/StreamLaw.lean`; this makes the statements below the same terms as the ones
already proved there. -/
local instance : MeasurableSpace (Option Bool) := ⊤
local instance : MeasurableSingletonClass (Option Bool) := ⟨fun _ => trivial⟩

namespace BorelCompute

/-! ## 1. Halting is a property of the ternary answer stream

The tree halts at step `k` exactly when the `k`-th answer of the stream is `none`
(`StreamLaw.seq_eq_none_iff_step`).  Consequently the halting set — the set on which the
`{0,1,∅}`-valued sequence `X` of the source's proof is eventually `∅` — is the preimage of a set
of answer sequences alone. -/

section Stream

variable {E : Type*}

/-- **The tree halts iff some answer of its ternary stream is `none`.** -/
theorem exists_step_none_iff_exists_seq_none (T : Tree.DecisionTree E) (u : E → Bool) :
    (∃ k, T.step (Tree.transcriptFrom T u [] k) = none) ↔
      ∃ k, ClusterReplay.AdaptiveSequence.seq T u k = none := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, ClusterReplay.AdaptiveSequence.seq_of_step_none T u hk⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h := (ClusterReplay.AdaptiveSequence.StreamLaw.seq_eq_none_iff_step T u k).1 hk
    simpa only [Tree.transcript] using h

end Stream

/-! ## 2. The halting event of the answer space is Borel

`Option Bool` is a three-point discrete space, so every cylinder `{f | f k = none}` is Borel and
the halting event is their countable union.  Its defining feature for the source is that it is
**not** a finite-depth cylinder: membership is decided by an unbounded search over the coordinates
(the halting time), which is precisely why the source's argument is carried out on the infinite
sequence and not on a depth-`k` truncation. -/

/-- **The halting event of the ternary answer space is Borel.**  It is the countable union of the
depth-`k` cylinders on which the `k`-th answer is `∅`. -/
theorem measurableSet_haltingStream :
    MeasurableSet {f : ℕ → Option Bool | ∃ k, f k = none} := by
  rw [show {f : ℕ → Option Bool | ∃ k, f k = none} =
      ⋃ k, {f : ℕ → Option Bool | f k = none} from by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]]
  exact MeasurableSet.iUnion fun k =>
    MeasurableSet.preimage (measurableSet_singleton none) (measurable_pi_apply k)

/-- The depth-`B` halting cylinder: the answers up to depth `B` already contain a `∅`.  This is the
event a finite cap-`B` replay can see. -/
theorem measurableSet_haltingStream_prefix (B : ℕ) :
    MeasurableSet {f : ℕ → Option Bool | ∃ k ∈ Finset.range B, f k = none} := by
  have hset : {f : ℕ → Option Bool | ∃ k ∈ Finset.range B, f k = none} =
      ⋃ k ∈ (Finset.range B : Finset ℕ), {f : ℕ → Option Bool | f k = none} := by
    ext f
    simp [Set.mem_iUnion, Finset.mem_range]
  rw [hset]
  exact Finset.measurableSet_biUnion _ fun k _ =>
    MeasurableSet.preimage (measurableSet_singleton none) (measurable_pi_apply k)

/-! ## 3. The halting set on configuration space is the preimage of the Borel event -/

section Config

variable {V : Type*} [Countable V]

omit [Countable V] in
/-- **The halting set of a tree is the preimage of the Borel halting event of its answer space.**
This is the displayed content of `Borel-computes` for this particular event. -/
theorem streamMap_preimage_haltingSet (T : Tree.DecisionTree (Sym2 V)) :
    {ω : PercLib.CriticalLRP.Config V |
        ∃ k, ClusterReplay.AdaptiveSequence.seq T (Window.bitOf ω) k = none} =
      ClusterReplay.AdaptiveSequence.StreamLaw.streamMap T ⁻¹'
        {f : ℕ → Option Bool | ∃ k, f k = none} := rfl

/-- **The halting set of a tree on configuration space is Borel**, as the preimage of a Borel set
of answer sequences under the measurable answer-stream map. -/
theorem measurableSet_haltingConfig (T : Tree.DecisionTree (Sym2 V)) :
    MeasurableSet {ω : PercLib.CriticalLRP.Config V |
      ∃ k, ClusterReplay.AdaptiveSequence.seq T (Window.bitOf ω) k = none} := by
  rw [streamMap_preimage_haltingSet T]
  exact MeasurableSet.preimage measurableSet_haltingStream
    (ClusterReplay.AdaptiveSequence.StreamLaw.measurable_streamMap T)

/-- **The measure of the halting set is the stream law of the Borel halting event.**  This is the
identity `P_β(A) = P_β(X ∈ 𝔸)` at the one event the source's Theorem 3.1 is applied to in the proof
of Theorem 1.3. -/
theorem measure_haltingSet_eq_streamLaw (π : Sym2 V → unitInterval)
    (T : Tree.DecisionTree (Sym2 V)) :
    PercLib.CriticalLRP.edgeMeasure π
        {ω : PercLib.CriticalLRP.Config V |
          ∃ k, ClusterReplay.AdaptiveSequence.seq T (Window.bitOf ω) k = none} =
      ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw π T
        {f : ℕ → Option Bool | ∃ k, f k = none} := by
  rw [ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw,
    Measure.map_apply (ClusterReplay.AdaptiveSequence.StreamLaw.measurable_streamMap T)
      measurableSet_haltingStream,
    streamMap_preimage_haltingSet]

/-- **The depth-`B` truncation of the same identity**: the measure of the event that the tree has
halted by depth `B` is the stream law of the depth-`B` halting cylinder.  This is everything a
finite cap-`B` replay can see. -/
theorem measure_haltingSet_prefix_eq_streamLaw (π : Sym2 V → unitInterval)
    (T : Tree.DecisionTree (Sym2 V)) (B : ℕ) :
    PercLib.CriticalLRP.edgeMeasure π
        {ω : PercLib.CriticalLRP.Config V |
          ∃ k ∈ Finset.range B, ClusterReplay.AdaptiveSequence.seq T (Window.bitOf ω) k = none} =
      ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw π T
        {f : ℕ → Option Bool | ∃ k ∈ Finset.range B, f k = none} := by
  rw [ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw,
    Measure.map_apply (ClusterReplay.AdaptiveSequence.StreamLaw.measurable_streamMap T)
      (measurableSet_haltingStream_prefix B)]
  rfl

omit [Countable V] in
/-- **The infinite halting event is the supremum of its finite-depth truncations, and is not one of
them.**  The source's answer sequence is genuinely infinite: the probability that the exploration
halts is the supremum over `B` of the probability that it has halted by depth `B`.  No single `B`
suffices (`BorelCompute.no_uniform_halting_bound` exhibits configurations in the cluster tail whose
halting depth exceeds every prescribed `B`), which is exactly why the source's argument cannot
run on a fixed-depth truncation. -/
theorem streamLaw_halting_eq_iSup (π : Sym2 V → unitInterval)
    (T : Tree.DecisionTree (Sym2 V)) :
    ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw π T
        {f : ℕ → Option Bool | ∃ k, f k = none} =
      ⨆ B, ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw π T
        {f : ℕ → Option Bool | ∃ k ∈ Finset.range B, f k = none} := by
  have hmono : Monotone fun B : ℕ =>
      {f : ℕ → Option Bool | ∃ k ∈ Finset.range B, f k = none} := by
    intro B B' hBB' f hf
    obtain ⟨k, hk, hfk⟩ := hf
    exact ⟨k, Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hk) hBB'), hfk⟩
  have hunion : (⋃ B, {f : ℕ → Option Bool | ∃ k ∈ Finset.range B, f k = none}) =
      {f : ℕ → Option Bool | ∃ k, f k = none} := by
    ext f
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨B, k, -, h⟩
      exact ⟨k, h⟩
    · rintro ⟨k, h⟩
      exact ⟨k + 1, k, Finset.mem_range.2 (Nat.lt_succ_self k), h⟩
  rw [← hunion]
  refine (iSup_eq_of_tendsto (f := fun B : ℕ =>
    ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw π T
      {f : ℕ → Option Bool | ∃ k ∈ Finset.range B, f k = none})
    (fun B B' hBB' => measure_mono (hmono hBB'))
    (tendsto_measure_iUnion_atTop hmono)).symm

end Config

/-! ## 4. The canonical cap-`n` exploration Borel-computes the cluster tail

`ClusterReplay.replayTree lft rgt n root` is the source's tree that "explores the cluster of the
origin one edge at a time, stopping if and when it first finds `n` vertices in `K`".  Its halting
set is `{|K_root| ≥ n}` (`canonical_haltingSet`), and by §1 that set is the preimage of the Borel
halting event of the answer space.  So the tree Borel-computes the cluster tail, with the witness
`𝔸 = {f | ∃ k, f k = none}`. -/

section Canonical

variable {V : Type*} [Encodable V] [DecidableEq V] [Infinite V]
variable [DecidableEq (Sym2 V)] [Encodable (Sym2 V)]

/-- **The canonical cap-`n` cluster exploration Borel-computes `{|K_root| ≥ n}`**, in the exact
sense of arXiv:2106.06400v3 p. 16: there is a Borel subset `𝔸` of the ternary answer space with
`ω ∈ {|K_root| ≥ n}` iff the answer stream of `ω` lies in `𝔸`.

The witness is the halting event `𝔸 = {f : ℕ → Option Bool | ∃ k, f k = none}`: the exploration
discovers the `n`-th vertex exactly when it stops querying, because on an infinite edge type it
never runs out of incident edges, so `∅` in the answer sequence means "the cap has been reached".
No uniform bound on the halting depth is used: `𝔸` is a countable union over all depths. -/
theorem replayTree_borelComputes (n : ℕ) (root : V) :
    ∃ 𝔸 : Set (ℕ → Option Bool), MeasurableSet 𝔸 ∧
      {ω : PercLib.CriticalLRP.Config V | (n : ℝ≥0∞) ≤ PercLib.CriticalLRP.clusterVol ω root} =
        ClusterReplay.AdaptiveSequence.StreamLaw.streamMap
          (ClusterReplay.replayTree lftSym rgtSym n root) ⁻¹' 𝔸 := by
  refine ⟨{f : ℕ → Option Bool | ∃ k, f k = none}, measurableSet_haltingStream, ?_⟩
  rw [← streamMap_preimage_haltingSet]
  have hstep : {ω : PercLib.CriticalLRP.Config V |
        (n : ℝ≥0∞) ≤ PercLib.CriticalLRP.clusterVol ω root} =
      {ω : PercLib.CriticalLRP.Config V | ∃ k,
        (ClusterReplay.replayTree lftSym rgtSym n root).step
          (Tree.transcriptFrom (ClusterReplay.replayTree lftSym rgtSym n root)
            (Window.bitOf ω) [] k) = none} := (canonical_haltingSet n root).symm
  rw [hstep]
  exact Set.ext fun ω => exists_step_none_iff_exists_seq_none _ (Window.bitOf ω)

/-- **The halting set of the canonical cap-`n` exploration is Borel.**  Obtained without any
measurability input on `clusterVol` itself: it is the preimage of the Borel halting event of the
answer space under the measurable answer-stream map. -/
theorem measurableSet_clusterVol_le (n : ℕ) (root : V) :
    MeasurableSet {ω : PercLib.CriticalLRP.Config V |
      (n : ℝ≥0∞) ≤ PercLib.CriticalLRP.clusterVol ω root} := by
  obtain ⟨𝔸, h𝔸, hset⟩ := replayTree_borelComputes (V := V) n root
  rw [hset]
  exact MeasurableSet.preimage h𝔸
    (ClusterReplay.AdaptiveSequence.StreamLaw.measurable_streamMap _)

end Canonical

/-! ## 5. At the source model: `P_β(|K_0| ≥ n)` is the stream law of the Borel event

This is the identity the source's proof of Theorem 1.3 needs before it may apply Pinsker: the
probability of `A = {|K| ≥ n}` is the probability that the infinite answer sequence `X` of the
cap-`n` exploration lies in the Borel `𝔸`. -/

section Model

attribute [local instance] sym2Encodable

variable (M : PercLib.CriticalLRP.Orchestration.SourceModelData)

/-- **The source model's tail is the stream law of the Borel halting event.**  `M.lawTailAt β n` is
`P_β(|K_0| ≥ n)`; the right-hand side is the law, under the same product measure
`M.law β = edgeMeasure (bernoulliEdgeProb …)`, of the ternary answer stream of the canonical
cap-`n` exploration restricted to the Borel event `{f | ∃ k, f k = none}`. -/
theorem model_lawTailAt_eq_streamLaw (β : ℝ≥0) (n : ℕ) :
    M.lawTailAt β n =
      ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw
        (PercLib.CriticalLRP.bernoulliEdgeProb M.kernel M.kernel_nonneg β)
        (ClusterReplay.replayTree lftSym rgtSym n (0 : M.V))
        {f : ℕ → Option Bool | ∃ k, f k = none} := by
  have hInf : Infinite M.V := infinite_modelV M.d M.hd
  have hlaw : M.law β =
      PercLib.CriticalLRP.edgeMeasure
        (PercLib.CriticalLRP.bernoulliEdgeProb M.kernel M.kernel_nonneg β) := rfl
  have hset : {ω : PercLib.CriticalLRP.Config M.V | ∃ k,
        (ClusterReplay.replayTree lftSym rgtSym n (0 : M.V)).step
          (Tree.transcriptFrom (ClusterReplay.replayTree lftSym rgtSym n (0 : M.V))
            (Window.bitOf ω) [] k) = none} =
      {ω : PercLib.CriticalLRP.Config M.V | ∃ k,
        ClusterReplay.AdaptiveSequence.seq (ClusterReplay.replayTree lftSym rgtSym n (0 : M.V))
          (Window.bitOf ω) k = none} :=
    Set.ext fun ω => exists_step_none_iff_exists_seq_none _ (Window.bitOf ω)
  rw [model_lawTailAt_eq M β n, hset, hlaw]
  exact measure_haltingSet_eq_streamLaw _ _

end Model

end BorelCompute

end ClusterReveal
end LRP

/-! ## Axiom audit -/

namespace LRP
namespace ClusterReveal
namespace BorelCompute

#print axioms exists_step_none_iff_exists_seq_none
#print axioms measurableSet_haltingStream
#print axioms measurableSet_haltingStream_prefix
#print axioms streamMap_preimage_haltingSet
#print axioms measurableSet_haltingConfig
#print axioms measure_haltingSet_eq_streamLaw
#print axioms replayTree_borelComputes
#print axioms measurableSet_clusterVol_le
#print axioms model_lawTailAt_eq_streamLaw
#print axioms measure_haltingSet_prefix_eq_streamLaw
#print axioms streamLaw_halting_eq_iSup

end BorelCompute
end ClusterReveal
end LRP
