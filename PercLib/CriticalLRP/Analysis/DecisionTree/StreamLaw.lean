/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.
-/
module

public import PercLib.CriticalLRP.Analysis.DecisionTree.PrefixIdentity

/-!
# The measurable law of the adaptive answer stream

The finite-prefix identity is expressed by `histAns` and by exact fibres of the adaptive answer
stream. The stream is transported to a genuine probability law on `ℕ → Option Bool` under the
canonical product measure, with exact finite-dimensional marginals. No halting hypothesis is
assumed; no KL or volume-tail estimate is claimed.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace LRP.ClusterReplay.AdaptiveSequence
namespace StreamLaw

open LRP.Tree

/-! `Option Bool` is a three-point type; we equip it with the discrete measurable structure.  The
instance is `local` so that it cannot leak into any other file. -/
local instance : MeasurableSpace (Option Bool) := ⊤

local instance : MeasurableSingletonClass (Option Bool) := ⟨fun _ => trivial⟩

variable {E : Type*}

/-! ## The answer prefix of a finite history -/

/-- The answer prefix recorded by a finite history `x`: the bit of each of its entries. -/
def histAns (x : List (E × Bool)) : ℕ → Option Bool :=
  fun i => (x[i]?).map Prod.snd

theorem histAns_of_lt {x : List (E × Bool)} {i : ℕ} (h : i < x.length) :
    histAns x i = some (x[i]'h).2 := by
  simp only [histAns, List.getElem?_eq_getElem h, Option.map_some]

theorem histAns_eq_none {x : List (E × Bool)} {i : ℕ} (h : x.length ≤ i) :
    histAns x i = none := by
  simp only [histAns, List.getElem?_eq_none h, Option.map_none]

/-! ## The finite history determines the answer prefix -/

/-- Every initial segment of a lawful history is lawful. -/
theorem lawfulFrom_take (T : DecisionTree E) :
    ∀ (x : List (E × Bool)) (pre : List (E × Bool)), LawfulFrom T pre x →
      ∀ i : ℕ, LawfulFrom T pre (x.take i)
  | [], pre, _, i => by rw [List.take_nil]; exact lawfulFrom_nil T pre
  | _ :: _, pre, _, 0 => by rw [List.take_zero]; exact lawfulFrom_nil T pre
  | q :: rest, pre, h, i + 1 => by
      rw [List.take_succ_cons]
      exact ⟨h.1, lawfulFrom_take T rest (pre ++ [q]) h.2 i⟩

/-- The edge queried at step `i` of a lawful history is its `i`-th edge. -/
theorem lawfulFrom_step_take (T : DecisionTree E) {pre x : List (E × Bool)}
    (h : LawfulFrom T pre x) {i : ℕ} (hi : i < x.length) :
    T.step (pre ++ x.take i) = some (x[i]'hi).1 := by
  have h1 : LawfulFrom T pre (x.take i ++ [x[i]'hi]) := by
    rw [← List.take_succ_eq_append_getElem hi]
    exact lawfulFrom_take T x pre h (i + 1)
  exact ((lawfulFrom_append_one T pre (x.take i) (x[i]'hi)).1 h1).2

/-! ### Length control of the transcript -/

/-- If the transcript at time `n` has length `n`, then so does the transcript at every `i ≤ n`. -/
theorem transcript_length_eq_of_length_eq (T : DecisionTree E) (u : E → Bool) {n : ℕ}
    (h : (transcript T u n).length = n) : ∀ i ≤ n, (transcript T u i).length = i := by
  intro i hi
  induction i with
  | zero => rfl
  | succ k ih =>
      have hk : (transcript T u k).length = k := ih (by omega)
      cases hs : T.step (transcript T u k) with
      | none =>
          have hstab : transcript T u n = transcript T u k :=
            transcriptFrom_halted T u [] hs (by omega)
          rw [hstab, hk] at h
          omega
      | some e =>
          rw [transcript_succ_some T u k e hs, List.length_append, List.length_singleton, hk]

/-- An earlier transcript is the initial segment of a full-length transcript. -/
theorem transcript_take (T : DecisionTree E) (u : E → Bool) {n : ℕ}
    (h : (transcript T u n).length = n) {i : ℕ} (hi : i ≤ n) :
    transcript T u i = (transcript T u n).take i := by
  have hlen : (transcript T u i).length = i := transcript_length_eq_of_length_eq T u h i hi
  obtain ⟨y, hy, -, -⟩ := exists_lawfulFrom_transcriptFrom T u (n - i) (transcript T u i)
  have hsplit : transcript T u n = transcript T u i ++ y := by
    have h2 : transcriptFrom T u [] (i + (n - i)) =
        transcriptFrom T u (transcriptFrom T u [] i) (n - i) :=
      transcriptFrom_add T u [] i (n - i)
    have h3 : i + (n - i) = n := Nat.add_sub_of_le hi
    calc transcript T u n = transcriptFrom T u [] n := rfl
      _ = transcriptFrom T u [] (i + (n - i)) := by rw [h3]
      _ = transcriptFrom T u (transcriptFrom T u [] i) (n - i) := h2
      _ = transcript T u i ++ y := hy
  have htake : ∀ (l : List (E × Bool)) (m : ℕ), l.length = m → (l ++ y).take m = l := by
    intro l m hm
    rw [← hm]
    exact List.take_left
  rw [hsplit, htake (transcript T u i) i hlen]

/-! ## The finite-prefix identity -/

/-- **The bits of a lawful history determine its answer prefix.** -/
theorem seq_eq_histAns_of_bits (T : DecisionTree E) {u : E → Bool} {x : List (E × Bool)}
    (hL : Lawful T x) (hb : ∀ q ∈ x, u q.1 = q.2) :
    ∀ i, i < x.length → seq T u i = histAns x i := by
  have hx : transcript T u x.length = x := by
    have h0 := transcriptFrom_lawful T u x [] hL hb
    rwa [List.nil_append] at h0
  have hlen : (transcript T u x.length).length = x.length := by rw [hx]
  intro i hi
  have htake : transcript T u (i + 1) = x.take (i + 1) := by
    rw [transcript_take T u hlen (by omega), hx]
  rw [seq]
  change (Option.map Prod.snd (transcript T u (i + 1))[i]?) = histAns x i
  rw [htake, histAns_of_lt hi]
  have h1 : (x.take (i + 1))[i]? = some (x[i]'hi) := by
    rw [List.getElem?_take, ite_eq_left (by omega), List.getElem?_eq_getElem hi]
  rw [h1]
  rfl

/-- **The answer prefix determines the bits of a lawful history.** -/
theorem bits_of_seq_eq_histAns (T : DecisionTree E) {u : E → Bool} {x : List (E × Bool)}
    (hL : Lawful T x) (h : ∀ i, i < x.length → seq T u i = histAns x i) :
    ∀ q ∈ x, u q.1 = q.2 := by
  have hmain : ∀ i ≤ x.length, transcript T u i = x.take i := by
    intro i hi
    induction i with
    | zero => rfl
    | succ j ih =>
        have hj : j < x.length := by omega
        have ih' : transcript T u j = x.take j := ih (by omega)
        cases hs : T.step (transcript T u j) with
        | none =>
            have hnone : seq T u j = none := by
              rw [seq]
              change (Option.map Prod.snd (transcript T u (j + 1))[j]?) = none
              rw [transcript_succ_none T u j hs, ih', List.getElem?_eq_none, Option.map_none]
              rw [List.length_take]
              omega
            rw [h j hj, histAns_of_lt hj] at hnone
            exact absurd hnone (by simp)
        | some e =>
            have hlen_take : (x.take j).length = j := by
              rw [List.length_take]
              omega
            have hstep : transcript T u (j + 1) = x.take j ++ [(e, u e)] := by
              rw [transcript_succ_some T u j e hs, ih']
            have hseq : seq T u j = some (u e) := by
              rw [seq]
              change (Option.map Prod.snd (transcript T u (j + 1))[j]?) = some (u e)
              rw [hstep]
              simp [hlen_take]
            have hbit : u e = (x[j]'hj).2 := by
              have h1 : seq T u j = histAns x j := h j hj
              rw [hseq, histAns_of_lt hj] at h1
              exact Option.some.inj h1
            have hedge : T.step (x.take j) = some (x[j]'hj).1 :=
              lawfulFrom_step_take (pre := []) T hL hj
            have hedge' : e = (x[j]'hj).1 := by
              rw [ih'] at hs
              rw [hedge] at hs
              exact (Option.some.inj hs).symm
            rw [hstep]
            rw [show (e, u e) = x[j]'hj from by
              rw [hbit, hedge']]
            exact (List.take_succ_eq_append_getElem hj).symm
  have hlast : transcript T u x.length = x := by
    rw [hmain x.length (le_refl _), List.take_length]
  exact (transcript_eq_iff T u x).1 hlast |>.2

/-- **The exact finite-prefix identity.**  For a lawful history with distinct edges, the answer
stream agrees with the history's answer prefix exactly when the configuration agrees with the
history on the history's edges. -/
theorem seq_iff_bits (T : DecisionTree E) {u : E → Bool} {x : List (E × Bool)}
    (hL : Lawful T x) :
    (∀ i, i < x.length → seq T u i = histAns x i) ↔ (∀ q ∈ x, u q.1 = q.2) :=
  ⟨fun h => bits_of_seq_eq_histAns T hL h, fun h => seq_eq_histAns_of_bits T hL h⟩

/-! ## The one-step recursion of the answer stream

These two statements are the interface between the answer stream and the finite transcript.  They
are independent proofs of the interface announced by swarm member `m3` (direction d3, finding f1);
no file of that member is imported here. -/

/-- **The one-step recursion.**  The answer at step `k` is the tree's next step, read at the
transcript of length `k` and mapped through the configuration. -/
theorem seq_step (T : DecisionTree E) (u : E → Bool) (k : ℕ) :
    seq T u k = (T.step (transcript T u k)).map u := by
  cases hs : T.step (transcript T u k) with
  | none => rw [seq_of_step_none T u hs]; rfl
  | some e => rw [seq_of_step_some T u hs]; rfl

/-- The stream is `none` exactly at the steps where the tree halts. -/
theorem seq_eq_none_iff_step (T : DecisionTree E) (u : E → Bool) (k : ℕ) :
    seq T u k = none ↔ T.step (transcript T u k) = none := by
  rw [seq_step, Option.map_eq_none_iff]

/-- **The entry-by-entry finite-prefix identity.**  For any time `n` at which the transcript has
full length, the `i`-th answer is the `i`-th entry of that finite history; no freshness,
determinacy or halting hypothesis is used. -/
theorem seq_reads_history (T : DecisionTree E) (u : E → Bool) {n : ℕ}
    (h : (transcript T u n).length = n) {i : ℕ} (hi : i < n) :
    seq T u i = ((transcript T u n)[i]?).map Prod.snd := by
  rw [seq]
  change (Option.map Prod.snd (transcript T u (i + 1))[i]?) = _
  rw [transcript_take T u h (by omega), List.getElem?_take, ite_eq_left (by omega)]

/-! ## Halting in the language of the answer stream -/

/-- The answer at step `k` is `none` exactly when the transcript has already stopped growing by
step `k`. -/
theorem seq_eq_none_iff (T : DecisionTree E) (u : E → Bool) (k : ℕ) :
    seq T u k = none ↔ (transcript T u (k + 1)).length ≤ k := by
  rw [seq]
  change (Option.map Prod.snd (transcript T u (k + 1))[k]?) = none ↔
    (transcript T u (k + 1)).length ≤ k
  rw [Option.map_eq_none_iff, List.getElem?_eq_none_iff]

/-- Once a lawful history has halted, every later answer of the stream is `none`: halting is
absorbing on the answer stream too. -/
theorem seq_eq_none_of_halted (T : DecisionTree E) {u : E → Bool} {x : List (E × Bool)}
    (hL : Lawful T x) (hb : ∀ q ∈ x, u q.1 = q.2) (hstop : T.step x = none)
    {k : ℕ} (hk : x.length ≤ k) : seq T u k = none := by
  have hx : transcript T u x.length = x := by
    have h0 := transcriptFrom_lawful T u x [] hL hb
    rwa [List.nil_append] at h0
  have hstab : transcript T u (k + 1) = x := by
    have hstop' : T.step (transcriptFrom T u [] x.length) = none := by
      rw [show transcriptFrom T u [] x.length = x from hx]
      exact hstop
    have h1 : transcript T u (k + 1) = transcript T u x.length :=
      transcriptFrom_halted T u [] hstop' (by omega)
    rw [h1, hx]
  rw [seq]
  change (Option.map Prod.snd (transcript T u (k + 1))[k]?) = none
  rw [hstab, List.getElem?_eq_none (by omega), Option.map_none]

/-! ## The identity as a fibre identity on the canonical configuration space -/

section Law

variable {V : Type*} [Countable V]

omit [Countable V] in
/-- **The finite-prefix identity, as a set identity.**  On the canonical configuration space the
event that the answer stream follows the answer prefix of `x` is exactly the event that the
transcript of length `x.length` is `x`.  No distinctness of the edges of `x` is needed here. -/
theorem setOf_seq_eq (T : DecisionTree (Sym2 V)) {x : List (Sym2 V × Bool)} (hL : Lawful T x) :
    {ω : PercLib.CriticalLRP.Config V |
        ∀ i, i < x.length → seq T (LRP.Window.bitOf ω) i = histAns x i} =
      {ω : PercLib.CriticalLRP.Config V | transcript T (LRP.Window.bitOf ω) x.length = x} := by
  ext ω
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, seq_iff_bits T (u := LRP.Window.bitOf ω) hL,
    transcript_eq_iff]
  simp [hL]

/-- **The exact finite-prefix law on the canonical product measure.**  The mass of the event that
the adaptive answer stream follows the answer prefix of a lawful history `x` is the product of the
per-edge weights of the canonical product prefix theorem.  No halting hypothesis, no finite edge
type, and no vertex window appear. -/
theorem edgeMeasure_stream_prefix (π : Sym2 V → unitInterval) (T : DecisionTree (Sym2 V))
    {x : List (Sym2 V × Bool)} (hL : Lawful T x) (hnd : (x.map Prod.fst).Nodup) :
    PercLib.CriticalLRP.edgeMeasure π
        {ω : PercLib.CriticalLRP.Config V |
          ∀ i, i < x.length → seq T (LRP.Window.bitOf ω) i = histAns x i} =
      (x.map fun q => LRP.Window.propWeight (π q.1) (q.2 = true)).prod := by
  rw [setOf_seq_eq T hL]
  exact LRP.Window.edgeMeasure_transcript_of_lawful π hL hnd

/-- The answer prefix of a lawful history determines the history: two lawful histories of the same
length whose answer prefixes both describe the same answer stream coincide. -/
theorem eq_of_lawful_of_seq (T : DecisionTree E) {u : E → Bool} {x x' : List (E × Bool)}
    (hL : Lawful T x) (hL' : Lawful T x') (hlen : x.length = x'.length)
    (hx : ∀ i, i < x.length → seq T u i = histAns x i)
    (hx' : ∀ i, i < x'.length → seq T u i = histAns x' i) : x = x' := by
  have h1 : transcript T u x.length = x :=
    (transcript_eq_iff T u x).2 ⟨hL, bits_of_seq_eq_histAns T hL hx⟩
  have h2 : transcript T u x'.length = x' :=
    (transcript_eq_iff T u x').2 ⟨hL', bits_of_seq_eq_histAns T hL' hx'⟩
  rw [← hlen, h1] at h2
  exact h2

end Law

/-! ## The infinite adaptive answer transcript and its law

The space `ℕ → Option Bool` carries the product of the discrete measurable structure on
`Option Bool` (every set measurable); `Option Bool` has only three values, so this is the honest
`{0,1,∅}`-valued transcript space. -/

section FiniteDimensionalLaw

variable {V : Type*} [Countable V]

/-- The infinite adaptive answer transcript of a decision tree on the canonical edge set. -/
noncomputable def streamMap (T : DecisionTree (Sym2 V)) (ω : PercLib.CriticalLRP.Config V) :
    ℕ → Option Bool :=
  fun k => seq T (LRP.Window.bitOf ω) k

/-- Each coordinate of the answer transcript is measurable. -/
theorem measurableSet_seq_eq (T : DecisionTree (Sym2 V)) (k : ℕ) (b : Option Bool) :
    MeasurableSet {ω : PercLib.CriticalLRP.Config V | seq T (LRP.Window.bitOf ω) k = b} := by
  classical
  have hset : {ω : PercLib.CriticalLRP.Config V | seq T (LRP.Window.bitOf ω) k = b} =
      ⋃ (x : {x : List (Sym2 V × Bool) // (x[k]?).map Prod.snd = b}),
        {ω : PercLib.CriticalLRP.Config V |
          transcript T (LRP.Window.bitOf ω) (k + 1) = (x : List (Sym2 V × Bool))} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      refine ⟨⟨transcript T (LRP.Window.bitOf ω) (k + 1), ?_⟩, rfl⟩
      rw [seq] at h
      change (Option.map Prod.snd (transcript T (LRP.Window.bitOf ω) (k + 1))[k]?) = b at h
      exact h
    · rintro ⟨⟨x, hx⟩, hxe⟩
      rw [seq]
      change (Option.map Prod.snd (transcript T (LRP.Window.bitOf ω) (k + 1))[k]?) = b
      rw [hxe]
      exact hx
  rw [hset]
  exact MeasurableSet.iUnion fun x => LRP.Window.measurableSet_transcript T (k + 1) _

/-- The answer-transcript map is measurable. -/
theorem measurable_streamMap (T : DecisionTree (Sym2 V)) : Measurable (streamMap T) := by
  rw [measurable_pi_iff]
  intro k
  refine measurable_to_countable' fun b => ?_
  exact measurableSet_seq_eq T k b

/-- **The law of the infinite adaptive answer transcript** under the canonical product measure. -/
noncomputable def streamLaw (π : Sym2 V → unitInterval) (T : DecisionTree (Sym2 V)) :
    Measure (ℕ → Option Bool) :=
  (PercLib.CriticalLRP.edgeMeasure π).map (streamMap T)

/-- **The finite-dimensional marginal law of the infinite adaptive transcript.**  For a lawful
history with distinct edges, the mass of the answer-prefix cylinder is the product of the per-edge
weights: this is the finite-prefix law of `LRP.Window.edgeMeasure_transcript_of_lawful`, read on the
answer stream instead of on the transcript. -/
theorem streamLaw_prefix (π : Sym2 V → unitInterval) (T : DecisionTree (Sym2 V))
    {x : List (Sym2 V × Bool)} (hL : Lawful T x) (hnd : (x.map Prod.fst).Nodup) :
    streamLaw π T {f : ℕ → Option Bool | ∀ i, i < x.length → f i = histAns x i} =
      (x.map fun q => LRP.Window.propWeight (π q.1) (q.2 = true)).prod := by
  have hmeas : MeasurableSet {f : ℕ → Option Bool | ∀ i, i < x.length → f i = histAns x i} := by
    rw [show {f : ℕ → Option Bool | ∀ i, i < x.length → f i = histAns x i} =
        ⋂ i ∈ Finset.range x.length, {f : ℕ → Option Bool | f i = histAns x i} from by
      ext f
      simp [Finset.mem_range]]
    exact Finset.measurableSet_biInter _ fun i _ =>
      MeasurableSet.preimage (measurableSet_singleton _) (measurable_pi_apply i)
  rw [streamLaw, Measure.map_apply (measurable_streamMap T) hmeas]
  exact edgeMeasure_stream_prefix π T hL hnd

/-- The answer transcript's law is a probability law. -/
theorem streamLaw_univ (π : Sym2 V → unitInterval) (T : DecisionTree (Sym2 V)) :
    streamLaw π T univ = 1 := by
  rw [streamLaw, Measure.map_apply (measurable_streamMap T) MeasurableSet.univ]
  simp

/-- **The depth-`n` marginal is a probability law on the `3^n` coordinate patterns.**  For every
tree (halting or not) the masses of the coordinate-pattern cylinders of the answer transcript sum to
`1`.  Together with `streamLaw_prefix` (value on the `some`-patterns of lawful histories) and
`streamLaw_coordPattern_eq_zero_of_none` (patterns with a `none` entry vanish for a nonhalting tree)
this determines the depth-`n` marginal completely. -/
theorem sum_streamLaw_coordPattern (π : Sym2 V → unitInterval) (T : DecisionTree (Sym2 V)) (n : ℕ) :
    ∑ y : Fin n → Option Bool,
        streamLaw π T {f : ℕ → Option Bool | ∀ i : Fin n, f i.val = y i} = 1 := by
  classical
  have hmeas : ∀ y : Fin n → Option Bool,
      MeasurableSet {f : ℕ → Option Bool | ∀ i : Fin n, f i.val = y i} := by
    intro y
    have hpre : {f : ℕ → Option Bool | ∀ i : Fin n, f i.val = y i} =
        (fun f : ℕ → Option Bool => fun i : Fin n => f i.val) ⁻¹' {y} := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
    rw [hpre]
    exact MeasurableSet.preimage (measurableSet_singleton y)
      (measurable_pi_iff.2 fun i => measurable_pi_apply i.val)
  have hdisj : PairwiseDisjoint
      (↑(Finset.univ : Finset (Fin n → Option Bool)) : Set (Fin n → Option Bool))
      (fun y => {f : ℕ → Option Bool | ∀ i : Fin n, f i.val = y i}) := by
    intro y _ y' _ hyy'
    refine Set.disjoint_left.2 fun f hf hf' => ?_
    refine hyy' (funext fun i => ?_)
    rw [← hf i, hf' i]
  have hunion : (⋃ y ∈ (Finset.univ : Finset (Fin n → Option Bool)),
      {f : ℕ → Option Bool | ∀ i : Fin n, f i.val = y i}) = univ := by
    ext f
    simp only [Finset.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨fun i => f i.val, trivial, fun i => rfl⟩
  have hb := measure_biUnion_finset (μ := streamLaw π T) hdisj (fun y _ => hmeas y)
  rw [hunion, streamLaw_univ] at hb
  simpa using hb.symm

/-- **No `none` atom for a never-halting tree.**  If the tree's step is always a query, every
coordinate-`none` cylinder of the answer-transcript law has mass `0`. -/
theorem streamLaw_none_eq_zero_of_never_halts (T : DecisionTree (Sym2 V))
    (hT : ∀ L, T.step L ≠ none) (π : Sym2 V → unitInterval) (k : ℕ) :
    streamLaw π T {f : ℕ → Option Bool | f k = none} = 0 := by
  have hmeas : MeasurableSet {f : ℕ → Option Bool | f k = none} :=
    MeasurableSet.preimage (measurableSet_singleton _) (measurable_pi_apply k)
  rw [streamLaw, Measure.map_apply (measurable_streamMap _) hmeas]
  have hempty : (streamMap T) ⁻¹' {f : ℕ → Option Bool | f k = none} = ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, streamMap]
    rw [seq_eq_none_iff_step]
    exact hT _
  rw [hempty, measure_empty]

/-- **A coordinate pattern of a never-halting tree that contains a `none` entry has mass `0`.** -/
theorem streamLaw_coordPattern_eq_zero_of_none (T : DecisionTree (Sym2 V))
    (hT : ∀ L, T.step L ≠ none) (π : Sym2 V → unitInterval) (n : ℕ)
    {y : Fin n → Option Bool} (hy : ∃ i : Fin n, y i = none) :
    streamLaw π T {f : ℕ → Option Bool | ∀ i : Fin n, f i.val = y i} = 0 := by
  obtain ⟨i, hi⟩ := hy
  refine measure_mono_null ?_ (streamLaw_none_eq_zero_of_never_halts T hT π i.val)
  intro f hf
  simp only [Set.mem_ofPred_eq] at hf ⊢
  rw [hf i, hi]

end FiniteDimensionalLaw

/-! ## Nonhalting transcripts

The statement above assumes nothing about halting.  The genuinely adaptive tree of
`LRP.Window.Adaptive` on `Sym2 ℕ` never halts, so on its transcript no answer is ever `none`: the
law of the answer stream is not destroyed by an absorbing `none` tail. -/

/-- The adaptive tree's answer at every step is a genuine answer, never `none`. -/
theorem seq_adaptTree_ne_none (u : Sym2 ℕ → Bool) (k : ℕ) :
    seq LRP.Window.Adaptive.adaptTree u k ≠ none := by
  have hlen : (transcriptFrom LRP.Window.Adaptive.adaptTree u [] (k + 1)).length = k + 1 :=
    LRP.Window.Adaptive.adapt_transcript_length u (k + 1)
  have hlt : k < (transcriptFrom LRP.Window.Adaptive.adaptTree u [] (k + 1)).length := by
    rw [hlen]
    omega
  intro h
  rw [seq, List.getElem?_eq_getElem hlt] at h
  simp at h

/-- **No mass is lost to a `none` tail on the nonhalting tree.**  Every coordinate-`none`
cylinder is empty for `adaptTree`, so its answer-transcript law is carried by functions that are
nowhere `none`. -/
theorem streamLaw_adaptTree_none_eq_zero (π : Sym2 ℕ → unitInterval) (k : ℕ) :
    streamLaw π LRP.Window.Adaptive.adaptTree {f : ℕ → Option Bool | f k = none} = 0 :=
  streamLaw_none_eq_zero_of_never_halts _ (fun L => by
    rw [LRP.Window.Adaptive.adapt_step_eq]
    exact Option.some_ne_none _) π k

/-- The depth-`n` marginal of the genuinely adaptive tree's answer law: every pattern with a `none`
entry is null, so the `2^n` `some`-patterns carry the whole mass. -/
theorem adaptTree_coordPattern_eq_zero_of_none (π : Sym2 ℕ → unitInterval) (n : ℕ)
    {y : Fin n → Option Bool} (hy : ∃ i : Fin n, y i = none) :
    streamLaw π LRP.Window.Adaptive.adaptTree
        {f : ℕ → Option Bool | ∀ i : Fin n, f i.val = y i} = 0 :=
  streamLaw_coordPattern_eq_zero_of_none _ (fun L => by
    rw [LRP.Window.Adaptive.adapt_step_eq]
    exact Option.some_ne_none _) π n hy

/-- **The two-step marginal law of the genuinely adaptive tree.**  The second query of
`LRP.Window.Adaptive.adaptTree` is `natEdge (1, true)` exactly when the first answer is `true`, so
the event that the first two answers are both `true` is a single lawful history of length two and
carries the two-edge product weight.  This is the finite-prefix law read on the answer stream at a
depth where adaptivity is visible. -/
theorem adaptTree_streamLaw_two_step (π : Sym2 ℕ → unitInterval) :
    streamLaw π LRP.Window.Adaptive.adaptTree
        {f : ℕ → Option Bool | f 0 = some true ∧ f 1 = some true} =
      LRP.Window.propWeight (π (LRP.Window.Adaptive.natEdge (0, true))) True *
        LRP.Window.propWeight (π (LRP.Window.Adaptive.natEdge (1, true))) True := by
  have hL : Lawful LRP.Window.Adaptive.adaptTree
      [(LRP.Window.Adaptive.natEdge (0, true), true),
       (LRP.Window.Adaptive.natEdge (1, true), true)] := ⟨rfl, rfl, trivial⟩
  have hnd : (([(LRP.Window.Adaptive.natEdge (0, true), true),
      (LRP.Window.Adaptive.natEdge (1, true), true)] :
        List (Sym2 ℕ × Bool)).map Prod.fst).Nodup := by
    have hmap : ([(LRP.Window.Adaptive.natEdge (0, true), true),
        (LRP.Window.Adaptive.natEdge (1, true), true)] :
          List (Sym2 ℕ × Bool)).map Prod.fst =
        [LRP.Window.Adaptive.natEdge (0, true),
          LRP.Window.Adaptive.natEdge (1, true)] := rfl
    rw [hmap]
    refine List.nodup_cons.2 ⟨?_, List.nodup_singleton _⟩
    simp only [List.mem_singleton]
    intro h
    exact absurd (LRP.Window.Adaptive.natEdge_injective h) (by simp)
  have hset : {f : ℕ → Option Bool |
        ∀ i, i < ([(LRP.Window.Adaptive.natEdge (0, true), true),
          (LRP.Window.Adaptive.natEdge (1, true), true)] : List (Sym2 ℕ × Bool)).length →
          f i = histAns [(LRP.Window.Adaptive.natEdge (0, true), true),
            (LRP.Window.Adaptive.natEdge (1, true), true)] i} =
      {f : ℕ → Option Bool | f 0 = some true ∧ f 1 = some true} := by
    ext f
    constructor
    · intro h
      exact ⟨h 0 (by simp), h 1 (by simp)⟩
    · intro h i hi
      have h2 : i = 0 ∨ i = 1 := by
        have : (([(LRP.Window.Adaptive.natEdge (0, true), true),
          (LRP.Window.Adaptive.natEdge (1, true), true)] : List (Sym2 ℕ × Bool)).length) = 2 := rfl
        omega
      rcases h2 with rfl | rfl
      · simpa [histAns] using h.1
      · simpa [histAns] using h.2
  rw [← hset, streamLaw_prefix π LRP.Window.Adaptive.adaptTree hL hnd]
  simp

/-- The one-edge prefix law of the adaptive tree, read on the answer stream. -/
theorem adaptTree_streamLaw_prefix (π : Sym2 ℕ → unitInterval) :
    streamLaw π LRP.Window.Adaptive.adaptTree
        {f : ℕ → Option Bool |
          ∀ i, i < [(LRP.Window.Adaptive.natEdge (0, true), true)].length →
            f i = histAns [(LRP.Window.Adaptive.natEdge (0, true), true)] i} =
      LRP.Window.propWeight (π (LRP.Window.Adaptive.natEdge (0, true))) True := by
  have hL : Lawful LRP.Window.Adaptive.adaptTree
      [(LRP.Window.Adaptive.natEdge (0, true), true)] := ⟨rfl, trivial⟩
  have hnd : (([(LRP.Window.Adaptive.natEdge (0, true), true)] :
      List (Sym2 ℕ × Bool)).map Prod.fst).Nodup := by simp
  rw [streamLaw_prefix π LRP.Window.Adaptive.adaptTree hL hnd]
  simp

/-! ## Axiom audit -/

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamLaw.histAns_of_lt

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamLaw.lawfulFrom_take

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamLaw.lawfulFrom_step_take

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamLaw.transcript_take

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamLaw.seq_eq_histAns_of_bits

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamLaw.bits_of_seq_eq_histAns

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamLaw.seq_iff_bits

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamLaw.setOf_seq_eq

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamLaw.edgeMeasure_stream_prefix

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamLaw.eq_of_lawful_of_seq

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamLaw.measurableSet_seq_eq

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamLaw.measurable_streamMap

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw_prefix

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw_univ

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamLaw.seq_step

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamLaw.seq_eq_none_iff_step

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamLaw.seq_reads_history

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamLaw.seq_eq_none_iff

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamLaw.seq_eq_none_of_halted

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamLaw.seq_adaptTree_ne_none

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw_adaptTree_none_eq_zero

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamLaw.adaptTree_streamLaw_two_step

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamLaw.sum_streamLaw_coordPattern

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw_none_eq_zero_of_never_halts

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw_coordPattern_eq_zero_of_none

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamLaw.adaptTree_coordPattern_eq_zero_of_none

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamLaw.adaptTree_streamLaw_prefix

end StreamLaw
end LRP.ClusterReplay.AdaptiveSequence
