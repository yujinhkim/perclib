/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Ultramath swarm `smx2j9yfk`, member `m4`, direction (A): the exact finite-prefix identity
between the adaptive answer stream `LRP.ClusterReplay.AdaptiveSequence.seq` and the finite
history of the canonical product prefix theorem.

# The answer stream is exactly the bit of the finite history

`seq T u k` is the `k`-th coordinate of the transcript prefix of length `k+1`.  This file proves
that this definition loses nothing and invents nothing:

* `seq_eq_snd_getElem?` — for every history that has already reached length `> k` (in particular
  every longer prefix, and every infinite transcript) the answer at time `k` is literally the
  second component of the `k`-th entry: `seq T u k = (transcript T u n)[k]?.map Prod.snd`.
* `transcript_map_snd_eq` — the bits of the finite history of length `k` are the first `k`
  answers, as lists.
* `transcript_eq_of_seq_eq`, `seq_eq_of_transcript_eq`, `transcript_eq_iff_seq_eq` — the *exact*
  finite-prefix identity: two runs have the same finite history at time `k` if and only if they
  have the same answer stream up to time `k`.  The forward direction carries no halting
  hypothesis (a halted run produces `seq = none` at every later position and stops growing); the
  converse carries the nonhalting hypothesis `(transcript T u k).length = k`, which is exactly
  what a run that is still going at time `k` satisfies.
* `transcript_length_eq_min` — after `k` steps the transcript has length `min k L`, where `L` is
  its length at time `k`.  A run that halts keeps its length forever, so `seq` stays `none` from
  then on and no answer is invented.

None of this is an assumption about the tree: it holds for an arbitrary `DecisionTree E`, in
particular for the cap-aware replay tree of `ReplayTree.lean` (which may halt) and for the
genuinely nonhalting adaptive tree of `LRP.Window.Adaptive` (`AdaptiveStream.lean`).
-/
module
public import PercLib.CriticalLRP.Analysis.DecisionTree.AnswerStream

/-!
# The exact finite-prefix identity between `seq` and the finite history
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

namespace LRP.ClusterReplay.AdaptiveSequence

open LRP.Tree

variable {E : Type*}

/-! ## The production transcript API, restated at `transcript` and `k + 1`

The production lemmas are stated for `transcriptFrom T u [] k`; the restatements below let the
proofs stay in the `transcript` notation. -/

theorem transcript_succ_of_step_some (T : DecisionTree E) (u : E → Bool) {k : ℕ} {e : E}
    (h : T.step (transcript T u k) = some e) :
    transcript T u (k + 1) = transcript T u k ++ [(e, u e)] :=
  transcriptFrom_succ_some T u [] k e h

theorem transcript_succ_of_step_none (T : DecisionTree E) (u : E → Bool) {k : ℕ}
    (h : T.step (transcript T u k) = none) : transcript T u (k + 1) = transcript T u k :=
  transcriptFrom_succ_none T u [] k h

theorem transcript_halted (T : DecisionTree E) (u : E → Bool) {m : ℕ}
    (h : T.step (transcript T u m) = none) {k : ℕ} (hk : m ≤ k) :
    transcript T u k = transcript T u m :=
  transcriptFrom_halted T u [] h hk

theorem transcript_length_le_self (T : DecisionTree E) (u : E → Bool) (k : ℕ) :
    (transcript T u k).length ≤ k := by
  simpa only [transcript, List.length_nil, Nat.zero_add] using transcriptFrom_length_le T u [] k

theorem transcript_halt_or_length (T : DecisionTree E) (u : E → Bool) (k : ℕ) :
    (transcript T u k).length = k ∨ ∃ j < k, T.step (transcript T u j) = none := by
  simpa only [transcript, List.length_nil, Nat.zero_add] using exists_halt_or_length T u [] k

/-! ## Halting is exactly `seq = none` -/

/-- `seq` is `none` exactly at the positions where the tree halts. -/
theorem seq_eq_none_iff (T : DecisionTree E) (u : E → Bool) (k : ℕ) :
    seq T u k = none ↔ T.step (transcript T u k) = none := by
  constructor
  · intro h
    cases hs : T.step (transcript T u k) with
    | none => rfl
    | some e =>
        rw [seq_of_step_some T u hs] at h
        exact absurd h (by simp)
  · intro h
    exact seq_of_step_none T u h

/-- `seq` is `some` exactly at the positions where the tree queries an edge. -/
theorem seq_isSome_iff (T : DecisionTree E) (u : E → Bool) (k : ℕ) :
    (seq T u k).isSome = true ↔ (T.step (transcript T u k)).isSome = true := by
  cases hs : T.step (transcript T u k) with
  | none => rw [seq_of_step_none T u hs]; simp
  | some e => rw [seq_of_step_some T u hs]; simp

/-- The answer at `k` is the bit of the edge the tree queries at `k`. -/
theorem seq_eq_some_iff (T : DecisionTree E) (u : E → Bool) (k : ℕ) (b : Bool) :
    seq T u k = some b ↔ ∃ e, T.step (transcript T u k) = some e ∧ u e = b := by
  constructor
  · intro h
    cases hs : T.step (transcript T u k) with
    | none =>
        rw [seq_of_step_none T u hs] at h
        exact absurd h (by simp)
    | some e =>
        rw [seq_of_step_some T u hs] at h
        exact ⟨e, rfl, Option.some.inj h⟩
  · rintro ⟨e, he, rfl⟩
    exact seq_of_step_some T u he

/-! ## One step, written with `seq` instead of with the configuration -/

/-- One step of the tree in terms of the answer stream: the history grows by the queried edge
paired with the answer at that position. -/
theorem transcript_succ_eq_append (T : DecisionTree E) (u : E → Bool) {k : ℕ} {e : E}
    (h : T.step (transcript T u k) = some e) :
    transcript T u (k + 1) = transcript T u k ++ [(e, (seq T u k).getD false)] := by
  rw [transcript_succ_of_step_some T u h, seq_of_step_some T u h]
  rfl

/-- In the halting case the history does not change and no answer is produced. -/
theorem transcript_succ_eq_self (T : DecisionTree E) (u : E → Bool) {k : ℕ}
    (h : T.step (transcript T u k) = none) : transcript T u (k + 1) = transcript T u k :=
  transcript_succ_of_step_none T u h

/-! ## Same answers, same history -/

/-- **The answer stream determines the history.**  If two runs of the tree have produced the same
answers up to time `k`, then their finite histories at time `k` coincide.  There is no halting
hypothesis: a halt produces `seq = none` at every later position and stops the history. -/
theorem transcript_eq_of_seq_eq (T : DecisionTree E) {u v : E → Bool} :
    ∀ {k : ℕ}, (∀ j < k, seq T u j = seq T v j) → transcript T u k = transcript T v k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
      intro h
      have htr : transcript T u k = transcript T v k := ih fun j hj => h j (Nat.lt_succ_of_lt hj)
      have hseq := h k (Nat.lt_succ_self k)
      cases hs : T.step (transcript T u k) with
      | none =>
          have hs' : T.step (transcript T v k) = none := by rw [← htr]; exact hs
          rw [transcript_succ_of_step_none T u hs, transcript_succ_of_step_none T v hs', htr]
      | some e =>
          have hs' : T.step (transcript T v k) = some e := by rw [← htr]; exact hs
          have hb : u e = v e := by
            rw [seq_of_step_some T u hs, seq_of_step_some T v hs'] at hseq
            exact Option.some.inj hseq
          rw [transcript_succ_of_step_some T u hs, transcript_succ_of_step_some T v hs', htr,
            hb]

/-! ## Length accounting

After `k` steps the transcript has length `min k L`, where `L` is its length at time `k`: the
length grows by exactly one per step while the tree is still querying, and is constant from the
first halt on. -/

theorem transcript_length_succ_le (T : DecisionTree E) (u : E → Bool) (k : ℕ) :
    (transcript T u (k + 1)).length ≤ (transcript T u k).length + 1 := by
  cases hs : T.step (transcript T u k) with
  | none =>
      rw [transcript_succ_of_step_none T u hs]
      omega
  | some e =>
      rw [transcript_succ_of_step_some T u hs, List.length_append, List.length_singleton]

theorem transcript_length_le_succ (T : DecisionTree E) (u : E → Bool) (k : ℕ) :
    (transcript T u k).length ≤ (transcript T u (k + 1)).length := by
  cases hs : T.step (transcript T u k) with
  | none => rw [transcript_succ_of_step_none T u hs]
  | some e =>
      rw [transcript_succ_of_step_some T u hs, List.length_append, List.length_singleton]
      omega

theorem transcript_length_mono (T : DecisionTree E) (u : E → Bool) :
    ∀ {j k : ℕ}, j ≤ k → (transcript T u j).length ≤ (transcript T u k).length := by
  intro j k hjk
  induction k with
  | zero => rw [Nat.le_zero.1 hjk]
  | succ k ih =>
      rcases Nat.lt_or_ge j (k + 1) with hlt | hge
      · exact (ih (Nat.lt_succ_iff.1 hlt)).trans (transcript_length_le_succ T u k)
      · rw [le_antisymm hjk hge]

/-- A dual lower bound: `k - j` more steps add at most `k - j` edges. -/
theorem transcript_length_le_add (T : DecisionTree E) (u : E → Bool) :
    ∀ {j k : ℕ}, j ≤ k → (transcript T u k).length ≤ (transcript T u j).length + (k - j) := by
  intro j k hjk
  induction k with
  | zero =>
      rw [Nat.le_zero.1 hjk]
      simp
  | succ k ih =>
      rcases Nat.lt_or_ge j (k + 1) with hlt | hge
      · have h1 := transcript_length_succ_le T u k
        have h2 := ih (Nat.lt_succ_iff.1 hlt)
        have hsub : k + 1 - j = k - j + 1 := by omega
        rw [hsub]
        omega
      · have hje : j = k + 1 := le_antisymm hjk hge
        subst hje
        simp

/-- The transcript at time `j` is the initial segment of the transcript at time `k ≥ j`. -/
theorem transcript_eq_take (T : DecisionTree E) (u : E → Bool) :
    ∀ {j k : ℕ}, j ≤ k → transcript T u j = (transcript T u k).take (transcript T u j).length := by
  intro j k hjk
  induction k with
  | zero => rw [Nat.le_zero.1 hjk, List.take_length]
  | succ k ih =>
      rcases Nat.lt_or_ge j (k + 1) with hlt | hge
      · have hjk' : j ≤ k := Nat.lt_succ_iff.1 hlt
        have hmono := transcript_length_mono T u hjk'
        rw [ih hjk', List.length_take, Nat.min_eq_left hmono]
        cases hs : T.step (transcript T u k) with
        | none => rw [transcript_succ_of_step_none T u hs]
        | some e =>
            rw [transcript_succ_of_step_some T u hs, List.take_append,
              Nat.sub_eq_zero_of_le hmono, List.take_zero, List.append_nil]
      · have hje : j = k + 1 := le_antisymm hjk hge
        subst hje
        rw [List.take_length]

/-- **After `k` steps the transcript has length `min k L`**, `L` being its length at time `k`. -/
theorem transcript_length_eq_min (T : DecisionTree E) (u : E → Bool) {j k : ℕ} (hjk : j ≤ k) :
    (transcript T u j).length = min j (transcript T u k).length := by
  set L := (transcript T u k).length with hL
  have hmono : (transcript T u j).length ≤ L := transcript_length_mono T u hjk
  have hle : (transcript T u j).length ≤ j := transcript_length_le_self T u j
  refine le_antisymm (Nat.le_min.mpr ⟨hle, hmono⟩) ?_
  rcases Nat.lt_or_ge L j with hLj | hjL
  · rw [Nat.min_eq_right (le_of_lt hLj)]
    by_contra hcon
    have hlt : (transcript T u j).length < L := lt_of_not_ge hcon
    rcases transcript_halt_or_length T u j with hlen | ⟨m, hm, hstep⟩
    · omega
    · have h1 : transcript T u j = transcript T u m := transcript_halted T u hstep (le_of_lt hm)
      have h2 : transcript T u k = transcript T u m :=
        transcript_halted T u hstep (le_trans (le_of_lt hm) hjk)
      have hval : (transcript T u j).length = L := by rw [hL, h2, ← h1]
      omega
  · rw [Nat.min_eq_left hjL]
    by_contra hcon
    have hlt : (transcript T u j).length < j := lt_of_not_ge hcon
    rcases transcript_halt_or_length T u j with hlen | ⟨m, hm, hstep⟩
    · omega
    · have h1 : transcript T u j = transcript T u m := transcript_halted T u hstep (le_of_lt hm)
      have h2 : transcript T u k = transcript T u m :=
        transcript_halted T u hstep (le_trans (le_of_lt hm) hjk)
      have hval : L = (transcript T u j).length := by rw [hL, h2, ← h1]
      omega

/-- **The answer at `k` is the `k`-th entry of every sufficiently long history.** -/
theorem seq_eq_snd_getElem? (T : DecisionTree E) (u : E → Bool) {k n : ℕ}
    (hn : k < (transcript T u n).length) :
    seq T u k = (transcript T u n)[k]?.map Prod.snd := by
  have hstep_le : k + 1 ≤ n :=
    Nat.succ_le_of_lt (lt_of_lt_of_le hn (transcript_length_le_self T u n))
  have htuk : transcript T u (k + 1) = (transcript T u n).take (k + 1) := by
    rw [transcript_eq_take T u hstep_le, transcript_length_eq_min T u hstep_le,
      Nat.min_eq_left (Nat.succ_le_of_lt hn)]
  rw [show seq T u k = ((transcript T u (k + 1))[k]?).map Prod.snd from rfl, htuk,
    List.getElem?_take, ite_eq_left (Nat.lt_succ_self k)]

/-- **The bits of the finite history of length `k` are the first `k` answers.** -/
theorem transcript_map_snd_eq (T : DecisionTree E) (u : E → Bool) {k : ℕ}
    (h : (transcript T u k).length = k) :
    (transcript T u k).map Prod.snd = List.ofFn (fun j : Fin k => (seq T u j).getD false) := by
  refine List.ext_getElem ?_ fun i h1 h2 => ?_
  · simp [h]
  · rw [List.getElem_map, List.getElem_ofFn]
    have h1' : i < (transcript T u k).length := by simpa using h1
    have hseq := seq_eq_snd_getElem? T u (k := i) (n := k) (by omega)
    rw [hseq, List.getElem?_eq_getElem h1']
    rfl

/-! ## Same history, same answers -/

/-- **The history determines the answer stream.**  If the finite histories at time `k` coincide
and one of them has actually grown to length `k` (the tree has not halted before `k`), then the
answers up to time `k` coincide.  The nonhalting hypothesis is needed in this direction: it makes
the `j`-th entry of the history exist, hence be the `j`-th answer. -/
theorem seq_eq_of_transcript_eq (T : DecisionTree E) {u v : E → Bool} {k : ℕ}
    (hlen : (transcript T u k).length = k) (htr : transcript T u k = transcript T v k) :
    ∀ j < k, seq T u j = seq T v j := by
  have hlenv : (transcript T v k).length = k := by rw [← htr, hlen]
  have htake : ∀ (w : E → Bool), (transcript T w k).length = k →
      transcript T w k = transcript T u k →
      ∀ j < k, transcript T w (j + 1) = (transcript T u k).take (j + 1) := by
    intro w hw hwtr j hj
    have h1 : transcript T w (j + 1) = (transcript T w k).take (j + 1) := by
      rw [transcript_eq_take T w (Nat.succ_le_of_lt hj),
        transcript_length_eq_min T w (Nat.succ_le_of_lt hj), hw, Nat.min_eq_left (by omega)]
    rw [h1, hwtr]
  intro j hj
  rw [show seq T u j = ((transcript T u (j + 1))[j]?).map Prod.snd from rfl,
    show seq T v j = ((transcript T v (j + 1))[j]?).map Prod.snd from rfl,
    htake u hlen rfl j hj, htake v hlenv htr.symm j hj]

/-- **The exact finite-prefix identity.**  A run that is still going at time `k` has the same
finite history as another run exactly when the two answer streams agree up to time `k`. -/
theorem transcript_eq_iff_seq_eq (T : DecisionTree E) {u v : E → Bool} {k : ℕ}
    (hlen : (transcript T u k).length = k) :
    transcript T u k = transcript T v k ↔ ∀ j < k, seq T u j = seq T v j :=
  ⟨seq_eq_of_transcript_eq T hlen, transcript_eq_of_seq_eq T⟩

end LRP.ClusterReplay.AdaptiveSequence
