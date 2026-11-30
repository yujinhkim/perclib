/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Ultramath swarm `smx2j9yfk`, member `m4`, direction (A): the finite-prefix law of the adaptive
answer stream, i.e. the exact finite-prefix identity transported into the existing canonical
product prefix theorem.

# The law of the answer stream is the canonical product prefix theorem

The canonical product prefix theorem (`LRP.Window.edgeMeasure_transcript_of_lawful`, from the
accepted swarm `smx0r4i5b/m2` candidate) computes the mass of the event that the *finite history*
of a decision tree is a given lawful list `x`:

`edgeMeasure π {ω | transcript T (bitOf ω) x.length = x}
  = ∏ q ∈ x, propWeight (π q.1) (q.2 = true)`.

The decision tree's own output, and what the entropy chain rules consume, is however the *answer
stream* `fun k => seq T u k`.  This file identifies the two events exactly and transfers the
theorem:

* `transcript_eq_take_of_lawful` — along a lawful `x`, a run whose answers are the bits of `x`
  has `transcript T u n = x.take n` for every `n ≤ x.length`;
* `bit_eq_of_seq_of_lawful` — hence the configuration agrees with `x` on the edges of `x`;
* `transcript_eq_of_lawful_of_seq` — hence the finite history is exactly `x`;
* `seq_event_eq_transcript_event` — **the exact event identity**
  `{ω | ∀ j < x.length, seq T (bitOf ω) j = some (x[j]).2}
    = {ω | transcript T (bitOf ω) x.length = x}`;
* `edgeMeasure_seq_of_lawful`, `longRangeMeasure_seq_of_lawful` — **the finite-prefix law of the
  answer stream**, with the same product of one-edge weights, in the generic `propWeight` form and
  in the model's own `bem` weights.

No halting hypothesis occurs: the list `x` is an arbitrary lawful prefix (possibly the last one
before a halt), `x.length` bounds every index that is used, and `seq` is `Option`-valued
throughout.
-/
module
public import PercLib.CriticalLRP.Analysis.DecisionTree.PrefixIdentity

/-!
# The answer stream's finite-prefix law on the canonical product measure
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace LRP
namespace ClusterReplay

open LRP.Tree LRP.Window

variable {E : Type*}

/-! ## Splitting a lawful run at a position -/

/-- A lawful finite run splits at any cut into two lawful pieces. -/
theorem lawfulFrom_append (T : DecisionTree E) (pre y z : List (E × Bool)) :
    LawfulFrom T pre (y ++ z) ↔ LawfulFrom T pre y ∧ LawfulFrom T (pre ++ y) z := by
  induction y generalizing pre with
  | nil => simp [lawfulFrom_nil]
  | cons q rest ih =>
      have hassoc : (pre ++ [q]) ++ rest = pre ++ (q :: rest) := by
        rw [List.append_assoc]; rfl
      change (T.step pre = some q.1 ∧ LawfulFrom T (pre ++ [q]) (rest ++ z)) ↔
        ((T.step pre = some q.1 ∧ LawfulFrom T (pre ++ [q]) rest) ∧
          LawfulFrom T (pre ++ (q :: rest)) z)
      rw [ih (pre ++ [q]), hassoc]
      tauto

/-- **The tree's step at position `j` of a lawful run is the `j`-th edge of the run.** -/
theorem lawfulFrom_step_take (T : DecisionTree E) {pre x : List (E × Bool)}
    (h : LawfulFrom T pre x) {j : ℕ} (hj : j < x.length) :
    T.step (pre ++ x.take j) = some (x[j]).1 := by
  have h' : LawfulFrom T pre (x.take j ++ x.drop j) := by
    rw [List.take_append_drop]; exact h
  have htake := ((lawfulFrom_append T pre (x.take j) (x.drop j)).1 h').2
  rw [List.drop_eq_getElem_cons hj] at htake
  exact htake.1

/-! ## From the answers back to the history -/

/-- **Along a lawful run whose bits are the answers, the history is the initial segment.** -/
theorem transcript_eq_take_of_lawful (T : DecisionTree E) {u : E → Bool} {x : List (E × Bool)}
    (hl : Lawful T x) (hb : ∀ j : Fin x.length, AdaptiveSequence.seq T u j = some (x[j]).2) :
    ∀ {n : ℕ}, n ≤ x.length → transcript T u n = x.take n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro hn
      have hn' : n ≤ x.length := Nat.le_of_lt (Nat.lt_of_succ_le hn)
      have hlt : n < x.length := Nat.lt_of_succ_le hn
      have htr : transcript T u n = x.take n := ih hn'
      have hstep : T.step (transcript T u n) = some (x[n]).1 := by
        rw [htr]
        simpa using lawfulFrom_step_take T hl hlt
      have hseq : AdaptiveSequence.seq T u n = some (x[n]).2 := by
        simpa [List.get_eq_getElem] using hb ⟨n, hlt⟩
      have hbval : u (x[n]).1 = (x[n]).2 := by
        rw [AdaptiveSequence.seq_of_step_some T u hstep] at hseq
        exact Option.some.inj hseq
      have htake : x.take n ++ [x[n]] = x.take (n + 1) := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt]
        simp
      rw [AdaptiveSequence.transcript_succ_of_step_some T u hstep, htr, hbval]
      exact htake

/-- The configuration agrees with the bits of a lawful run whose answers are those bits. -/
theorem bit_eq_of_seq_of_lawful (T : DecisionTree E) {u : E → Bool} {x : List (E × Bool)}
    (hl : Lawful T x) (hb : ∀ j : Fin x.length, AdaptiveSequence.seq T u j = some (x[j]).2) :
    ∀ q ∈ x, u q.1 = q.2 := by
  intro q hq
  obtain ⟨j, hj, rfl⟩ := (List.mem_iff_getElem).1 hq
  have htr : transcript T u j = x.take j := transcript_eq_take_of_lawful T hl hb (le_of_lt hj)
  have hstep : T.step (transcript T u j) = some (x[j]).1 := by
    rw [htr]
    simpa using lawfulFrom_step_take T hl hj
  have hseq : AdaptiveSequence.seq T u j = some (x[j]).2 := by
    simpa [List.get_eq_getElem] using hb ⟨j, hj⟩
  rw [AdaptiveSequence.seq_of_step_some T u hstep] at hseq
  exact Option.some.inj hseq

/-- **The answers of a lawful run reproduce the run.**  If the answer stream starts with the bits
of a lawful list `x`, then the finite history of length `x.length` is exactly `x`. -/
theorem transcript_eq_of_lawful_of_seq (T : DecisionTree E) {u : E → Bool} {x : List (E × Bool)}
    (hl : Lawful T x) (hb : ∀ j : Fin x.length, AdaptiveSequence.seq T u j = some (x[j]).2) :
    transcript T u x.length = x := by
  have h := transcriptFrom_lawful T u x [] hl (bit_eq_of_seq_of_lawful T hl hb)
  simpa only [List.nil_append, transcript] using h

variable {V : Type*} [Countable V]

omit [Countable V] in
/-- **The exact finite-prefix event identity.**  For a lawful prefix `x` of the tree, the event
that the answer stream starts with the bits of `x` is *exactly* the event that the finite history
of length `x.length` is `x`. -/
theorem seq_event_eq_transcript_event (T : DecisionTree (Sym2 V)) {x : List (Sym2 V × Bool)}
    (hl : Lawful T x) :
    {ω : PercLib.CriticalLRP.Config V |
        ∀ j : Fin x.length, AdaptiveSequence.seq T (bitOf ω) j = some (x[j]).2}
      = {ω : PercLib.CriticalLRP.Config V | transcript T (bitOf ω) x.length = x} := by
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor
  · exact fun hb => transcript_eq_of_lawful_of_seq T hl hb
  · intro htr j
    have hn : (j : ℕ) < (transcript T (bitOf ω) x.length).length := by rw [htr]; exact j.2
    rw [AdaptiveSequence.seq_eq_snd_getElem? T (bitOf ω) hn, htr,
      List.getElem?_eq_getElem j.2]
    rfl

/-- **The finite-prefix law of the answer stream**, in the generic per-edge weight form: identical
to the canonical product prefix theorem of the *history*, because the two events coincide. -/
theorem edgeMeasure_seq_of_lawful (π : Sym2 V → unitInterval) {T : DecisionTree (Sym2 V)}
    {x : List (Sym2 V × Bool)} (hl : Lawful T x) (hnd : (x.map Prod.fst).Nodup) :
    PercLib.CriticalLRP.edgeMeasure π
        {ω : PercLib.CriticalLRP.Config V |
          ∀ j : Fin x.length, AdaptiveSequence.seq T (bitOf ω) j = some (x[j]).2}
      = (x.map fun q => propWeight (π q.1) (q.2 = true)).prod := by
  rw [seq_event_eq_transcript_event T hl, edgeMeasure_transcript_of_lawful π hl hnd]

/-- **The finite-prefix law of the answer stream** in the model's own weights `bem`. -/
theorem longRangeMeasure_seq_of_lawful (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0)
    {T : DecisionTree (Sym2 V)} {x : List (Sym2 V × Bool)} (hl : Lawful T x)
    (hnd : (x.map Prod.fst).Nodup) :
    PercLib.CriticalLRP.longRangeMeasure J hJ β
        {ω : PercLib.CriticalLRP.Config V |
          ∀ j : Fin x.length, AdaptiveSequence.seq T (bitOf ω) j = some (x[j]).2}
      = (x.map fun q => ENNReal.ofReal (LRP.bem J (β : ℝ) q.1 q.2)).prod := by
  rw [seq_event_eq_transcript_event T hl, longRangeMeasure_transcript_of_lawful J hJ β hl hnd]

end ClusterReplay
end LRP
