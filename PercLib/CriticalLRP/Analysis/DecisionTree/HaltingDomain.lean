module

public import PercLib.CriticalLRP.Analysis.DecisionTree.PrefixIdentity
public import PercLib.CriticalLRP.Analysis.DecisionTree.Replay
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Entropy.InfiniteInstance

/-!
# The halting domain of an adaptive transcript

`LRP.Tree.transcriptFrom T u pre k` is a *partial* object wearing total clothes: a step that
returns `none` freezes the transcript, so `transcriptFrom T u [] k` is a list of length `min k j`
where `j` is the first halting step (or `k` if the run never halts).  Every statement about "the
transcript at time `k`", and every statement about the adaptive answer
`AdaptiveSequence.seq T u k`, therefore has an implicit halting case, and a proof that silently
assumes growth is wrong on environments that halt.

This file makes the domain explicit and proves that nothing else is needed:

* `transcriptFrom_nil_eq_iff` — the exact characterisation of the transcript at time `k`, with the
  halting disjunct `y.length < k ∧ T.step y = none` spelled out.  (Production's
  `LRP.Tree.transcript_eq_iff` is the case `k = y.length`.)
* `transcriptFrom_eq_of_agree`, `exists_finset_decides_transcript` — the transcript at time `k` is
  decided by the finitely many bits it has read: this is the finite-cylinder content of a halting
  event, in measure-free form.
* `seq_eq_none_iff`, `seq_eq_none_iff_haltTime?`, `seq_exists_iff_haltTime?` — definedness of the
  adaptive answer at `k` is exactly "the first halting step `j` (if any) has not been reached";
  the domain is the initial segment `{0, …, j - 1}`.
* `transcriptFrom_length_eq_of_haltTime?` — the transcript's length is `min k j`.
* `replayTree_halt_iff_stalled` — for the canonical cap-aware replay tree the halting step is
  exactly the exploration's `Stalled`.
* `star_closed_haltTime?_eq_none` — the cap does **not** force halting: on the closed star with
  `2 ≤ n` the canonical replay tree never halts, so `seq` is defined at every `k`.  Non-halting
  transcripts are preserved, not assumed away.
* `exists_haltTime?_le_of_cand_subset` — conversely, a finite candidate cover bounds the halting
  time, so the halting domain is a finiteness phenomenon.

Nothing here assumes that the transcript halts, and nothing here asserts the finite-prefix identity
or any law of the infinite transcript; see `REPORT.md` for the gap list.
-/

@[expose] public section

set_option autoImplicit false

namespace LRP
namespace Tree

variable {E : Type*}

/-! ## The exact transcript at time `k`, halting branch included -/

/-- **The transcript at time `k`, exactly.**  A list `y` is the transcript after `k` steps from the
empty prefix iff `y` is lawful, the configuration agrees with the recorded bits, and either `y` has
exactly `k` entries or `y` is shorter than `k` and the tree has already halted on `y`.  The second
disjunct is the halting branch that `transcript_eq_iff` (the case `k = y.length`) hides. -/
theorem transcriptFrom_nil_eq_iff (T : DecisionTree E) (u : E → Bool) (k : ℕ)
    (y : List (E × Bool)) :
    transcriptFrom T u [] k = y ↔
      Lawful T y ∧ (∀ q ∈ y, u q.1 = q.2) ∧
        (y.length = k ∨ y.length < k ∧ T.step y = none) := by
  constructor
  · intro h
    obtain ⟨x, hx, hl, hb⟩ := exists_lawfulFrom_transcriptFrom T u k []
    rw [h, List.nil_append] at hx
    subst hx
    have hle : y.length ≤ k := by
      have hle := transcriptFrom_length_le T u [] k
      rw [h, List.length_nil] at hle
      omega
    refine ⟨hl, hb, ?_⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inr ⟨hlt, (transcriptFrom_halted_at T u [] y (k := k)
        (by rw [h, List.nil_append]) hlt).1⟩
    · exact Or.inl heq
  · rintro ⟨hl, hb, hlen | ⟨hlt, hhalt⟩⟩
    · have hylen : transcriptFrom T u [] y.length = y := by
        have hylen := transcriptFrom_lawful T u y [] hl hb
        simpa using hylen
      rw [← hlen]
      exact hylen
    · have hylen : transcriptFrom T u [] y.length = y := by
        have hylen := transcriptFrom_lawful T u y [] hl hb
        simpa using hylen
      rw [transcriptFrom_halted T u []
        (m := y.length) (by rw [hylen]; exact hhalt) (le_of_lt hlt), hylen]

/-- The named transcript of `T` is the cumulative one from the empty prefix. -/
theorem transcript_eq_transcriptFrom (T : DecisionTree E) (u : E → Bool) (k : ℕ) :
    transcript T u k = transcriptFrom T u [] k := rfl

/-! ## The finite-decision (cylinder) content of a halting event -/

/-- **The transcript at time `k` is decided by the bits it has read.**  If two configurations agree
on every edge occurring in the transcript at time `k`, the transcripts at time `k` coincide — in
particular they halt at the same time, so "the run has halted by `k`" is a finite-cylinder event. -/
theorem transcriptFrom_eq_of_agree (T : DecisionTree E) (u u' : E → Bool) (k : ℕ)
    (h : ∀ q ∈ transcriptFrom T u [] k, u' q.1 = u q.1) :
    transcriptFrom T u' [] k = transcriptFrom T u [] k := by
  obtain ⟨hl, hb, hcase⟩ :=
    (transcriptFrom_nil_eq_iff T u k (transcriptFrom T u [] k)).1 rfl
  exact (transcriptFrom_nil_eq_iff T u' k (transcriptFrom T u [] k)).2
    ⟨hl, fun q hq => (h q hq).trans (hb q hq), hcase⟩

/-- **A finite set of edges decides the transcript at time `k`**, namely the edges the tree has
read.  No halting hypothesis: the statement covers both the growing and the frozen case. -/
theorem exists_finset_decides_transcript (T : DecisionTree E) (u : E → Bool) (k : ℕ) :
    ∃ D : Finset E, ∀ u' : E → Bool, (∀ e ∈ D, u' e = u e) →
      transcriptFrom T u' [] k = transcriptFrom T u [] k := by
  classical
  refine ⟨(transcriptFrom T u [] k).toFinset.image Prod.fst, fun u' hu' => ?_⟩
  refine transcriptFrom_eq_of_agree T u u' k fun q hq => ?_
  exact hu' q.1 (Finset.mem_image_of_mem Prod.fst (List.mem_toFinset.2 hq))

/-- **A halting event is a stable prefix event.**  Past the end of the transcript the event "the
transcript at time `k` is `x`" is exactly "the transcript at time `x.length` is `x` and the tree
has halted at `x`": the time `k` adds no information, which is why the prefix law at the
transcript's own length also gives the mass of the halting event at every later time. -/
theorem transcriptFrom_eq_iff_of_lt (T : DecisionTree E) (u : E → Bool) {k : ℕ}
    {x : List (E × Bool)} (hlt : x.length < k) :
    transcriptFrom T u [] k = x ↔ transcriptFrom T u [] x.length = x ∧ T.step x = none := by
  rw [transcriptFrom_nil_eq_iff, transcriptFrom_nil_eq_iff]
  constructor
  · rintro ⟨hl, hb, hlen | ⟨-, hhalt⟩⟩
    · omega
    · exact ⟨⟨hl, hb, Or.inl rfl⟩, hhalt⟩
  · rintro ⟨⟨hl, hb, -⟩, hhalt⟩
    exact ⟨hl, hb, Or.inr ⟨hlt, hhalt⟩⟩

/-! ## The hypotheses of the prefix law at the actual transcript -/

/-- The actual transcript at any time is a lawful prefix, whether or not the tree will halt. -/
theorem lawful_transcript (T : DecisionTree E) (u : E → Bool) (k : ℕ) :
    Lawful T (transcript T u k) := by
  obtain ⟨y, hy, hl, -⟩ := exists_lawfulFrom_transcriptFrom T u k []
  rw [transcript, hy, List.nil_append]
  exact hl

/-- On a non-repeating tree the actual transcript's edges are distinct, so the prefix law applies
to it directly. -/
theorem nodup_transcript (T : DecisionTree E) (hT : NonRepeating T) (u : E → Bool) (k : ℕ) :
    ((transcript T u k).map Prod.fst).Nodup :=
  lawful_nodup T hT _ (lawful_transcript T u k)

end Tree
end LRP

namespace LRP
namespace ClusterReplay
namespace HaltingDomain
namespace AdaptiveSequence

open LRP.Tree LRP.ClusterReplay.AdaptiveSequence

variable {E : Type*}

/-! ## Definedness of the adaptive answer

`seq T u k = none` is not a failure of the model: it is exactly the statement that the tree's step
at time `k` halted.  Below, "defined at `k`" is `∃ b, seq T u k = some b`. -/

/-- **Definedness dichotomy.**  The adaptive answer at `k` is absent exactly when the tree halts at
`k`.  No length or growth assumption enters. -/
theorem seq_eq_none_iff (T : DecisionTree E) (u : E → Bool) (k : ℕ) :
    seq T u k = none ↔ T.step (transcriptFrom T u [] k) = none := by
  refine ⟨fun h => ?_, seq_of_step_none T u⟩
  cases hs : T.step (transcriptFrom T u [] k) with
  | none => rfl
  | some e =>
    have hsome := seq_of_step_some T u hs
    rw [h] at hsome
    exact absurd hsome (by simp)

/-- The dual form: the answer at `k` is absent iff the run has halted at `k`. -/
theorem seq_ne_none_iff (T : DecisionTree E) (u : E → Bool) (k : ℕ) :
    seq T u k ≠ none ↔ T.step (transcriptFrom T u [] k) ≠ none :=
  ⟨fun h hh => h ((seq_eq_none_iff T u k).2 hh),
    fun h hh => h ((seq_eq_none_iff T u k).1 hh)⟩

/-- **The halting answer, in history form**: the answer at `k` is absent iff the configuration has
already recorded a lawful halting prefix `x` by time `k`.  This is the domain statement in the
vocabulary of the prefix law (`Lawful`), so a later law statement can be split on it without any
halting hypothesis. -/
theorem seq_eq_none_iff_exists_halt (T : DecisionTree E) (u : E → Bool) (k : ℕ) :
    seq T u k = none ↔ ∃ x : List (E × Bool),
      Lawful T x ∧ (∀ q ∈ x, u q.1 = q.2) ∧ T.step x = none ∧ x.length ≤ k := by
  constructor
  · intro h
    have hk : T.step (transcriptFrom T u [] k) = none := (seq_eq_none_iff T u k).1 h
    have hspec := (transcriptFrom_nil_eq_iff T u k (transcriptFrom T u [] k)).1 rfl
    refine ⟨transcriptFrom T u [] k, hspec.1, hspec.2.1, hk, ?_⟩
    simpa using transcriptFrom_length_le T u [] k
  · rintro ⟨x, hl, hb, hhalt, hlen⟩
    have hx : transcriptFrom T u [] x.length = x := by
      simpa using transcriptFrom_lawful T u x [] hl hb
    have hstep : T.step (transcriptFrom T u [] k) = none := by
      rw [transcriptFrom_halted T u [] (m := x.length) (by rw [hx]; exact hhalt) hlen, hx]
      exact hhalt
    exact (seq_eq_none_iff T u k).2 hstep

/-- **Padding past the end.**  If the recorded history `x` halts the tree, then at every later
index the answer agrees with the padded history `(x[i]?).map Prod.snd`, which is `none` there.
This is the stable-in-`k` clause that turns an identity at the transcript's own length into one at
an arbitrary time `k`: with the `< x.length` clause it says, for lawful `x` and `k ≥ x.length`,
that `seq T u i = (x[i]?).map Prod.snd` holds for all `i < k` exactly when the transcript at
time `k` is `x`. -/
theorem seq_eq_getElem?_map_of_halted (T : DecisionTree E) (u : E → Bool)
    {x : List (E × Bool)} (hx : transcriptFrom T u [] x.length = x) (hhalt : T.step x = none) :
    ∀ i, x.length ≤ i → seq T u i = (x[i]?).map Prod.snd := by
  intro i hi
  have htr : transcriptFrom T u [] i = x := by
    rw [transcriptFrom_halted T u [] (m := x.length) (by rw [hx]; exact hhalt) hi, hx]
  have hnone : seq T u i = none := by
    rw [seq_eq_none_iff, htr]
    exact hhalt
  rw [hnone, List.getElem?_eq_none hi]
  rfl

theorem exists_seq_iff (T : DecisionTree E) (u : E → Bool) (k : ℕ) :
    (∃ b, seq T u k = some b) ↔ T.step (transcriptFrom T u [] k) ≠ none := by
  rw [← seq_ne_none_iff, Option.ne_none_iff_exists']

/-- The answer at `k`, with the queried edge it belongs to: no other edge and no other bit can
produce it. -/
theorem seq_eq_some_iff (T : DecisionTree E) (u : E → Bool) (k : ℕ) (b : Bool) :
    seq T u k = some b ↔ ∃ e : E, T.step (transcriptFrom T u [] k) = some e ∧ u e = b := by
  constructor
  · intro h
    have hne : T.step (transcriptFrom T u [] k) ≠ none :=
      (seq_ne_none_iff T u k).1 (by rw [h]; simp)
    obtain ⟨e, he⟩ : ∃ e : E, T.step (transcriptFrom T u [] k) = some e := by
      cases hs : T.step (transcriptFrom T u [] k) with
      | none => exact absurd hs hne
      | some e => exact ⟨e, rfl⟩
    have hsome := seq_of_step_some T u he
    rw [h] at hsome
    exact ⟨e, he, (Option.some.inj hsome).symm⟩
  · rintro ⟨e, he, rfl⟩
    exact seq_of_step_some T u he

/-- **The domain is an initial segment**: once the run has halted at `k`, every later step is
absent. -/
theorem seq_none_mono (T : DecisionTree E) (u : E → Bool) {k k' : ℕ} (hk : k ≤ k')
    (h : seq T u k = none) : seq T u k' = none := by
  have hs : T.step (transcriptFrom T u [] k) = none := (seq_eq_none_iff T u k).1 h
  rw [seq_eq_none_iff, transcriptFrom_halted T u [] hs hk]
  exact hs

/-- The dual: before a defined answer every earlier step is defined as well. -/
theorem seq_some_mono (T : DecisionTree E) (u : E → Bool) {k k' : ℕ} (hk : k ≤ k') {b : Bool}
    (h : seq T u k' = some b) : ∃ b', seq T u k = some b' := by
  cases hk' : seq T u k with
  | none => rw [seq_none_mono T u hk hk'] at h; exact absurd h (by simp)
  | some b' => exact ⟨b', rfl⟩

/-- A defined answer at `k` forces the transcript to have grown to exactly `k` entries. -/
theorem length_eq_of_seq_some (T : DecisionTree E) (u : E → Bool) {k : ℕ} {b : Bool}
    (h : seq T u k = some b) : (transcriptFrom T u [] k).length = k := by
  have hnot : ∀ j < k, T.step (transcriptFrom T u [] j) ≠ none := by
    intro j hj hjs
    have hnone : seq T u j = none := (seq_eq_none_iff T u j).2 hjs
    rw [seq_none_mono T u (le_of_lt hj) hnone] at h
    exact absurd h (by simp)
  simpa using transcriptFrom_length_eq_of_not_halted T u [] (k := k) hnot

/-- **Locality of the adaptive answer.**  If two configurations agree on the edges the tree has
read by time `k + 1`, they give the same answer at `k`.  The answer — including the halting answer
`none` — is a function of finitely many bits. -/
theorem seq_eq_of_agree (T : DecisionTree E) (u u' : E → Bool) (k : ℕ)
    (h : ∀ q ∈ transcriptFrom T u [] (k + 1), u' q.1 = u q.1) :
    seq T u' k = seq T u k := by
  have hlen : transcriptFrom T u' [] (k + 1) = transcriptFrom T u [] (k + 1) :=
    transcriptFrom_eq_of_agree T u u' (k + 1) h
  simp only [seq, hlen]

/-- **A finite set of edges decides the answer at `k`**, so "the run has halted by `k`" is a
finite-cylinder event. -/
theorem exists_finset_decides_seq (T : DecisionTree E) (u : E → Bool) (k : ℕ) :
    ∃ D : Finset E, ∀ u' : E → Bool, (∀ e ∈ D, u' e = u e) → seq T u' k = seq T u k := by
  classical
  refine ⟨(transcriptFrom T u [] (k + 1)).toFinset.image Prod.fst, fun u' hu' => ?_⟩
  refine seq_eq_of_agree T u u' k fun q hq => ?_
  exact hu' q.1 (Finset.mem_image_of_mem Prod.fst (List.mem_toFinset.2 hq))

/-! ## The first halting step

`haltTime? T u` is the first `k` at which the tree halts, and is `none` on a non-halting run.  Every
statement below is a case split on this one value, so nothing assumes halting. -/

/-- The first step at which `T` halts on `u`, if there is one. -/
noncomputable def haltTime? (T : DecisionTree E) (u : E → Bool) : Option ℕ := by
  classical
  exact if h : ∃ k, T.step (transcriptFrom T u [] k) = none then some (Nat.find h) else none

/-- `haltTime? = some j` characterises `j` as the least halting step. -/
theorem haltTime?_eq_some_iff {T : DecisionTree E} {u : E → Bool} {j : ℕ} :
    haltTime? T u = some j ↔
      T.step (transcriptFrom T u [] j) = none ∧
        ∀ i < j, T.step (transcriptFrom T u [] i) ≠ none := by
  constructor
  · intro h
    unfold haltTime? at h
    split at h
    next hex =>
      have hj : Nat.find hex = j := by simpa using h
      subst hj
      exact ⟨Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
    next => exact absurd h (by simp)
  · rintro ⟨hspec, hmin⟩
    have hex : ∃ k, T.step (transcriptFrom T u [] k) = none := ⟨j, hspec⟩
    unfold haltTime?
    rw [dite_eq_left hex, Option.some.injEq]
    refine le_antisymm (Nat.find_min' hex hspec) (Nat.le_of_not_lt fun hj => ?_)
    exact hmin _ hj (Nat.find_spec hex)

/-- `haltTime? = none` is the non-halting run: no step ever halts. -/
theorem haltTime?_eq_none_iff (T : DecisionTree E) (u : E → Bool) :
    haltTime? T u = none ↔ ∀ k, T.step (transcriptFrom T u [] k) ≠ none := by
  constructor
  · intro h k hk
    have hex : ∃ k, T.step (transcriptFrom T u [] k) = none := ⟨k, hk⟩
    unfold haltTime? at h
    rw [dite_eq_left hex] at h
    exact absurd h (by simp)
  · intro h
    unfold haltTime?
    exact dite_eq_right (by rintro ⟨k, hk⟩; exact h k hk)

/-- **The halting branch of the domain, exactly**: the answer at `k` is absent iff the first
halting step exists and has been reached. -/
theorem seq_eq_none_iff_haltTime? {T : DecisionTree E} {u : E → Bool} {k : ℕ} :
    seq T u k = none ↔ ∃ j, haltTime? T u = some j ∧ j ≤ k := by
  constructor
  · intro h
    have hk : T.step (transcriptFrom T u [] k) = none := (seq_eq_none_iff T u k).1 h
    have hex : ∃ j, T.step (transcriptFrom T u [] j) = none := ⟨k, hk⟩
    refine ⟨Nat.find hex, ?_, Nat.find_min' hex hk⟩
    unfold haltTime?
    rw [dite_eq_left hex]
  · rintro ⟨j, hj, hjk⟩
    have hspec := (haltTime?_eq_some_iff.1 hj).1
    rw [seq_eq_none_iff, transcriptFrom_halted T u [] hspec hjk]
    exact hspec

/-- **The non-halting branch of the domain, exactly**: the answer at `k` is defined iff the run
never halts or has not yet halted. -/
theorem seq_exists_iff_haltTime? {T : DecisionTree E} {u : E → Bool} {k : ℕ} :
    (∃ b, seq T u k = some b) ↔
      haltTime? T u = none ∨ ∃ j, haltTime? T u = some j ∧ k < j := by
  constructor
  · rintro ⟨b, hb⟩
    rcases h : haltTime? T u with _ | j
    · exact Or.inl rfl
    · refine Or.inr ⟨j, rfl, ?_⟩
      by_contra hle
      have hnone : seq T u k = none :=
        (seq_eq_none_iff_haltTime? (T := T) (u := u) (k := k)).2
          ⟨j, h, Nat.le_of_not_lt hle⟩
      rw [hnone] at hb
      exact absurd hb (by simp)
  · rintro (h | ⟨j, hj, hkj⟩)
    · cases hs : seq T u k with
      | none =>
        obtain ⟨j, hj, -⟩ :=
          (seq_eq_none_iff_haltTime? (T := T) (u := u) (k := k)).1 hs
        rw [h] at hj
        exact absurd hj (by simp)
      | some b => exact ⟨b, rfl⟩
    · have hne : seq T u k ≠ none := by
        intro hc
        obtain ⟨j', hj', hj'k⟩ :=
          (seq_eq_none_iff_haltTime? (T := T) (u := u) (k := k)).1 hc
        rw [hj] at hj'
        have hEq : j = j' := by simpa using hj'
        omega
      exact Option.ne_none_iff_exists'.1 hne

/-- **The transcript's length is `min k j`**: it grows by one per step until the first halting step
`j`, and is frozen thereafter.  Both branches are a single formula, with no halting hypothesis. -/
theorem length_eq_of_haltTime? {T : DecisionTree E} {u : E → Bool} {j : ℕ}
    (h : haltTime? T u = some j) (k : ℕ) :
    (transcriptFrom T u [] k).length = min k j := by
  have hmin := (haltTime?_eq_some_iff.1 h).2
  rcases lt_or_ge k j with hkj | hjk
  · have hnot : ∀ i < k, T.step (transcriptFrom T u [] i) ≠ none :=
      fun i hi => hmin i (lt_trans hi hkj)
    rw [transcriptFrom_length_eq_of_not_halted T u [] hnot, Nat.min_eq_left (le_of_lt hkj)]
    simp
  · have hspec := (haltTime?_eq_some_iff.1 h).1
    have hstart : (transcriptFrom T u [] j).length = j := by
      simpa using transcriptFrom_length_eq_of_not_halted T u [] (k := j) hmin
    rw [transcriptFrom_halted T u [] hspec hjk, hstart, Nat.min_eq_right hjk]

end AdaptiveSequence
end HaltingDomain
end ClusterReplay
end LRP

namespace LRP
namespace ClusterReplay

open LRP.Tree

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Encodable E]

/-! ## The canonical cap-aware replay tree

`replayTree lft rgt n root` halts when the cap `n` is reached or the canonical rule has no candidate
left — that is precisely the exploration's `LRP.Reveal.Inf.Stalled`.  This turns the abstract
domain theory above into statements about the canonical percolation exploration. -/

/-- **The replay tree halts exactly where the exploration stalls.** -/
theorem replayTree_halt_iff_stalled (lft rgt : E → V) (n : ℕ) (root : V) (u : E → Bool)
    (k : ℕ) :
    (replayTree lft rgt n root).step
        (transcriptFrom (replayTree lft rgt n root) u [] k) = none ↔
      LRP.Reveal.Inf.Stalled lft rgt n u root k := by
  rw [← transcript_eq_transcriptFrom (replayTree lft rgt n root) u k, replayTree_step,
    historyState_transcript]
  simp only [LRP.Reveal.Inf.Stalled, LRP.Reveal.Inf.idisc, LRP.Reveal.Inf.iquer]
  by_cases h : n ≤ (LRP.Reveal.Inf.istate lft rgt n u root k).disc.card <;> simp [h]

/-- **The cap does not force halting.**  On the closed star with `2 ≤ n` the canonical replay tree
never halts: a fresh closed edge is queried at every step, so `haltTime?` is `none`. -/
theorem star_closed_haltTime?_eq_none (n : ℕ) (hn : 2 ≤ n) :
    HaltingDomain.AdaptiveSequence.haltTime?
      (replayTree LRP.Reveal.Inf.starLft LRP.Reveal.Inf.starRgt n 0)
      LRP.Reveal.Inf.starClosed = none := by
  rw [HaltingDomain.AdaptiveSequence.haltTime?_eq_none_iff]
  intro k
  rw [ne_eq, replayTree_halt_iff_stalled]
  exact LRP.Reveal.Inf.star_closed_not_stalled n hn k

/-- **Non-halting transcripts are preserved**: on the closed star the adaptive answer exists at
every step, so any statement about `seq` on the infinite transcript must be stated without a
halting hypothesis. -/
theorem star_closed_seq_exists (n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    ∃ b, AdaptiveSequence.seq
      (replayTree LRP.Reveal.Inf.starLft LRP.Reveal.Inf.starRgt n 0)
      LRP.Reveal.Inf.starClosed k = some b := by
  rw [HaltingDomain.AdaptiveSequence.exists_seq_iff]
  exact fun hh => LRP.Reveal.Inf.star_closed_not_stalled n hn k
    ((replayTree_halt_iff_stalled LRP.Reveal.Inf.starLft LRP.Reveal.Inf.starRgt n 0
      LRP.Reveal.Inf.starClosed k).1 hh)

/-- **Conversely, a finite candidate cover bounds the halting time**: if every candidate edge the
exploration can propose lies in a finite set `Γ`, then the replay tree halts at some step `j ≤ #Γ`.
The halting domain is a finiteness phenomenon of the incident edge set, not a consequence of the
cap. -/
theorem exists_haltTime?_le_of_cand_subset (lft rgt : E → V) (n : ℕ) (root : V) (u : E → Bool)
    {Γ : Finset E}
    (hΓ : ∀ (j : ℕ) (e : E),
      LRP.Reveal.Inf.IsCand lft rgt (LRP.Reveal.Inf.idisc lft rgt n u root j)
        (LRP.Reveal.Inf.iquer lft rgt n u root j) e → e ∈ Γ) :
    ∃ j, HaltingDomain.AdaptiveSequence.haltTime? (replayTree lft rgt n root) u = some j ∧
      j ≤ Γ.card := by
  obtain ⟨j, hj, hst⟩ :=
    LRP.Reveal.Inf.exists_stalled_of_cand_subset (lft := lft) (rgt := rgt) (n := n) (ω := u)
      (root := root) (Γ := Γ) hΓ
  have hstep : (replayTree lft rgt n root).step
      (transcriptFrom (replayTree lft rgt n root) u [] j) = none :=
    (replayTree_halt_iff_stalled lft rgt n root u j).2 hst
  have hex : ∃ k, (replayTree lft rgt n root).step
      (transcriptFrom (replayTree lft rgt n root) u [] k) = none := ⟨j, hstep⟩
  refine ⟨Nat.find hex, ?_, (Nat.find_min' hex hstep).trans hj⟩
  unfold HaltingDomain.AdaptiveSequence.haltTime?
  exact dite_eq_left hex

/-- **The other side of the domain, on the same model**: on the open star the canonical replay
tree *does* halt — it stalls at `n - 1` with `n` vertices discovered — so `haltTime?` is `some j`
with `j ≤ n - 1`.  Together with `star_closed_haltTime?_eq_none` the domain `{k | k < j}` is seen to
be genuinely finite on one formalised environment and all of `ℕ` on another, which is why no
statement may assume either. -/
theorem star_open_haltTime?_eq_some (n : ℕ) (hn : 1 ≤ n) :
    ∃ j, HaltingDomain.AdaptiveSequence.haltTime?
        (replayTree LRP.Reveal.Inf.starLft LRP.Reveal.Inf.starRgt n 0) LRP.Reveal.Inf.starOpen
        = some j ∧ j ≤ n - 1 := by
  have hstep : (replayTree LRP.Reveal.Inf.starLft LRP.Reveal.Inf.starRgt n 0).step
      (transcriptFrom (replayTree LRP.Reveal.Inf.starLft LRP.Reveal.Inf.starRgt n 0)
        LRP.Reveal.Inf.starOpen [] (n - 1)) = none :=
    (replayTree_halt_iff_stalled LRP.Reveal.Inf.starLft LRP.Reveal.Inf.starRgt n 0
      LRP.Reveal.Inf.starOpen (n - 1)).2 (LRP.Reveal.Inf.star_open_stalled n hn)
  have hex : ∃ k, (replayTree LRP.Reveal.Inf.starLft LRP.Reveal.Inf.starRgt n 0).step
      (transcriptFrom (replayTree LRP.Reveal.Inf.starLft LRP.Reveal.Inf.starRgt n 0)
        LRP.Reveal.Inf.starOpen [] k) = none := ⟨n - 1, hstep⟩
  refine ⟨Nat.find hex, ?_, Nat.find_min' hex hstep⟩
  unfold HaltingDomain.AdaptiveSequence.haltTime?
  exact dite_eq_left hex

end ClusterReplay
end LRP

/-! ### Axiom audit -/

namespace LRP

set_option linter.hashCommand false

#print axioms LRP.Tree.transcriptFrom_nil_eq_iff
#print axioms LRP.Tree.transcript_eq_transcriptFrom
#print axioms LRP.Tree.transcriptFrom_eq_iff_of_lt
#print axioms LRP.Tree.transcriptFrom_eq_of_agree
#print axioms LRP.Tree.exists_finset_decides_transcript
#print axioms LRP.Tree.lawful_transcript
#print axioms LRP.Tree.nodup_transcript
#print axioms LRP.ClusterReplay.HaltingDomain.AdaptiveSequence.seq_eq_none_iff
#print axioms LRP.ClusterReplay.HaltingDomain.AdaptiveSequence.seq_ne_none_iff
#print axioms LRP.ClusterReplay.HaltingDomain.AdaptiveSequence.exists_seq_iff
#print axioms LRP.ClusterReplay.HaltingDomain.AdaptiveSequence.seq_eq_none_iff_exists_halt
#print axioms LRP.ClusterReplay.HaltingDomain.AdaptiveSequence.seq_eq_getElem?_map_of_halted
#print axioms LRP.ClusterReplay.HaltingDomain.AdaptiveSequence.seq_eq_some_iff
#print axioms LRP.ClusterReplay.HaltingDomain.AdaptiveSequence.seq_none_mono
#print axioms LRP.ClusterReplay.HaltingDomain.AdaptiveSequence.seq_some_mono
#print axioms LRP.ClusterReplay.HaltingDomain.AdaptiveSequence.length_eq_of_seq_some
#print axioms LRP.ClusterReplay.HaltingDomain.AdaptiveSequence.seq_eq_of_agree
#print axioms LRP.ClusterReplay.HaltingDomain.AdaptiveSequence.exists_finset_decides_seq
#print axioms LRP.ClusterReplay.HaltingDomain.AdaptiveSequence.haltTime?_eq_some_iff
#print axioms LRP.ClusterReplay.HaltingDomain.AdaptiveSequence.haltTime?_eq_none_iff
#print axioms LRP.ClusterReplay.HaltingDomain.AdaptiveSequence.seq_eq_none_iff_haltTime?
#print axioms LRP.ClusterReplay.HaltingDomain.AdaptiveSequence.seq_exists_iff_haltTime?
#print axioms LRP.ClusterReplay.HaltingDomain.AdaptiveSequence.length_eq_of_haltTime?
#print axioms LRP.ClusterReplay.replayTree_halt_iff_stalled
#print axioms LRP.ClusterReplay.star_closed_haltTime?_eq_none
#print axioms LRP.ClusterReplay.star_closed_seq_exists
#print axioms LRP.ClusterReplay.exists_haltTime?_le_of_cand_subset
#print axioms LRP.ClusterReplay.star_open_haltTime?_eq_some

end LRP
