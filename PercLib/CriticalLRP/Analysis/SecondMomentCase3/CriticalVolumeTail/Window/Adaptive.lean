/-
Ultramath swarm `smx0r4i5b`, member `m2`, direction (B): canonical product-measure / adaptive
prefix law.

Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Integrated from the accepted Ultramath candidate `smx0r4i5b/m2`, based on production revision
`ff6f98be2d0a6737fe0fbde11c5969395c394044`; candidate proof bodies are preserved
unchanged after production-qualified imports.

Source: T. Hutchcroft, *On the derivation of mean-field percolation critical exponents from the
triangle condition* (arXiv:2106.06400), Section 3, Theorem 3.1 and its proof.  The paper's
decision tree is a function `T : {0,1}^E → E^*` whose `n`-th entry is either the halt symbol or an
edge chosen by a function `S_n` of the transcript so far; the revealment probability is
`Rev_β(T,e) = P_β{∃n : T_n = e}`.

Production already contains the finite-edge pieces (`CriticalVolumeTail.Entropy.HaltTranscript`,
`Window.CylinderLaw`, `Entropy.PerEdgeKL`).  What is missing — and what this file supplies — is the
part that does *not* reduce to a finite box: an actual adaptive decision tree on the countable
edge set `Sym2 V` of the canonical law `longRangeMeasure`, with no `Fintype` and no vertex window.
-/
module

public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Window.CylinderLaw
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Entropy.PerEdgeKL

/-!
# Adaptive decision-tree prefixes for the canonical long-range law

Source: T. Hutchcroft, arXiv:2106.06400, Section 3 (Theorem 3.1, displays (3.5)--(3.7)).
The canonical model's law is `longRangeMeasure J hJ β` on `Config V = Sym2 V → Prop`
(Hutchcroft, arXiv:2508.18807v1, §I.1.2), a product of independent one-edge Bernoullis over the
*infinite* edge set `Sym2 V`.

Contents:

* `LRP.Tree.DecisionTree` — the paper's decision tree as a next-edge rule
  `step : List (E × Bool) → Option E`, with `LRP.Tree.NonRepeating` the paper's clause that no edge
  is queried twice;
* `LRP.Tree.transcript` — the transcript after `k` queries, and `LRP.Tree.Lawful` — the lawful
  transcript prefixes;
* `LRP.Tree.transcript_eq_iff` — **the transcript prefix of length `x.length` is `x` exactly when
  `x` is lawful and the configuration agrees with `x` on the edges of `x`**;
* `LRP.Window.transcript_eq_cylSet` — that event is the cylinder over the edges the tree chose;
* `LRP.Window.edgeMeasure_transcript_of_lawful` — **the exact finite-time prefix law**: for a
  lawful prefix `x` with distinct edges the canonical product measure of that event is the product
  of the per-edge Bernoulli weights `propWeight` at the edges of `x`;
* `LRP.Window.longRangeMeasure_transcript_of_lawful` — the same identity in the model's own
  weights: the mass is `∏_{q ∈ x} bem J β q.1 q.2`, i.e. the finite-box `confWeight` restricted to
  the (arbitrary, possibly escaping) edge set queried by the tree;
* `LRP.Window.longRangeMeasure_transcript_snoc` — **the one-step conditional Bernoulli weight**:
  conditioned on a lawful prefix `x` whose next query is `e`, the next revealed bit costs exactly
  `bem J β e b`, so the open probability is `1 - e^{-β J e}` at intensity `β` — intensity is not
  reversed and no window is involved;
* `LRP.Window.tsum_edgeMeasure_transcript` — the transcript prefixes are a countable partition of
  the whole space, so their masses sum to `1` (not to `#E + 1`: there are no gratuitous atoms);
* `LRP.Window.bkl_bem_le` — the per-edge Bernoulli divergence bound with the source's
  `min{β₁,β₂}` constant, in the `β₁`-first orientation that display (3.5) produces.

Scope of the axiom usage: no `sorry`, no `admit`, no `native_decide`, no custom axioms; the audit
at the end of the file covers every key statement.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace LRP
namespace Tree

variable {E : Type*}

/-! ## Decision trees -/

/-- A **decision tree** on the edge set `E`: after observing the transcript `L` the tree either
halts (`none`) or names the next edge to reveal (`some e`).  This is the paper's
`T_n(ω) = S_n[(T_i, ω(T_i))_{i<n}]`. -/
structure DecisionTree (E : Type*) where
  /-- The next edge to query, as a function of the transcript so far. -/
  step : List (E × Bool) → Option E

/-- **No edge is queried twice.**  This is the paper's requirement on a decision tree, stated on
the transcripts reached by `T`. -/
def NonRepeating (T : DecisionTree E) : Prop :=
  ∀ (L : List (E × Bool)) (e : E), T.step L = some e → ∀ p ∈ L, p.1 ≠ e

/-- The transcript obtained by starting from the prefix `pre` and running `k` steps of `T` on the
Boolean configuration `u`.  A step that halts leaves the transcript unchanged. -/
def transcriptFrom (T : DecisionTree E) (u : E → Bool) (pre : List (E × Bool)) :
    ℕ → List (E × Bool)
  | 0 => pre
  | k + 1 =>
      match T.step (transcriptFrom T u pre k) with
      | some e => transcriptFrom T u pre k ++ [(e, u e)]
      | none => transcriptFrom T u pre k

/-- The transcript of the first `k` queries of `T` on `u`. -/
def transcript (T : DecisionTree E) (u : E → Bool) (k : ℕ) : List (E × Bool) :=
  transcriptFrom T u [] k

theorem transcriptFrom_zero (T : DecisionTree E) (u : E → Bool) (pre : List (E × Bool)) :
    transcriptFrom T u pre 0 = pre := rfl

theorem transcriptFrom_succ (T : DecisionTree E) (u : E → Bool) (pre : List (E × Bool))
    (k : ℕ) :
    transcriptFrom T u pre (k + 1) =
      (match T.step (transcriptFrom T u pre k) with
        | some e => transcriptFrom T u pre k ++ [(e, u e)]
        | none => transcriptFrom T u pre k) := rfl

/-- One step of `transcriptFrom`, in snoc form, when the tree queries `e`. -/
theorem transcriptFrom_succ_some (T : DecisionTree E) (u : E → Bool) (pre : List (E × Bool))
    (k : ℕ) (e : E) (h : T.step (transcriptFrom T u pre k) = some e) :
    transcriptFrom T u pre (k + 1) = transcriptFrom T u pre k ++ [(e, u e)] := by
  rw [transcriptFrom_succ]
  simp only [h]

/-- One step of `transcriptFrom` leaves the transcript unchanged when the tree halts. -/
theorem transcriptFrom_succ_none (T : DecisionTree E) (u : E → Bool) (pre : List (E × Bool))
    (k : ℕ) (h : T.step (transcriptFrom T u pre k) = none) :
    transcriptFrom T u pre (k + 1) = transcriptFrom T u pre k := by
  rw [transcriptFrom_succ]
  simp only [h]

theorem transcript_succ_some (T : DecisionTree E) (u : E → Bool) (k : ℕ) (e : E)
    (h : T.step (transcript T u k) = some e) :
    transcript T u (k + 1) = transcript T u k ++ [(e, u e)] :=
  transcriptFrom_succ_some T u [] k e h

theorem transcript_succ_none (T : DecisionTree E) (u : E → Bool) (k : ℕ)
    (h : T.step (transcript T u k) = none) : transcript T u (k + 1) = transcript T u k :=
  transcriptFrom_succ_none T u [] k h

/-! ## Lawful transcript prefixes -/

/-- `LawfulFrom T pre x` : starting from the transcript `pre`, the tree `T` reveals the edges of
the list `x` in order, without halting.  Freshness is not assumed here; it is added by
`LRP.Tree.NonRepeating`. -/
def LawfulFrom (T : DecisionTree E) : List (E × Bool) → List (E × Bool) → Prop
  | _, [] => True
  | pre, q :: rest => T.step pre = some q.1 ∧ LawfulFrom T (pre ++ [q]) rest

/-- A lawful transcript prefix of the tree started from the empty prefix. -/
def Lawful (T : DecisionTree E) (x : List (E × Bool)) : Prop := LawfulFrom T [] x

theorem lawfulFrom_nil (T : DecisionTree E) (pre : List (E × Bool)) :
    LawfulFrom T pre [] := trivial

theorem lawfulFrom_cons (T : DecisionTree E) (pre : List (E × Bool)) (q : E × Bool)
    (rest : List (E × Bool)) :
    LawfulFrom T pre (q :: rest) ↔
      (T.step pre = some q.1 ∧ LawfulFrom T (pre ++ [q]) rest) :=
  Iff.rfl

/-- Appending the last entry splits lawfulness into lawfulness of the initial segment and the
tree's choice of the last edge. -/
theorem lawfulFrom_append_one (T : DecisionTree E) (pre y : List (E × Bool)) (q : E × Bool) :
    LawfulFrom T pre (y ++ [q]) ↔ LawfulFrom T pre y ∧ T.step (pre ++ y) = some q.1 := by
  induction y generalizing pre with
  | nil => simp [lawfulFrom_cons, lawfulFrom_nil]
  | cons r rest ih =>
      change (T.step pre = some r.1 ∧ LawfulFrom T (pre ++ [r]) (rest ++ [q])) ↔
        ((T.step pre = some r.1 ∧ LawfulFrom T (pre ++ [r]) rest) ∧
          T.step (pre ++ (r :: rest)) = some q.1)
      rw [ih (pre ++ [r]), List.append_assoc, List.singleton_append]
      tauto

/-! ## The transcript runs along a lawful list -/

/-- Starting from `pre`, `k` steps of the tree move the transcript by exactly the accumulated
list. -/
theorem transcriptFrom_add (T : DecisionTree E) (u : E → Bool) (pre : List (E × Bool)) :
    ∀ (m k : ℕ), transcriptFrom T u pre (m + k) =
      transcriptFrom T u (transcriptFrom T u pre m) k := by
  intro m k
  induction k with
  | zero => rw [Nat.add_zero, transcriptFrom_zero]
  | succ k ih =>
      rw [Nat.add_succ, transcriptFrom_succ]
      conv_rhs => rw [transcriptFrom_succ]
      rw [ih]

/-- **A lawful prefix is the actual transcript.**  If `x` is lawful from `pre` and `u` agrees with
the bits of `x` on the edges of `x`, then running `x.length` steps from `pre` produces
`pre ++ x`. -/
theorem transcriptFrom_lawful (T : DecisionTree E) (u : E → Bool) (x : List (E × Bool))
    (pre : List (E × Bool)) (h : LawfulFrom T pre x) (hb : ∀ q ∈ x, u q.1 = q.2) :
    transcriptFrom T u pre x.length = pre ++ x := by
  induction x generalizing pre with
  | nil => rw [List.length_nil, transcriptFrom_zero, List.append_nil]
  | cons q rest ih =>
      have hstep : T.step pre = some q.1 := h.1
      have hrest : LawfulFrom T (pre ++ [q]) rest := h.2
      have hbq : u q.1 = q.2 := hb q (List.mem_cons_self)
      have hbrest : ∀ r ∈ rest, u r.1 = r.2 := fun r hr => hb r (List.mem_cons_of_mem q hr)
      have hone : transcriptFrom T u pre 1 = pre ++ [q] := by
        rw [show (1 : ℕ) = 0 + 1 from rfl,
          transcriptFrom_succ_some T u pre 0 q.1 hstep, transcriptFrom_zero]
        simp only [hbq, Prod.mk.eta]
      rw [List.length_cons, Nat.add_comm, transcriptFrom_add, hone,
        ih (pre ++ [q]) hrest hbrest, List.append_assoc, List.singleton_append]

/-- The transcript is always a lawful extension of the starting prefix, and its bits are read off
the configuration. -/
theorem exists_lawfulFrom_transcriptFrom (T : DecisionTree E) (u : E → Bool) :
    ∀ (k : ℕ) (pre : List (E × Bool)), ∃ y : List (E × Bool),
      transcriptFrom T u pre k = pre ++ y ∧ LawfulFrom T pre y ∧ ∀ q ∈ y, u q.1 = q.2 := by
  intro k
  induction k with
  | zero => intro pre; exact ⟨[], by rw [transcriptFrom_zero, List.append_nil], trivial, by simp⟩
  | succ k ih =>
      intro pre
      obtain ⟨y, hy, hl, hb⟩ := ih pre
      have hstep : T.step (pre ++ y) = T.step (transcriptFrom T u pre k) := by rw [hy]
      cases hs : T.step (transcriptFrom T u pre k) with
      | none =>
          refine ⟨y, ?_, hl, hb⟩
          rw [transcriptFrom_succ_none T u pre k hs, hy]
      | some e =>
          refine ⟨y ++ [(e, u e)], ?_, ?_, ?_⟩
          · rw [transcriptFrom_succ_some T u pre k e hs, hy, List.append_assoc]
          · rw [lawfulFrom_append_one]
            exact ⟨hl, by rw [hstep, hs]⟩
          · intro q hq
            rw [List.mem_append] at hq
            rcases hq with hq | hq
            · exact hb q hq
            · rw [List.mem_singleton] at hq
              subst hq
              rfl

/-- **The exact transcript-prefix event.**  For a list `x` of length `k`, the event that the first
`k` queries of `T` produce exactly `x` is the event that `x` is lawful and the configuration
agrees with the recorded bits on the edges of `x`. -/
theorem transcript_eq_iff (T : DecisionTree E) (u : E → Bool) (x : List (E × Bool)) :
    transcript T u x.length = x ↔ Lawful T x ∧ ∀ q ∈ x, u q.1 = q.2 := by
  constructor
  · intro h
    obtain ⟨y, hy, hl, hb⟩ := exists_lawfulFrom_transcriptFrom T u x.length []
    simp only [transcript] at h
    rw [h, List.nil_append] at hy
    subst hy
    exact ⟨hl, hb⟩
  · rintro ⟨hl, hb⟩
    have := transcriptFrom_lawful T u x [] hl hb
    rwa [List.nil_append] at this

/-! ## Distinctness of the queried edges -/

/-- Along a lawful prefix of a non-repeating tree the queried edges are pairwise distinct and
avoid the starting prefix. -/
theorem lawfulFrom_nodup (T : DecisionTree E) (hT : NonRepeating T) (pre x : List (E × Bool))
    (h : LawfulFrom T pre x) :
    (x.map Prod.fst).Nodup ∧ ∀ q ∈ x, q.1 ∉ pre.map Prod.fst := by
  induction x generalizing pre with
  | nil => exact ⟨List.nodup_nil, by simp⟩
  | cons q rest ih =>
      obtain ⟨hstep, hrest⟩ := h
      obtain ⟨ihn, ihp⟩ := ih (pre ++ [q]) hrest
      have hpre : q.1 ∉ pre.map Prod.fst := by
        intro hmem
        obtain ⟨p, hp, hpq⟩ := List.mem_map.1 hmem
        exact hT pre q.1 hstep p hp hpq
      have hmap : (pre ++ [q]).map Prod.fst = pre.map Prod.fst ++ [q.1] := by
        rw [List.map_append]
        rfl
      have hnotin : q.1 ∉ rest.map Prod.fst := by
        intro hmem
        obtain ⟨r, hr, hrq⟩ := List.mem_map.1 hmem
        have hrr := ihp r hr
        rw [hmap, List.mem_append, List.mem_singleton] at hrr
        exact hrr (Or.inr hrq)
      refine ⟨?_, ?_⟩
      · rw [List.map_cons]
        exact List.nodup_cons.2 ⟨hnotin, ihn⟩
      · intro r hr
        rw [List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact hpre
        · have hrr := ihp r hr
          rw [hmap, List.mem_append, List.mem_singleton] at hrr
          exact fun hmem => hrr (Or.inl hmem)

/-- The edges of a lawful prefix of a non-repeating tree are distinct. -/
theorem lawful_nodup (T : DecisionTree E) (hT : NonRepeating T) (x : List (E × Bool))
    (h : Lawful T x) : (x.map Prod.fst).Nodup :=
  (lawfulFrom_nodup T hT [] x h).1

/-- Appending one more entry keeps a mapped list duplicate-free when the new image is new. -/
theorem nodup_map_append_singleton {α β : Type*} {f : α → β} {x : List α} {a : α}
    (h : (x.map f).Nodup) (ha : f a ∉ x.map f) : ((x ++ [a]).map f).Nodup := by
  rw [List.map_append, List.map_singleton]
  induction x with
  | nil => simp
  | cons q rest ih =>
      rw [List.map_cons, List.nodup_cons] at h
      rw [List.map_cons, List.cons_append, List.nodup_cons]
      refine ⟨?_, ih h.2 fun hmem => ha (List.mem_cons_of_mem (f q) hmem)⟩
      intro hmem
      rw [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | hmem
      · exact h.1 hmem
      · have hmem' : f q ∈ List.map f (q :: rest) :=
          List.mem_map_of_mem (List.mem_cons_self : q ∈ q :: rest)
        exact ha (hmem ▸ hmem')

/-- A list whose edge projections are distinct is itself duplicate-free. -/
theorem nodup_of_nodup_map : ∀ (x : List (E × Bool)), (x.map Prod.fst).Nodup → x.Nodup
  | [], _ => List.nodup_nil
  | q :: rest, hnd => by
      rw [List.map_cons, List.nodup_cons] at hnd
      exact List.nodup_cons.2
        ⟨fun hmem => hnd.1 (List.mem_map_of_mem hmem), nodup_of_nodup_map rest hnd.2⟩

/-- Two entries of a list with distinct edge projections that share their edge coincide. -/
theorem eq_of_fst_eq_of_nodup : ∀ (x : List (E × Bool)), (x.map Prod.fst).Nodup →
    ∀ q ∈ x, ∀ q' ∈ x, q'.1 = q.1 → q' = q
  | [], _, q, hq, _, _, _ => absurd hq List.not_mem_nil
  | r :: rest, hnd, q, hq, q', hq', h => by
      rw [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨hrnot, hnd⟩ := hnd
      have hq1 : q = r ∨ q ∈ rest := List.mem_cons.1 hq
      have hq2 : q' = r ∨ q' ∈ rest := List.mem_cons.1 hq'
      rcases hq1 with hq1 | hq1
      · subst q
        rcases hq2 with hq2 | hq2
        · subst q'
          rfl
        · have hm : r.1 ∈ rest.map Prod.fst := by
            rw [← h]
            exact List.mem_map_of_mem hq2
          exact absurd hm hrnot
      · rcases hq2 with hq2 | hq2
        · subst q'
          have hm : r.1 ∈ rest.map Prod.fst := by
            rw [h]
            exact List.mem_map_of_mem hq1
          exact absurd hm hrnot
        · exact eq_of_fst_eq_of_nodup rest hnd q hq1 q' hq2 h

/-! ## Halting: length control and stabilisation -/

/-- The transcript grows by at most one edge per step. -/
theorem transcriptFrom_length_le (T : DecisionTree E) (u : E → Bool) (pre : List (E × Bool)) :
    ∀ k, (transcriptFrom T u pre k).length ≤ pre.length + k
  | 0 => by rw [transcriptFrom_zero]; simp
  | (k + 1) => by
      have ih := transcriptFrom_length_le T u pre k
      rcases hs : T.step (transcriptFrom T u pre k) with _ | e
      · rw [transcriptFrom_succ_none T u pre k hs]; omega
      · rw [transcriptFrom_succ_some T u pre k e hs, List.length_append, List.length_singleton]
        omega

/-- Once the tree has halted the transcript no longer changes. -/
theorem transcriptFrom_halted (T : DecisionTree E) (u : E → Bool) (pre : List (E × Bool))
    {m : ℕ} (hh : T.step (transcriptFrom T u pre m) = none) :
    ∀ {k : ℕ}, m ≤ k → transcriptFrom T u pre k = transcriptFrom T u pre m := by
  intro k hk
  induction k with
  | zero => rw [Nat.le_zero.1 hk]
  | succ k ih =>
      rcases Nat.lt_or_ge m (k + 1) with hlt | hge
      · have hmk : m ≤ k := Nat.lt_succ_iff.1 hlt
        rw [transcriptFrom_succ_none T u pre k (by rw [ih hmk]; exact hh), ih hmk]
      · rw [le_antisymm hk hge]

/-- If the tree has not halted before step `k`, the transcript has grown by exactly `k` edges. -/
theorem transcriptFrom_length_eq_of_not_halted (T : DecisionTree E) (u : E → Bool)
    (pre : List (E × Bool)) :
    ∀ {k : ℕ}, (∀ j < k, T.step (transcriptFrom T u pre j) ≠ none) →
      (transcriptFrom T u pre k).length = pre.length + k
  | 0, _ => by rw [transcriptFrom_zero]; simp
  | (k + 1), h => by
      have hk : ∀ j < k, T.step (transcriptFrom T u pre j) ≠ none :=
        fun j hj => h j (Nat.lt_succ_of_lt hj)
      have ih := transcriptFrom_length_eq_of_not_halted T u pre hk
      obtain ⟨e, he⟩ : ∃ e, T.step (transcriptFrom T u pre k) = some e := by
        rcases hs : T.step (transcriptFrom T u pre k) with _ | e
        · exact absurd hs (h k (Nat.lt_succ_self k))
        · exact ⟨e, rfl⟩
      rw [transcriptFrom_succ_some T u pre k e he, List.length_append, ih, Nat.add_assoc,
        List.length_singleton]

/-- Either the transcript has grown by `k` edges, or the tree has halted before step `k`. -/
theorem exists_halt_or_length (T : DecisionTree E) (u : E → Bool) (pre : List (E × Bool))
    (k : ℕ) :
    (transcriptFrom T u pre k).length = pre.length + k ∨
      ∃ j < k, T.step (transcriptFrom T u pre j) = none := by
  induction k with
  | zero => exact Or.inl (by rw [transcriptFrom_zero]; simp)
  | succ k ih =>
      rcases ih with ih | ih
      · rcases hs : T.step (transcriptFrom T u pre k) with _ | e
        · exact Or.inr ⟨k, Nat.lt_succ_self k, hs⟩
        · exact Or.inl
            (by rw [transcriptFrom_succ_some T u pre k e hs, List.length_append, ih,
              Nat.add_assoc, List.length_singleton])
      · obtain ⟨j, hj, hjs⟩ := ih
        exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hjs⟩

/-- **The transcript of length `x.length` is stable.**  A transcript that is shorter than `k` has
already halted at its own length. -/
theorem transcriptFrom_halted_at (T : DecisionTree E) (u : E → Bool) (pre x : List (E × Bool))
    {k : ℕ} (h : transcriptFrom T u pre k = pre ++ x) (hlt : x.length < k) :
    T.step (pre ++ x) = none ∧ transcriptFrom T u pre x.length = pre ++ x := by
  classical
  have hex : ∃ j < k, T.step (transcriptFrom T u pre j) = none := by
    rcases exists_halt_or_length T u pre k with hln | hh
    · rw [h, List.length_append] at hln
      omega
    · exact hh
  set j := Nat.find hex with hjdef
  have hjspec : j < k ∧ T.step (transcriptFrom T u pre j) = none := Nat.find_spec hex
  have hjmin : ∀ i < j, T.step (transcriptFrom T u pre i) ≠ none := by
    intro i hi hcon
    exact Nat.find_min hex hi ⟨by omega, hcon⟩
  have hlenj : (transcriptFrom T u pre j).length = pre.length + j :=
    transcriptFrom_length_eq_of_not_halted T u pre hjmin
  have hstab : transcriptFrom T u pre k = transcriptFrom T u pre j :=
    transcriptFrom_halted T u pre hjspec.2 (le_of_lt hjspec.1)
  have hxeq : pre ++ x = transcriptFrom T u pre j := by rw [← h, hstab]
  have hxj : x.length = j := by
    rw [← hxeq, List.length_append] at hlenj
    omega
  refine ⟨?_, ?_⟩
  · rw [hxeq]
    exact hjspec.2
  · rw [hxj, hxeq]

end Tree

namespace Window

open LRP.Tree

variable {V : Type*} [Countable V]

/-! ## Reading a configuration as a Boolean sequence -/

/-- The `Bool`-valued reading of a configuration: `true` when the edge is open. -/
noncomputable def bitOf (ω : PercLib.CriticalLRP.Config V) : Sym2 V → Bool := by
  classical
  exact fun e => decide (ω e)

omit [Countable V] in
theorem bitOf_true {ω : PercLib.CriticalLRP.Config V} {e : Sym2 V} :
    bitOf ω e = true ↔ ω e := by
  classical
  simp only [bitOf, decide_eq_true_eq]

omit [Countable V] in
theorem bitOf_eq_iff {ω : PercLib.CriticalLRP.Config V} {e : Sym2 V} {b : Bool} :
    bitOf ω e = b ↔ (ω e ↔ b = true) := by
  cases b with
  | false =>
      have hb : (bitOf ω e = false) ↔ ¬ (bitOf ω e = true) := by simp
      rw [hb, bitOf_true]
      simp
  | true => rw [bitOf_true]; simp

/-! ## The transcript event as a cylinder over the queried edges -/

/-- The edge set queried by a transcript prefix. -/
noncomputable def prefixEdges (x : List (Sym2 V × Bool)) : Finset (Sym2 V) := by
  classical
  exact x.toFinset.image Prod.fst

/-- The pattern recorded by a transcript prefix on its edge set. -/
def prefixPat (x : List (Sym2 V × Bool)) (e : Sym2 V) : Prop :=
  ∃ q ∈ x, q.1 = e ∧ q.2 = true

omit [Countable V] in
theorem prefixPat_iff {x : List (Sym2 V × Bool)} (hnd : (x.map Prod.fst).Nodup)
    {q : Sym2 V × Bool} (hq : q ∈ x) : prefixPat x q.1 ↔ q.2 = true := by
  constructor
  · rintro ⟨q', hq', hf, hb⟩
    rw [eq_of_fst_eq_of_nodup x hnd q hq q' hq' hf] at hb
    exact hb
  · intro hb; exact ⟨q, hq, rfl, hb⟩

omit [Countable V] in
theorem mem_prefixEdges {x : List (Sym2 V × Bool)} {q : Sym2 V × Bool} (hq : q ∈ x) :
    q.1 ∈ prefixEdges x := by
  classical
  rw [prefixEdges]
  exact Finset.mem_image.2 ⟨q, by simpa using hq, rfl⟩

omit [Countable V] in
/-- **The transcript event is a cylinder over the queried edges.**  No exterior coordinate is
constrained: the cylinder is over the arbitrary finite set `prefixEdges x` of edges the tree
itself chose, not over a vertex box. -/
theorem transcript_eq_cylSet (T : DecisionTree (Sym2 V)) (x : List (Sym2 V × Bool))
    (h : Lawful T x) (hnd : (x.map Prod.fst).Nodup) :
    {ω : PercLib.CriticalLRP.Config V | transcript T (bitOf ω) x.length = x} =
      cylSet (prefixEdges x) (prefixPat x) := by
  classical
  ext ω
  rw [Set.mem_ofPred_eq, transcript_eq_iff, cylSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨-, hbits⟩ e he
    rw [prefixEdges] at he
    obtain ⟨q, hq, hqe⟩ := Finset.mem_image.1 he
    have hqx : q ∈ x := by simpa using hq
    rw [← hqe, prefixPat_iff hnd hqx]
    exact propext ((bitOf_eq_iff (ω := ω) (e := q.1) (b := q.2)).1 (hbits q hqx))
  · intro hcyl
    refine ⟨h, fun q hq => ?_⟩
    rw [bitOf_eq_iff, hcyl q.1 (mem_prefixEdges hq)]
    exact prefixPat_iff hnd hq

/-! ## The exact finite-time prefix law -/

/-- **The mass of a transcript prefix is the product of its one-edge weights.**  This is the exact
finite-time prefix law of the adaptive tree on the canonical product measure, for an arbitrary
(possibly escaping) set of queried edges. -/
theorem edgeMeasure_transcript_of_lawful (π : Sym2 V → unitInterval)
    {T : DecisionTree (Sym2 V)} {x : List (Sym2 V × Bool)} (h : Lawful T x)
    (hnd : (x.map Prod.fst).Nodup) :
    PercLib.CriticalLRP.edgeMeasure π
        {ω : PercLib.CriticalLRP.Config V | transcript T (bitOf ω) x.length = x} =
      (x.map fun q => propWeight (π q.1) (q.2 = true)).prod := by
  classical
  have hxnodup : x.Nodup := nodup_of_nodup_map x hnd
  have hinj : Set.InjOn Prod.fst (↑x.toFinset : Set (Sym2 V × Bool)) := by
    intro a ha b hb hab
    exact eq_of_fst_eq_of_nodup x hnd b (by simpa using hb) a (by simpa using ha) hab
  rw [transcript_eq_cylSet T x h hnd, edgeMeasure_cylinder_prop,
    show prefixEdges x = x.toFinset.image Prod.fst from rfl]
  rw [Finset.prod_image (f := fun e => propWeight (π e) (prefixPat x e)) hinj]
  rw [Finset.prod_congr rfl (fun q hq => by
    rw [prefixPat_iff hnd (by simpa using hq)])]
  rw [← List.prod_toFinset (fun q => propWeight (π q.1) (q.2 = true)) hxnodup]

omit [Countable V] in
/-- The transcript is never longer than `k`, so a longer `x` has empty prefix event. -/
theorem edgeMeasure_transcript_of_too_long (π : Sym2 V → unitInterval) (T : DecisionTree (Sym2 V))
    {x : List (Sym2 V × Bool)} {k : ℕ} (hlt : k < x.length) :
    PercLib.CriticalLRP.edgeMeasure π
        {ω : PercLib.CriticalLRP.Config V | transcript T (bitOf ω) k = x} = 0 := by
  classical
  have hempty :
      {ω : PercLib.CriticalLRP.Config V | transcript T (bitOf ω) k = x} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    simp only [transcript] at h
    have := transcriptFrom_length_le T (bitOf ω) [] k
    rw [h, List.length_nil] at this
    omega
  rw [hempty, measure_empty]


/-! ## Measurability of the transcript prefixes -/

omit [Countable V] in
/-- A cylinder over a finite edge set is measurable. -/
theorem measurableSet_cylSet (s : Finset (Sym2 V)) (σ : Sym2 V → Prop) :
    MeasurableSet (cylSet s σ) := by
  rw [cylSet_eq_pi]
  exact MeasurableSet.pi s.countable_toSet (fun e _ => measurableSet_singleton (σ e))

omit [Countable V] in
/-- One bit of the reading is measurable. -/
theorem measurableSet_bitOf (q : Sym2 V × Bool) :
    MeasurableSet {ω : PercLib.CriticalLRP.Config V | bitOf ω q.1 = q.2} := by
  cases hq : q.2 with
  | false =>
      rw [show {ω : PercLib.CriticalLRP.Config V | bitOf ω q.1 = false}
          = {ω : PercLib.CriticalLRP.Config V | ¬ ω q.1} from by
        ext ω
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, bitOf_eq_iff]
        simp]
      exact (measurableSet_mem q.1).compl
  | true =>
      rw [show {ω : PercLib.CriticalLRP.Config V | bitOf ω q.1 = true}
          = {ω : PercLib.CriticalLRP.Config V | ω q.1} from by
        ext ω
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, bitOf_eq_iff]
        simp]
      exact measurableSet_mem q.1

omit [Countable V] in
/-- A finite conjunction of bit conditions is measurable. -/
theorem measurableSet_bits : ∀ (x : List (Sym2 V × Bool)),
    MeasurableSet {ω : PercLib.CriticalLRP.Config V | ∀ q ∈ x, bitOf ω q.1 = q.2}
  | [] => by
      rw [show {ω : PercLib.CriticalLRP.Config V | ∀ q ∈ ([] : List (Sym2 V × Bool)),
            bitOf ω q.1 = q.2} = univ from by
        ext ω; simp]
      exact MeasurableSet.univ
  | q :: rest => by
      rw [show {ω : PercLib.CriticalLRP.Config V | ∀ r ∈ q :: rest, bitOf ω r.1 = r.2}
          = {ω : PercLib.CriticalLRP.Config V | bitOf ω q.1 = q.2} ∩
            {ω : PercLib.CriticalLRP.Config V | ∀ r ∈ rest, bitOf ω r.1 = r.2} from by
        ext ω; simp only [Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp,
          Set.mem_inter_iff]]
      exact MeasurableSet.inter (measurableSet_bitOf q) (measurableSet_bits rest)

omit [Countable V] in
/-- The prefix event at its own length is measurable. -/
theorem measurableSet_transcript_exact (T : DecisionTree (Sym2 V))
    (x : List (Sym2 V × Bool)) :
    MeasurableSet {ω : PercLib.CriticalLRP.Config V | transcript T (bitOf ω) x.length = x} := by
  classical
  by_cases h : Lawful T x
  · rw [show {ω : PercLib.CriticalLRP.Config V | transcript T (bitOf ω) x.length = x}
        = {ω : PercLib.CriticalLRP.Config V | ∀ q ∈ x, bitOf ω q.1 = q.2} from by
      ext ω
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, transcript_eq_iff]
      simp [h]]
    exact measurableSet_bits x
  · rw [show {ω : PercLib.CriticalLRP.Config V | transcript T (bitOf ω) x.length = x} = ∅ from by
      ext ω
      rw [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, transcript_eq_iff]
      simp [h]]
    exact MeasurableSet.empty

omit [Countable V] in
/-- **The prefix event at time `k` is measurable**, for every `k` and every `x`. -/
theorem measurableSet_transcript (T : DecisionTree (Sym2 V)) (k : ℕ)
    (x : List (Sym2 V × Bool)) :
    MeasurableSet {ω : PercLib.CriticalLRP.Config V | transcript T (bitOf ω) k = x} := by
  classical
  rcases lt_trichotomy x.length k with hlt | heq | hgt
  · rw [show {ω : PercLib.CriticalLRP.Config V | transcript T (bitOf ω) k = x}
        = {ω : PercLib.CriticalLRP.Config V | transcript T (bitOf ω) x.length = x} ∩
          {ω : PercLib.CriticalLRP.Config V | T.step x = none} from by
      ext ω
      rw [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
      constructor
      · intro h
        simp only [transcript] at h
        have hh := transcriptFrom_halted_at T (bitOf ω) [] x (by rw [h, List.nil_append]) hlt
        rw [List.nil_append] at hh
        exact ⟨by simpa only [transcript] using hh.2, hh.1⟩
      · rintro ⟨h1, h2⟩
        simp only [transcript] at h1 ⊢
        rw [transcriptFrom_halted T (bitOf ω) [] (by rw [h1]; exact h2) (le_of_lt hlt)]
        exact h1]
    refine MeasurableSet.inter (measurableSet_transcript_exact T x) ?_
    by_cases h : T.step x = none
    · rw [show {ω : PercLib.CriticalLRP.Config V | T.step x = none} = univ from by
        ext ω; simp [h]]
      exact MeasurableSet.univ
    · rw [show {ω : PercLib.CriticalLRP.Config V | T.step x = none} = ∅ from by
        ext ω; simp [h]]
      exact MeasurableSet.empty
  · rw [← heq]
    exact measurableSet_transcript_exact T x
  · rw [show {ω : PercLib.CriticalLRP.Config V | transcript T (bitOf ω) k = x} = ∅ from by
      ext ω
      rw [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      simp only [transcript] at h
      have hle := transcriptFrom_length_le T (bitOf ω) [] k
      rw [h, List.length_nil] at hle
      omega]
    exact MeasurableSet.empty

/-! ## The prefix masses sum to one -/

/-- **The transcript prefixes form a countable partition of the configuration space.**  Hence their
`edgeMeasure`-masses sum to `1`: the adaptive prefix law is a genuine probability law on
`List (Sym2 V × Bool)`, not a family of `#E + 1` overlapping atoms. -/
theorem tsum_edgeMeasure_transcript (π : Sym2 V → unitInterval) (T : DecisionTree (Sym2 V))
    (k : ℕ) :
    (∑' x : List (Sym2 V × Bool),
        PercLib.CriticalLRP.edgeMeasure π
          {ω : PercLib.CriticalLRP.Config V | transcript T (bitOf ω) k = x}) = 1 := by
  classical
  have hd : Pairwise fun x y : List (Sym2 V × Bool) =>
      Disjoint {ω : PercLib.CriticalLRP.Config V | transcript T (bitOf ω) k = x}
        {ω : PercLib.CriticalLRP.Config V | transcript T (bitOf ω) k = y} := by
    intro x y hxy
    refine disjoint_left.2 fun ω hx hy => ?_
    rw [Set.mem_ofPred_eq] at hx hy
    exact hxy (hx.symm.trans hy)
  have hunion : (⋃ x : List (Sym2 V × Bool),
      {ω : PercLib.CriticalLRP.Config V | transcript T (bitOf ω) k = x}) = univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨transcript T (bitOf ω) k, rfl⟩
  calc (∑' x : List (Sym2 V × Bool),
        PercLib.CriticalLRP.edgeMeasure π
          {ω : PercLib.CriticalLRP.Config V | transcript T (bitOf ω) k = x})
      = PercLib.CriticalLRP.edgeMeasure π
          (⋃ x : List (Sym2 V × Bool),
            {ω : PercLib.CriticalLRP.Config V | transcript T (bitOf ω) k = x}) :=
        (measure_iUnion hd (fun x => measurableSet_transcript T k x)).symm
    _ = PercLib.CriticalLRP.edgeMeasure π univ := by rw [hunion]
    _ = 1 := measure_univ

/-! ## The canonical law's one-step conditional weight -/

/-- Products of mapped lists agree when the maps agree pointwise. -/
theorem list_prod_map_congr {α M : Type*} [Monoid M] {f g : α → M} :
    ∀ (x : List α), (∀ q, f q = g q) → (x.map f).prod = (x.map g).prod
  | [], _ => rfl
  | q :: rest, h => by simp only [List.map_cons, List.prod_cons, h q, list_prod_map_congr rest h]

/-- **The exact prefix mass under the canonical law, in the model's own weights.**  The mass is the
product of the one-edge `bem` weights over the edges the tree queried — i.e. the finite-box
`confWeight` of the transcript, at the tree's own (arbitrary, possibly escaping) edge set. -/
theorem longRangeMeasure_transcript_of_lawful (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (β : ℝ≥0) {T : DecisionTree (Sym2 V)} {x : List (Sym2 V × Bool)} (h : Lawful T x)
    (hnd : (x.map Prod.fst).Nodup) :
    PercLib.CriticalLRP.longRangeMeasure J hJ β
        {ω : PercLib.CriticalLRP.Config V | transcript T (bitOf ω) x.length = x} =
      (x.map fun q => ENNReal.ofReal (LRP.bem J (β : ℝ) q.1 q.2)).prod := by
  rw [show PercLib.CriticalLRP.longRangeMeasure J hJ β
      = PercLib.CriticalLRP.edgeMeasure (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β) from rfl,
    edgeMeasure_transcript_of_lawful (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β) h hnd]
  refine list_prod_map_congr x (fun q => ?_)
  exact propWeight_bernoulliEdgeProb J hJ β id q.1 q.2

/-- **The one-step conditional Bernoulli weight.**  If `x` is a lawful prefix whose next query is
the edge `e`, then appending the revealed bit `b` multiplies the prefix mass by exactly
`bem J β e b`.  In particular the conditional open probability of the next queried edge is
`1 - e^{-β J e}` at intensity `β`: the intensity is not reversed and no vertex window occurs. -/
theorem longRangeMeasure_transcript_snoc (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0)
    {T : DecisionTree (Sym2 V)} {x : List (Sym2 V × Bool)} (hx : Lawful T x)
    (hnd : (x.map Prod.fst).Nodup) {e : Sym2 V} (he : T.step x = some e) (b : Bool)
    (hepos : e ∉ x.map Prod.fst) :
    PercLib.CriticalLRP.longRangeMeasure J hJ β
        {ω : PercLib.CriticalLRP.Config V | transcript T (bitOf ω) (x ++ [(e, b)]).length
          = x ++ [(e, b)]} =
      PercLib.CriticalLRP.longRangeMeasure J hJ β
          {ω : PercLib.CriticalLRP.Config V | transcript T (bitOf ω) x.length = x}
        * ENNReal.ofReal (LRP.bem J (β : ℝ) e b) := by
  classical
  have hlaw : LawfulFrom T [] (x ++ [(e, b)]) :=
    (lawfulFrom_append_one T [] x (e, b)).2 ⟨hx, he⟩
  have hnd' : ((x ++ [(e, b)]).map Prod.fst).Nodup :=
    nodup_map_append_singleton hnd hepos
  rw [longRangeMeasure_transcript_of_lawful J hJ β hlaw hnd',
    longRangeMeasure_transcript_of_lawful J hJ β hx hnd, List.map_append, List.prod_append]
  simp

/-! ## The per-edge Bernoulli divergence at the source's constant -/

omit [Countable V] in
/-- **Lemma 3.3 of [2106.06400] in the orientation produced by (3.5).**  The one-step conditional
divergence contributed by the edge `e` when the prefix is revealed at `β₁` and the event measured at
`β₂` is at most `(β₂-β₁)² J e/(2β₁)` — the source's `min{β₁,β₂} = β₁` constant, with `β₁` the
revealment intensity and no reversal. -/
theorem bkl_openProb_le_min {J : Sym2 V → ℝ} {β₁ β₂ : ℝ} {e : Sym2 V} (hJe : 0 < J e)
    (hβ1 : 0 < β₁) (hβ12 : β₁ ≤ β₂) :
    LRP.bkl (LRP.openProb J β₁ e) (LRP.openProb J β₂ e) ≤ (β₂ - β₁) ^ 2 * J e / (2 * β₁) := by
  have hβ2 : 0 < β₂ := lt_of_lt_of_le hβ1 hβ12
  have h := LRP.bkl_one_sub_exp_le (a := β₁ * J e) (b := β₂ * J e)
    (mul_pos hβ1 hJe) (mul_pos hβ2 hJe)
  have hmin : min (β₁ * J e) (β₂ * J e) = β₁ * J e :=
    min_eq_left (by nlinarith)
  rw [hmin] at h
  have hval : (β₂ * J e - β₁ * J e) ^ 2 / (2 * (β₁ * J e))
      = (β₂ - β₁) ^ 2 * J e / (2 * β₁) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  simp only [LRP.openProb]
  rw [hval] at h
  exact h

/-! ## Revealment sets -/

/-- The set of configurations on which the edge `e` has been queried by time `k`: this is the
source's event inside the revealment probability `Rev_β(T,e)`. -/
def RevSet (T : DecisionTree (Sym2 V)) (k : ℕ) (e : Sym2 V) :
    Set (PercLib.CriticalLRP.Config V) :=
  {ω | e ∈ (transcript T (bitOf ω) k).map Prod.fst}

omit [Countable V] in
/-- The queried edges only grow with the number of steps. -/
theorem mem_transcript_mono (T : DecisionTree (Sym2 V)) (u : Sym2 V → Bool) {k : ℕ} :
    ∀ {k' : ℕ}, k ≤ k' → ∀ e : Sym2 V,
      e ∈ (transcript T u k).map Prod.fst → e ∈ (transcript T u k').map Prod.fst := by
  intro k' hk
  induction k' with
  | zero => rw [Nat.le_zero.1 hk]; exact fun e he => he
  | succ k'' ih =>
      intro e he
      rcases Nat.lt_or_ge k (k'' + 1) with hlt | hge
      · have hk'' : k ≤ k'' := Nat.lt_succ_iff.1 hlt
        have h1 := ih hk'' e he
        rcases hs : T.step (transcript T u k'') with _ | q
        · rw [transcript_succ_none T u k'' hs]; exact h1
        · rw [transcript_succ_some T u k'' q hs, List.map_append, List.mem_append]
          exact Or.inl h1
      · rw [le_antisymm hk hge] at he
        exact he

omit [Countable V] in
/-- **Revealment is monotone in the number of steps.** -/
theorem revSet_mono (T : DecisionTree (Sym2 V)) {k k' : ℕ} (h : k ≤ k') (e : Sym2 V) :
    RevSet T k e ⊆ RevSet T k' e :=
  fun _ hω => mem_transcript_mono T (bitOf _) h e hω

/-- **Revealment events are measurable**, so `Rev_β(T,e)` is defined. -/
theorem measurableSet_revSet (T : DecisionTree (Sym2 V)) (k : ℕ) (e : Sym2 V) :
    MeasurableSet (RevSet T k e) := by
  classical
  have hset : RevSet T k e = ⋃ x : List (Sym2 V × Bool),
      ⋃ (_ : e ∈ x.map Prod.fst),
        {ω : PercLib.CriticalLRP.Config V | transcript T (bitOf ω) k = x} := by
    ext ω
    simp only [RevSet, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨transcript T (bitOf ω) k, h, rfl⟩
    · rintro ⟨x, hxmem, hx⟩
      rw [← hx] at hxmem
      exact hxmem
  rw [hset]
  refine MeasurableSet.iUnion fun x => ?_
  exact MeasurableSet.iUnion fun _ => measurableSet_transcript T k x

/-- **The revealment-weighted per-edge contribution, in integrated form.**  Summing the per-edge
weights `J e` against the revealment probabilities is Tonelli: it is the integral of the total
weight of the edge set the tree has queried by time `k`.  This is the step from
`∑_e J_e · Rev(e)` to the expected budget in the source's (3.6)/(3.7); no interchange of a limit is
involved beyond `lintegral_tsum`, and the edge type is the whole infinite `Sym2 V`. -/
theorem tsum_revSet_eq_lintegral (π : Sym2 V → unitInterval) (T : DecisionTree (Sym2 V))
    (k : ℕ) (J : Sym2 V → ℝ) :
    (∑' e : Sym2 V, ENNReal.ofReal (J e) *
        PercLib.CriticalLRP.edgeMeasure π (RevSet T k e))
      = ∫⁻ ω, ∑' e : Sym2 V,
          ENNReal.ofReal (J e) * (RevSet T k e).indicator (fun _ => (1 : ℝ≥0∞)) ω
          ∂(PercLib.CriticalLRP.edgeMeasure π) := by
  have h := lintegral_tsum (μ := PercLib.CriticalLRP.edgeMeasure π)
    (f := fun e (ω : PercLib.CriticalLRP.Config V) =>
      ENNReal.ofReal (J e) * (RevSet T k e).indicator (fun _ => (1 : ℝ≥0∞)) ω)
    (fun e => (Measurable.mul measurable_const
      (Measurable.indicator measurable_const (measurableSet_revSet T k e))).aemeasurable)
  rw [h]
  exact tsum_congr fun e => by
    have hc : ∫⁻ ω, ENNReal.ofReal (J e) *
          (RevSet T k e).indicator (fun _ => (1 : ℝ≥0∞)) ω
          ∂(PercLib.CriticalLRP.edgeMeasure π)
        = ENNReal.ofReal (J e) * PercLib.CriticalLRP.edgeMeasure π (RevSet T k e) := by
      rw [lintegral_const_mul'' (ENNReal.ofReal (J e)) (Measurable.aemeasurable
        (Measurable.indicator measurable_const (measurableSet_revSet T k e)))]
      congr 1
      exact lintegral_indicator_one (measurableSet_revSet T k e)
    exact hc.symm


/-! ## A genuinely adaptive tree on the infinite edge set `Sym2 ℕ`

The tree below is a decision tree on the *infinite* edge set `Sym2 ℕ` (the complete graph on `ℕ`,
with no vertex window and no finite edge type).  Its `n`-th query is the edge indexed by
`(n, b)`, where `b` is the bit revealed at the previous step: the edge really depends on earlier
answers, and no two steps use the same index, so the transcript's edges are distinct.
-/

namespace Adaptive

open LRP.Window

/-- An injection of `ℕ × Bool` into the edges at the vertex `0`: `(n, true) ↦ {0, 2n+1}` and
`(n, false) ↦ {0, 2n+2}`. -/
noncomputable def natEdge (a : ℕ × Bool) : Sym2 ℕ :=
  Sym2.mk 0 (2 * a.1 + if a.2 then 1 else 2)

theorem natEdge_injective : Function.Injective natEdge := by
  rintro ⟨n, b⟩ ⟨n', b'⟩ h
  have hx : 2 * n + (if b then 1 else 2) = 2 * n' + (if b' then 1 else 2) := by
    have h0 := (Sym2.congr_right (a := 0)).1 h
    simpa only [natEdge] using h0
  have hb : b = b' := by
    rcases b with _ | _ <;> rcases b' with _ | _ <;>
      simp only [Bool.false_eq_true, ite_true, ite_false] at hx ⊢ <;> omega
  have hn : n = n' := by
    rcases b with _ | _ <;> rcases b' with _ | _ <;>
      simp only [Bool.false_eq_true, ite_true, ite_false] at hx <;> omega
  calc (n, b) = (n, b') := by rw [hb]
    _ = (n', b') := by rw [hn]

/-- The bit revealed by the previous query: the second component of the last entry of `L`
(`true` for the empty transcript). -/
noncomputable def lastBit (L : List (Sym2 ℕ × Bool)) : Bool :=
  match L.reverse with
  | [] => true
  | q :: _ => q.2

/-- **The adaptive next-edge rule.**  At the `n`-th step the tree queries the edge indexed by
`(n, b)`, where `b` is the bit revealed at the previous step, so the query depends on an already
observed value of the configuration and the indices `n` are all distinct. -/
noncomputable def adaptStep (L : List (Sym2 ℕ × Bool)) : Option (Sym2 ℕ) :=
  some (natEdge (L.length, lastBit L))

/-- The adaptive decision tree on `Sym2 ℕ`. -/
noncomputable def adaptTree : DecisionTree (Sym2 ℕ) := ⟨adaptStep⟩

theorem adapt_step_eq (L : List (Sym2 ℕ × Bool)) :
    adaptTree.step L = some (natEdge (L.length, lastBit L)) := rfl

theorem lastBit_singleton_true (e : Sym2 ℕ) : lastBit [(e, true)] = true := rfl

theorem lastBit_singleton_false (e : Sym2 ℕ) : lastBit [(e, false)] = false := rfl

theorem adapt_transcript_length (u : Sym2 ℕ → Bool) :
    ∀ k, (transcript adaptTree u k).length = k
  | 0 => rfl
  | (k + 1) => by
      rw [transcript_succ_some adaptTree u k _
        (adapt_step_eq (transcript adaptTree u k)), List.length_append,
        adapt_transcript_length u k]
      simp

/-- **The adaptive transcript is non-repeating, has length `k` after `k` steps, and every edge it
queries is an `natEdge` with index below `k`.** -/
theorem adapt_spec (u : Sym2 ℕ → Bool) :
    ∀ k, (transcript adaptTree u k).length = k ∧
      ((transcript adaptTree u k).map Prod.fst).Nodup ∧
      (∀ p ∈ transcript adaptTree u k, ∃ j b, j < k ∧ p.1 = natEdge (j, b)) := by
  intro k
  induction k with
  | zero => exact ⟨rfl, List.nodup_nil,
      by intro p hp; simp [transcript, transcriptFrom_zero] at hp⟩
  | succ k ih =>
      obtain ⟨hlen, ihnd, ihedges⟩ := ih
      have hsucc : transcript adaptTree u (k + 1) =
          transcript adaptTree u k ++
            [(natEdge (k, lastBit (transcript adaptTree u k)),
              u (natEdge (k, lastBit (transcript adaptTree u k))))] := by
        rw [transcript_succ_some adaptTree u k _ (adapt_step_eq (transcript adaptTree u k)),
          hlen]
      have hepos : natEdge (k, lastBit (transcript adaptTree u k)) ∉
          (transcript adaptTree u k).map Prod.fst := by
        intro hmem
        obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hmem
        obtain ⟨j, b, hjk, hpj⟩ := ihedges p hp
        have hjk' : k = j := (Prod.mk.inj (natEdge_injective (hpe.symm.trans hpj))).1
        omega
      refine ⟨?_, ?_, ?_⟩
      · rw [hsucc, List.length_append, hlen]
        simp
      · rw [hsucc]
        exact nodup_map_append_singleton (f := Prod.fst)
          (a := (natEdge (k, lastBit (transcript adaptTree u k)),
            u (natEdge (k, lastBit (transcript adaptTree u k))))) ihnd hepos
      · intro p hp
        rw [hsucc, List.mem_append] at hp
        rcases hp with hp | hp
        · obtain ⟨j, b, hjk, hpj⟩ := ihedges p hp
          exact ⟨j, b, Nat.lt_succ_of_lt hjk, hpj⟩
        · rw [List.mem_singleton] at hp
          exact ⟨k, lastBit (transcript adaptTree u k), Nat.lt_succ_self k, by rw [hp]⟩

/-- The transcript's edges are distinct, in the form consumed by the prefix-law theorems. -/
theorem adapt_transcript_nodup (u : Sym2 ℕ → Bool) (k : ℕ) :
    ((transcript adaptTree u k).map Prod.fst).Nodup :=
  (adapt_spec u k).2.1

/-- **Genuine adaptivity.**  Two transcripts with the same length but different last revealed bit
lead to different next queries: the tree's next edge is a function of the configuration that is not
a function of the number of steps. -/
theorem adapt_is_adaptive :
    adaptTree.step [(natEdge (0, true), true)] ≠
      adaptTree.step [(natEdge (0, true), false)] := by
  have h1 : adaptTree.step [(natEdge (0, true), true)] = some (natEdge (1, true)) := rfl
  have h2 : adaptTree.step [(natEdge (0, true), false)] = some (natEdge (1, false)) := rfl
  rw [h1, h2]
  intro h
  exact absurd (Prod.mk.inj (natEdge_injective (Option.some.inj h))).2 (by simp)

/-- The computed first prefix mass of the adaptive tree under the canonical product law: it is the
one-edge Bernoulli weight at the tree's first edge, not a number depending on a vertex box. -/
theorem adapt_mass_one (π : Sym2 ℕ → unitInterval) :
    PercLib.CriticalLRP.edgeMeasure π
        {ω : PercLib.CriticalLRP.Config ℕ |
          transcript adaptTree (bitOf ω) 1 = [(natEdge (0, true), true)]} =
      propWeight (π (natEdge (0, true))) True := by
  have hlaw : Lawful adaptTree [(natEdge (0, true), true)] := ⟨rfl, trivial⟩
  have hnd : (([(natEdge (0, true), true)] : List (Sym2 ℕ × Bool)).map Prod.fst).Nodup := by simp
  rw [show (1 : ℕ) = ([(natEdge (0, true), true)] : List (Sym2 ℕ × Bool)).length from rfl,
    edgeMeasure_transcript_of_lawful π hlaw hnd]
  simp

end Adaptive

end Window
end LRP

/-! ### Axiom audit -/

set_option linter.hashCommand false

#print axioms LRP.Tree.transcript_eq_iff
#print axioms LRP.Tree.lawful_nodup
#print axioms LRP.Tree.transcriptFrom_halted_at
#print axioms LRP.Window.transcript_eq_cylSet
#print axioms LRP.Window.edgeMeasure_transcript_of_lawful
#print axioms LRP.Window.measurableSet_transcript
#print axioms LRP.Window.tsum_edgeMeasure_transcript
#print axioms LRP.Window.longRangeMeasure_transcript_of_lawful
#print axioms LRP.Window.longRangeMeasure_transcript_snoc
#print axioms LRP.Window.bkl_openProb_le_min
#print axioms LRP.Window.measurableSet_revSet
#print axioms LRP.Window.revSet_mono
#print axioms LRP.Window.tsum_revSet_eq_lintegral
#print axioms LRP.Window.Adaptive.adapt_spec
#print axioms LRP.Window.Adaptive.adapt_transcript_nodup
#print axioms LRP.Window.Adaptive.adapt_is_adaptive
#print axioms LRP.Window.Adaptive.adapt_mass_one
