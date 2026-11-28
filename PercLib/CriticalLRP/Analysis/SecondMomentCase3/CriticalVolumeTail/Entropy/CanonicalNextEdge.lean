/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Integrated from the accepted Ultramath candidate `smx0r4i5b/m1`, based on production revision
`ff6f98be2d0a6737fe0fbde11c5969395c394044`; candidate proof bodies are preserved
unchanged after production-qualified imports.

# A canonical next-edge rule for an arbitrary (in particular infinite) edge type

The finite machine `LRP.Reveal.step` queries `h.choose`, a member of the finite `Finset` of
candidate edges `LRP.Reveal.cand lft rgt st`, which needs `[Fintype E]`.  At the canonical model
the edge type `Sym2 V` is countably infinite and every vertex has infinitely many incident edges,
so that `Finset` does not exist and the next edge has to be *chosen*.

This file supplies a concrete choice with no `Fintype E`, no choice hypothesis and no extra
assumption on the exploration: the edge type carries the canonical enumeration
`Encodable.decode : ℕ → Option E`, and the rule queries the candidate edge of *least
enumerative index*.  The search over `ℕ` is `Nat.find`, so the rule is a function of `(S, Q)`
and the enumeration alone.  `nextEdge_eq_none_iff` identifies its stopping condition with the
absence of any candidate, and `nextIdx_le_encode` is the least-index property.

Nothing here is probabilistic, and no `Fintype`, finite support or halting assumption appears.
-/
module

public import Mathlib.Data.Sym.Card
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Entropy.Revealment

/-!
# The canonical next-edge rule

`IsCand` is the candidate predicate of `LRP.Reveal.cand` without the `Finset`; `candAt` reads it
along the canonical enumeration `Encodable.decode`; `nextIdx`/`nextEdge` take the least index.
-/

set_option autoImplicit false

@[expose] public section

open Finset

namespace LRP
namespace Reveal
namespace Inf

variable {V E : Type*}

/-- `e` is a *candidate* at the state `(S, Q)`: it has an endpoint in the discovered vertex set
`S` and it has not been queried yet.  This is the membership predicate of `LRP.Reveal.cand`, kept
as a predicate so that the candidate set need not be finite and no `Fintype E` is required. -/
def IsCand (lft rgt : E → V) (S : Finset V) (Q : Finset E) (e : E) : Prop :=
  (lft e ∈ S ∨ rgt e ∈ S) ∧ e ∉ Q

section Rule

variable [Encodable E]

open Classical in
/-- Is the `k`-th edge of the canonical enumeration `Encodable.decode` a candidate at `(S, Q)`? -/
noncomputable def candAt (lft rgt : E → V) (S : Finset V) (Q : Finset E) (k : ℕ) : Bool :=
  match Encodable.decode (α := E) k with
  | none => false
  | some e => decide (IsCand lft rgt S Q e)

/-- The candidate predicate, read off at a decoding index. -/
theorem candAt_decode {lft rgt : E → V} {S : Finset V} {Q : Finset E} {k : ℕ} {e : E}
    (h : Encodable.decode (α := E) k = some e) :
    candAt lft rgt S Q k = true ↔ IsCand lft rgt S Q e := by
  unfold candAt
  rw [h]
  simp

/-- Some index carries a candidate iff some edge is a candidate. -/
theorem exists_candAt_iff (lft rgt : E → V) (S : Finset V) (Q : Finset E) :
    (∃ k : ℕ, candAt lft rgt S Q k = true) ↔ ∃ e : E, IsCand lft rgt S Q e := by
  constructor
  · rintro ⟨k, hk⟩
    cases hd : Encodable.decode (α := E) k with
    | none =>
      rw [candAt, hd] at hk
      exact Bool.noConfusion hk
    | some e => exact ⟨e, (candAt_decode hd).1 hk⟩
  · rintro ⟨e, he⟩
    exact ⟨Encodable.encode e, (candAt_decode (Encodable.encodek e)).2 he⟩

/-- A decoding index carrying a candidate decodes to a candidate edge. -/
theorem candAt_exists {lft rgt : E → V} {S : Finset V} {Q : Finset E} {k : ℕ}
    (h : candAt lft rgt S Q k = true) :
    ∃ e : E, Encodable.decode (α := E) k = some e ∧ IsCand lft rgt S Q e := by
  revert h
  cases hd : Encodable.decode (α := E) k with
  | none =>
    intro h
    rw [candAt, hd] at h
    exact Bool.noConfusion h
  | some e =>
    intro h
    exact ⟨e, rfl, (candAt_decode hd).1 h⟩

open Classical in
/-- The least enumerative index of a candidate edge, or `none` when there is no candidate. -/
noncomputable def nextIdx (lft rgt : E → V) (S : Finset V) (Q : Finset E) : Option ℕ :=
  if h : ∃ k : ℕ, candAt lft rgt S Q k = true then some (Nat.find h) else none

open Classical in
/-- **The canonical next edge**: the candidate edge of least enumerative index, or `none` when
there is no candidate edge at all.  The rule depends only on `(S, Q)` and the enumeration. -/
noncomputable def nextEdge (lft rgt : E → V) (S : Finset V) (Q : Finset E) : Option E :=
  (nextIdx lft rgt S Q).bind Encodable.decode

theorem nextIdx_eq_some_find {lft rgt : E → V} {S : Finset V} {Q : Finset E}
    (h : ∃ k : ℕ, candAt lft rgt S Q k = true) :
    nextIdx lft rgt S Q = some (Nat.find h) := by
  unfold nextIdx
  rw [dite_eq_left h]

theorem nextIdx_eq_none_iff {lft rgt : E → V} {S : Finset V} {Q : Finset E} :
    nextIdx lft rgt S Q = none ↔ ¬ ∃ k : ℕ, candAt lft rgt S Q k = true := by
  unfold nextIdx
  split_ifs with h
  · simp [h]
  · simp [h]

theorem nextIdx_spec {lft rgt : E → V} {S : Finset V} {Q : Finset E} {k : ℕ}
    (h : nextIdx lft rgt S Q = some k) : candAt lft rgt S Q k = true := by
  by_cases hex : ∃ j : ℕ, candAt lft rgt S Q j = true
  · rw [nextIdx_eq_some_find hex, Option.some.injEq] at h
    rw [← h]
    exact Nat.find_spec hex
  · rw [nextIdx_eq_none_iff.2 hex] at h
    exact absurd h (by simp)

theorem nextIdx_min {lft rgt : E → V} {S : Finset V} {Q : Finset E} {k : ℕ}
    (h : nextIdx lft rgt S Q = some k) {j : ℕ} (hj : j < k) :
    candAt lft rgt S Q j = false := by
  by_cases hex : ∃ i : ℕ, candAt lft rgt S Q i = true
  · rw [nextIdx_eq_some_find hex, Option.some.injEq] at h
    subst h
    simpa using Nat.find_min hex hj
  · rw [nextIdx_eq_none_iff.2 hex] at h
    exact absurd h (by simp)

/-- **The stopping condition of the rule**: it returns `none` exactly when no edge is a
candidate, i.e. when every edge incident to `S` has already been queried. -/
theorem nextEdge_eq_none_iff {lft rgt : E → V} {S : Finset V} {Q : Finset E} :
    nextEdge lft rgt S Q = none ↔ ∀ e : E, ¬ IsCand lft rgt S Q e := by
  constructor
  · intro h e he
    have hex : ∃ k : ℕ, candAt lft rgt S Q k = true :=
      (exists_candAt_iff lft rgt S Q).2 ⟨e, he⟩
    have hsome := nextIdx_eq_some_find hex
    obtain ⟨e', hdec, -⟩ := candAt_exists (nextIdx_spec hsome)
    have hsome' : nextEdge lft rgt S Q = some e' := by
      rw [nextEdge, hsome]
      exact hdec
    rw [hsome'] at h
    exact absurd h (by simp)
  · intro h
    have hnone : nextIdx lft rgt S Q = none := by
      rw [nextIdx_eq_none_iff]
      rintro ⟨k, hk⟩
      obtain ⟨e, -, hc⟩ := candAt_exists hk
      exact h e hc
    rw [nextEdge, hnone]
    rfl

/-- A queried edge of the rule is a candidate: incident to the discovered set and fresh. -/
theorem nextEdge_isCand {lft rgt : E → V} {S : Finset V} {Q : Finset E} {e : E}
    (h : nextEdge lft rgt S Q = some e) : IsCand lft rgt S Q e := by
  have hex : ∃ k : ℕ, nextIdx lft rgt S Q = some k := by
    cases hi : nextIdx lft rgt S Q with
    | none =>
      rw [nextEdge, hi] at h
      exact absurd h (by simp)
    | some k => exact ⟨k, rfl⟩
  obtain ⟨k, hk⟩ := hex
  obtain ⟨e', hdec, hc⟩ := candAt_exists (nextIdx_spec hk)
  have hk' : Encodable.decode (α := E) k = some e := by
    rw [nextEdge, hk] at h
    simpa using h
  rw [hk'] at hdec
  rw [Option.some.injEq] at hdec
  rw [hdec]
  exact hc

/-- The rule does not stop while a candidate remains. -/
theorem nextEdge_ne_none {lft rgt : E → V} {S : Finset V} {Q : Finset E} {e : E}
    (h : IsCand lft rgt S Q e) : nextEdge lft rgt S Q ≠ none :=
  fun hnone => (nextEdge_eq_none_iff.1 hnone) e h

/-- The index of the rule and the candidate decoded there. -/
theorem nextEdge_exists_idx {lft rgt : E → V} {S : Finset V} {Q : Finset E} {e : E}
    (h : nextEdge lft rgt S Q = some e) :
    ∃ k : ℕ, nextIdx lft rgt S Q = some k ∧ Encodable.decode (α := E) k = some e := by
  have hex : ∃ k : ℕ, nextIdx lft rgt S Q = some k := by
    cases hi : nextIdx lft rgt S Q with
    | none =>
      rw [nextEdge, hi] at h
      exact absurd h (by simp)
    | some k => exact ⟨k, rfl⟩
  obtain ⟨k, hk⟩ := hex
  exact ⟨k, hk, by rw [nextEdge, hk] at h; simpa using h⟩

/-- **Least-index (canonical) choice**: every candidate edge has enumerative index at least the
index at which the rule queries, so the rule is the least unqueried incident edge in the canonical
order, not an arbitrary choice. -/
theorem nextIdx_le_encode {lft rgt : E → V} {S : Finset V} {Q : Finset E} {e : E}
    (h : nextEdge lft rgt S Q = some e) {e' : E} (h' : IsCand lft rgt S Q e') :
    ∃ k : ℕ, nextIdx lft rgt S Q = some k ∧ k ≤ Encodable.encode e' := by
  obtain ⟨k, hk, -⟩ := nextEdge_exists_idx h
  refine ⟨k, hk, ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hfalse := nextIdx_min hk hlt
  have htrue : candAt lft rgt S Q (Encodable.encode e') = true :=
    (candAt_decode (Encodable.encodek e')).2 h'
  rw [hfalse] at htrue
  exact Bool.noConfusion htrue

end Rule

section CanonicalModel

/-- **The enumeration hypothesis holds at the canonical long-range model.**  For a countable
vertex type the edge type `Sym2 V` of the canonical model is countable, hence encodable, so
`nextEdge` applies with `E = Sym2 V` without any `Fintype E` and without an extra enumeration
hypothesis beyond countability of `V`. -/
theorem encodable_sym2 (V : Type*) [Encodable V] : Nonempty (Encodable (Sym2 V)) :=
  ⟨Encodable.ofCountable (Sym2 V)⟩

end CanonicalModel

section FiniteCompat

variable [Fintype E] [DecidableEq V] [DecidableEq E] [Encodable E]

omit [Encodable E] in
/-- Membership in the finite candidate set is the candidate predicate. -/
theorem mem_cand_iff (lft rgt : E → V) (S : Finset V) (Q : Finset E) (e : E) :
    e ∈ cand lft rgt ⟨S, Q⟩ ↔ IsCand lft rgt S Q e := by
  rw [mem_cand]
  exact Iff.rfl

/-- **Compatibility with the finite machine**: on a finite edge type the rule stops exactly when
the finite candidate set `LRP.Reveal.cand` is empty, so the infinite-edge stopping condition
`nextEdge = none` extends the finite one rather than redefining it. -/
theorem nextEdge_eq_none_iff_cand_eq_empty (lft rgt : E → V) (S : Finset V) (Q : Finset E) :
    nextEdge lft rgt S Q = none ↔ cand lft rgt ⟨S, Q⟩ = ∅ := by
  rw [nextEdge_eq_none_iff, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h e he
    exact h e ((mem_cand_iff lft rgt S Q e).1 he)
  · intro h e he
    exact h e ((mem_cand_iff lft rgt S Q e).2 he)

end FiniteCompat

end Inf
end Reveal
end LRP

/-! ### Axiom scope -/

namespace LRP
namespace Reveal
namespace Inf

set_option linter.hashCommand false

#print axioms candAt_decode
#print axioms exists_candAt_iff
#print axioms nextIdx_eq_none_iff
#print axioms nextIdx_spec
#print axioms nextIdx_min
#print axioms nextEdge_eq_none_iff
#print axioms nextEdge_isCand
#print axioms nextIdx_le_encode
#print axioms nextEdge_eq_none_iff_cand_eq_empty
#print axioms encodable_sym2

end Inf
end Reveal
end LRP
