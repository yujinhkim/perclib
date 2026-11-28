/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Integrated from the accepted Ultramath candidate `smx0r4i5b/m1`, based on production revision
`ff6f98be2d0a6737fe0fbde11c5969395c394044`; candidate proof bodies are preserved
unchanged after production-qualified imports.

# The root-cluster exploration on an infinite edge type

Source: T. Hutchcroft, *On the derivation of mean-field percolation critical exponents from the
triangle condition* (arXiv:2106.06400), proof of Theorem 1.3 and Section 3: the decision tree that
"explores the cluster of the origin one edge at a time, stopping if and when it first finds `n`
vertices in `K`", of which the source says

> This decision tree can only query edges with at least one endpoint in `K`, and the edges queried
> by `T` all have endpoints in some set of size at most `n`.

`CriticalVolumeTail/Entropy/Revealment.lean` proves this for a *finite* edge type with the finite
candidate set `cand` and `h.choose`.  At the canonical model the edge type is countably infinite
and `cand` is infinite, so the finite machine does not apply.  This file runs the exploration with
the concrete canonical rule `LRP.Reveal.Inf.nextEdge` of `CanonRule.lean` (least unqueried incident
edge in the enumeration `Encodable.decode`), and proves, for an arbitrary edge type with
`[Encodable E]` and no `Fintype E`:

* `idisc_card_le`, `idisc_reach`, `iquer_incident`, `iquer_open_discovered`: the discovered set has
  at most `n` vertices, consists of vertices reachable from the root by open edges, and every
  queried edge is incident to the discovered set (with both endpoints discovered when open);
* `iquer_succ_eq_insert`, `iquer_card_eq`: every query is a *fresh* edge, so the queried set after
  `k` steps has exactly `k` elements;
* `stalled_cluster_or_card`, `stalled_card_eq_min`: at a stall (either the cap `n` is reached or
  the rule has no candidate left) the discovered set is the whole open cluster of the root, or it
  has exactly `n` vertices; in the `ℕ∞` form, `#disc = min #K n`;
* `exists_quer_witness`: the source's display, every queried edge has an endpoint in a set of at
  most `n` vertices contained in `K`.

No probability, no `Fintype E`, no finite support of `ω`, and no halting hypothesis is used.  The
identification of the finite and infinite stopping rules is
`LRP.Reveal.Inf.nextEdge_eq_none_iff_cand_eq_empty`, and `InfiniteInstance.lean` gives a genuinely
infinite-edge instance, including one in which the exploration never stalls.
-/
module

public import
  PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Entropy.CanonicalNextEdge
public import Mathlib.Data.Set.Card

/-!
# The exploration, its invariants, and its stopping identities
-/

set_option autoImplicit false

@[expose] public section

open Finset

namespace LRP
namespace Reveal
namespace Inf

variable {V E : Type*}

section Aux

variable [DecidableEq V] [DecidableEq E]

/-- The state update of one query: nothing when the rule has no candidate, and otherwise the edge
is added to the queried set and, when open, its far endpoint is discovered. -/
noncomputable def istepAux (lft rgt : E → V) (ω : E → Bool) (st : State V E) (o : Option E) :
    State V E :=
  match o with
  | none => st
  | some e =>
    if ω e = true then ⟨insert (farS lft rgt st.disc e) st.disc, insert e st.quer⟩
    else ⟨st.disc, insert e st.quer⟩

theorem istepAux_none {lft rgt : E → V} {ω : E → Bool} {st : State V E} :
    istepAux lft rgt ω st none = st := rfl

theorem istepAux_some {lft rgt : E → V} {ω : E → Bool} {st : State V E} {e : E} :
    istepAux lft rgt ω st (some e) =
      if ω e = true then ⟨insert (farS lft rgt st.disc e) st.disc, insert e st.quer⟩
      else ⟨st.disc, insert e st.quer⟩ := rfl

/-! ### The one-step lemmas -/

theorem istepAux_disc_mono {lft rgt : E → V} {ω : E → Bool} {st : State V E}
    {o : Option E} : st.disc ⊆ (istepAux lft rgt ω st o).disc := by
  cases o with
  | none => exact Finset.Subset.refl _
  | some e =>
    rw [istepAux_some]
    by_cases h : ω e = true
    · rw [ite_eq_left h]
      exact Finset.subset_insert _ _
    · rw [ite_eq_right h]

theorem istepAux_quer_mono {lft rgt : E → V} {ω : E → Bool} {st : State V E}
    {o : Option E} : st.quer ⊆ (istepAux lft rgt ω st o).quer := by
  cases o with
  | none => exact Finset.Subset.refl _
  | some e =>
    rw [istepAux_some]
    by_cases h : ω e = true
    · rw [ite_eq_left h]
      exact Finset.subset_insert _ _
    · rw [ite_eq_right h]
      exact Finset.subset_insert _ _

theorem istepAux_disc_card_le {lft rgt : E → V} {ω : E → Bool} {st : State V E}
    {o : Option E} : (istepAux lft rgt ω st o).disc.card ≤ st.disc.card + 1 := by
  cases o with
  | none =>
    change st.disc.card ≤ st.disc.card + 1
    exact Nat.le_succ _
  | some e =>
    rw [istepAux_some]
    by_cases h : ω e = true
    · rw [ite_eq_left h]
      exact Finset.card_insert_le _ _
    · rw [ite_eq_right h]
      exact Nat.le_succ _

theorem istepAux_quer_card_le {lft rgt : E → V} {ω : E → Bool} {st : State V E}
    {o : Option E} : (istepAux lft rgt ω st o).quer.card ≤ st.quer.card + 1 := by
  cases o with
  | none =>
    change st.quer.card ≤ st.quer.card + 1
    exact Nat.le_succ _
  | some e =>
    rw [istepAux_some]
    by_cases h : ω e = true
    · rw [ite_eq_left h]
      exact Finset.card_insert_le _ _
    · rw [ite_eq_right h]
      exact Finset.card_insert_le _ _

theorem istepAux_disc_new {lft rgt : E → V} {ω : E → Bool} {st : State V E} {o : Option E}
    {v : V} (hv : v ∈ (istepAux lft rgt ω st o).disc) :
    v ∈ st.disc ∨ ∃ e : E, o = some e ∧ ω e = true ∧ v = farS lft rgt st.disc e := by
  cases o with
  | none => exact Or.inl hv
  | some e =>
    rw [istepAux_some] at hv
    by_cases h : ω e = true
    · rw [ite_eq_left h, Finset.mem_insert] at hv
      rcases hv with hv' | hv'
      · exact Or.inr ⟨e, rfl, h, hv'⟩
      · exact Or.inl hv'
    · rw [ite_eq_right h] at hv
      exact Or.inl hv

theorem istepAux_quer_new {lft rgt : E → V} {ω : E → Bool} {st : State V E} {o : Option E}
    {e : E} (he : e ∈ (istepAux lft rgt ω st o).quer) : e ∈ st.quer ∨ o = some e := by
  cases o with
  | none => exact Or.inl he
  | some e' =>
    rw [istepAux_some] at he
    by_cases h : ω e' = true
    · rw [ite_eq_left h, Finset.mem_insert] at he
      rcases he with he' | he'
      · exact Or.inr (by rw [he'])
      · exact Or.inl he'
    · rw [ite_eq_right h, Finset.mem_insert] at he
      rcases he with he' | he'
      · exact Or.inr (by rw [he'])
      · exact Or.inl he'

end Aux

section Explore

variable [DecidableEq V] [DecidableEq E] [Encodable E]

/-- One step of the exploration: it freezes once the discovered set has `n` vertices, and
otherwise queries the edge proposed by the canonical rule (`none` also freezes it). -/
noncomputable def istep (lft rgt : E → V) (n : ℕ) (ω : E → Bool) (st : State V E) :
    State V E :=
  if n ≤ st.disc.card then st else istepAux lft rgt ω st (nextEdge lft rgt st.disc st.quer)

theorem istep_of_ge {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {st : State V E}
    (h : n ≤ st.disc.card) : istep lft rgt n ω st = st := by
  rw [istep, ite_eq_left h]

theorem istep_of_lt {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {st : State V E}
    (h : ¬ n ≤ st.disc.card) :
    istep lft rgt n ω st = istepAux lft rgt ω st (nextEdge lft rgt st.disc st.quer) := by
  rw [istep, ite_eq_right h]

/-- The exploration state after `k` steps, started from the root. -/
noncomputable def istate (lft rgt : E → V) (n : ℕ) (ω : E → Bool) (root : V) :
    ℕ → State V E
  | 0 => ⟨{root}, ∅⟩
  | k + 1 => istep lft rgt n ω (istate lft rgt n ω root k)

/-- The discovered vertices after `k` steps. -/
noncomputable abbrev idisc (lft rgt : E → V) (n : ℕ) (ω : E → Bool) (root : V)
    (k : ℕ) : Finset V :=
  (istate lft rgt n ω root k).disc

/-- The queried edges after `k` steps. -/
noncomputable abbrev iquer (lft rgt : E → V) (n : ℕ) (ω : E → Bool) (root : V)
    (k : ℕ) : Finset E :=
  (istate lft rgt n ω root k).quer

theorem istate_zero (lft rgt : E → V) (n : ℕ) (ω : E → Bool) (root : V) :
    istate lft rgt n ω root 0 = ⟨{root}, ∅⟩ := rfl

theorem istate_succ (lft rgt : E → V) (n : ℕ) (ω : E → Bool) (root : V) (k : ℕ) :
    istate lft rgt n ω root (k + 1) = istep lft rgt n ω (istate lft rgt n ω root k) := rfl



theorem istep_disc_mono {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {st : State V E} :
    st.disc ⊆ (istep lft rgt n ω st).disc := by
  by_cases h : n ≤ st.disc.card
  · rw [istep_of_ge h]
  · rw [istep_of_lt h]
    exact istepAux_disc_mono

theorem istep_quer_mono {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {st : State V E} :
    st.quer ⊆ (istep lft rgt n ω st).quer := by
  by_cases h : n ≤ st.disc.card
  · rw [istep_of_ge h]
  · rw [istep_of_lt h]
    exact istepAux_quer_mono

end Explore

/-! ### The invariant of the exploration -/

/-- The invariants maintained by the exploration: at most `n` discovered vertices, all of them
reachable from the root by open edges, every queried edge incident to the discovered set, every
*open* queried edge with both endpoints discovered, and the root always discovered. -/
def InvS (lft rgt : E → V) (n : ℕ) (ω : E → Bool) (root : V) (S : Finset V)
    (Q : Finset E) : Prop :=
  S.card ≤ n ∧ (∀ v ∈ S, Reach lft rgt ω root v) ∧
    (∀ e ∈ Q, lft e ∈ S ∨ rgt e ∈ S) ∧
      (∀ e ∈ Q, ω e = true → lft e ∈ S ∧ rgt e ∈ S) ∧ root ∈ S

/-- The invariant of the exploration state. -/
def Inv (lft rgt : E → V) (n : ℕ) (ω : E → Bool) (root : V) (st : State V E) : Prop :=
  InvS lft rgt n ω root st.disc st.quer

section Invariants

variable [DecidableEq V] [DecidableEq E] [Encodable E]

omit [Encodable E] in
theorem invS_open {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {root : V} {S : Finset V}
    {Q : Finset E} (h : InvS lft rgt n ω root S Q) {e : E} (hlt : S.card < n)
    (hincid : lft e ∈ S ∨ rgt e ∈ S) (hopen : ω e = true) :
    InvS lft rgt n ω root (insert (farS lft rgt S e) S) (insert e Q) := by
  obtain ⟨hcard, hreach, hinc, hclos, hroot⟩ := h
  have hspec := mem_insert_farS (lft := lft) (rgt := rgt) (S := S) hincid
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases hmem : farS lft rgt S e ∈ S
    · rw [Finset.card_insert_of_mem hmem]
      exact hcard
    · rw [Finset.card_insert_of_notMem hmem]
      omega
  · intro v hv
    rcases Finset.mem_insert.mp hv with hv' | hv'
    · rw [hv']
      exact reach_farS (lft := lft) (rgt := rgt) hreach hincid hopen
    · exact hreach v hv'
  · intro e' he'
    rcases Finset.mem_insert.mp he' with he'' | he''
    · rw [he'']
      exact Or.inl hspec.1
    · rcases hinc e' he'' with hh | hh
      · exact Or.inl (Finset.mem_insert_of_mem hh)
      · exact Or.inr (Finset.mem_insert_of_mem hh)
  · intro e' he' hop
    rcases Finset.mem_insert.mp he' with he'' | he''
    · rw [he'']
      exact hspec
    · obtain ⟨h1, h2⟩ := hclos e' he'' hop
      exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2⟩
  · exact Finset.mem_insert_of_mem hroot

omit [DecidableEq V] [Encodable E] in
theorem invS_closed {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {root : V} {S : Finset V}
    {Q : Finset E} (h : InvS lft rgt n ω root S Q) {e : E}
    (hincid : lft e ∈ S ∨ rgt e ∈ S) (hclosed : ω e = false) :
    InvS lft rgt n ω root S (insert e Q) := by
  obtain ⟨hcard, hreach, hinc, hclos, hroot⟩ := h
  refine ⟨hcard, hreach, ?_, ?_, hroot⟩
  · intro e' he'
    rcases Finset.mem_insert.mp he' with he'' | he''
    · rw [he'']
      exact hincid
    · exact hinc e' he''
  · intro e' he' hop
    rcases Finset.mem_insert.mp he' with he'' | he''
    · rw [he''] at hop
      rw [hop] at hclosed
      exact absurd hclosed (by simp)
    · exact hclos e' he'' hop

omit [DecidableEq V] [DecidableEq E] [Encodable E] in
theorem inv_init {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {root : V} (hn : 1 ≤ n) :
    Inv lft rgt n ω root ⟨{root}, ∅⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using hn
  · intro v hv
    rw [Finset.mem_singleton] at hv
    rw [hv]
    exact reach_refl lft rgt ω root
  · intro e he
    exact absurd he (Finset.notMem_empty e)
  · intro e he
    exact absurd he (Finset.notMem_empty e)
  · exact Finset.mem_singleton_self root

theorem inv_step {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {root : V} {st : State V E}
    (h : Inv lft rgt n ω root st) : Inv lft rgt n ω root (istep lft rgt n ω st) := by
  have hst : InvS lft rgt n ω root st.disc st.quer := h
  by_cases hbig : n ≤ st.disc.card
  · rw [istep_of_ge hbig]
    exact hst
  · rw [istep_of_lt hbig]
    cases hne : nextEdge lft rgt st.disc st.quer with
    | none =>
      rw [istepAux_none]
      exact hst
    | some e =>
      have hcand := nextEdge_isCand hne
      rw [istepAux_some]
      by_cases hop : ω e = true
      · rw [ite_eq_left hop]
        exact invS_open hst (by omega) hcand.1 hop
      · rw [ite_eq_right hop]
        exact invS_closed hst hcand.1 (by simpa using hop)

/-- **The invariant holds at every time.** -/
theorem inv_istate {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {root : V} (hn : 1 ≤ n)
    (k : ℕ) : Inv lft rgt n ω root (istate lft rgt n ω root k) := by
  induction k with
  | zero => exact inv_init hn
  | succ k ih =>
    rw [istate_succ]
    exact inv_step ih

/-- **The discovered set has at most `n` vertices at every time** (`|disc| <= n`). -/
theorem idisc_card_le {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {root : V} (hn : 1 ≤ n)
    (k : ℕ) : (idisc lft rgt n ω root k).card ≤ n :=
  (inv_istate hn k).1

/-- **Discovery by open paths**: every discovered vertex is reached from the root by open edges. -/
theorem idisc_reach {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {root : V} (hn : 1 ≤ n)
    (k : ℕ) : ∀ v ∈ idisc lft rgt n ω root k, Reach lft rgt ω root v :=
  (inv_istate hn k).2.1

/-- **Incidence to the current discovery**: every queried edge has an endpoint discovered at the
same time. -/
theorem iquer_incident {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {root : V} (hn : 1 ≤ n)
    (k : ℕ) : ∀ e ∈ iquer lft rgt n ω root k, lft e ∈ idisc lft rgt n ω root k ∨
      rgt e ∈ idisc lft rgt n ω root k :=
  (inv_istate hn k).2.2.1

/-- An open queried edge has both endpoints discovered. -/
theorem iquer_open_discovered {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {root : V}
    (hn : 1 ≤ n) (k : ℕ) : ∀ e ∈ iquer lft rgt n ω root k, ω e = true →
      lft e ∈ idisc lft rgt n ω root k ∧ rgt e ∈ idisc lft rgt n ω root k :=
  (inv_istate hn k).2.2.2.1

/-- The root is discovered at every time. -/
theorem root_mem_idisc {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {root : V} (hn : 1 ≤ n)
    (k : ℕ) : root ∈ idisc lft rgt n ω root k :=
  (inv_istate hn k).2.2.2.2

theorem idisc_mono {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {root : V} (k : ℕ) :
    idisc lft rgt n ω root k ⊆ idisc lft rgt n ω root (k + 1) :=
  istep_disc_mono

theorem iquer_mono {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {root : V} (k : ℕ) :
    iquer lft rgt n ω root k ⊆ iquer lft rgt n ω root (k + 1) :=
  istep_quer_mono

theorem idisc_card_succ_le {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {root : V} (k : ℕ) :
    (idisc lft rgt n ω root (k + 1)).card ≤ (idisc lft rgt n ω root k).card + 1 := by
  rw [idisc, idisc, istate_succ]
  by_cases h : n ≤ (istate lft rgt n ω root k).disc.card
  · rw [istep_of_ge h]
    exact Nat.le_succ _
  · rw [istep_of_lt h]
    exact istepAux_disc_card_le

theorem iquer_card_succ_le {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {root : V} (k : ℕ) :
    (iquer lft rgt n ω root (k + 1)).card ≤ (iquer lft rgt n ω root k).card + 1 := by
  rw [iquer, iquer, istate_succ]
  by_cases h : n ≤ (istate lft rgt n ω root k).disc.card
  · rw [istep_of_ge h]
    exact Nat.le_succ _
  · rw [istep_of_lt h]
    exact istepAux_quer_card_le

/-- The discovered set is a finite prefix of size at most `k + 1`. -/
theorem idisc_card_le_succ {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {root : V} (k : ℕ) :
    (idisc lft rgt n ω root k).card ≤ k + 1 := by
  induction k with
  | zero =>
    rw [idisc, istate_zero]
    simp
  | succ k ih => exact (idisc_card_succ_le k).trans (by omega)

/-- The queried set is a finite prefix of size at most `k`. -/
theorem iquer_card_le {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {root : V} (k : ℕ) :
    (iquer lft rgt n ω root k).card ≤ k := by
  induction k with
  | zero =>
    rw [iquer, istate_zero]
    simp
  | succ k ih => exact (iquer_card_succ_le k).trans (by omega)

end Invariants

/-! ### Stalling and the stopping identities -/

section Stop

variable [DecidableEq V] [DecidableEq E] [Encodable E]

/-- **Stalled**: either the discovered set has already reached the cap `n`, or the canonical rule
finds no candidate edge left.  On a finite edge type this is `LRP.Reveal.Stalled` by
`nextEdge_eq_none_iff_cand_eq_empty`. -/
def Stalled (lft rgt : E → V) (n : ℕ) (ω : E → Bool) (root : V) (k : ℕ) : Prop :=
  n ≤ (idisc lft rgt n ω root k).card ∨
    nextEdge lft rgt (idisc lft rgt n ω root k) (iquer lft rgt n ω root k) = none

theorem not_stalled_iff {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {root : V} {k : ℕ} :
    ¬ Stalled lft rgt n ω root k ↔
      ¬ n ≤ (idisc lft rgt n ω root k).card ∧
        ∃ e : E, IsCand lft rgt (idisc lft rgt n ω root k) (iquer lft rgt n ω root k) e := by
  constructor
  · intro h
    refine ⟨fun h1 => h (Or.inl h1), ?_⟩
    by_contra hcon
    exact h (Or.inr (nextEdge_eq_none_iff.2 fun e he => hcon ⟨e, he⟩))
  · rintro ⟨h1, ⟨e, he⟩⟩ (h2 | h2)
    · exact h1 h2
    · exact (nextEdge_eq_none_iff.1 h2) e he

/-- A stalled exploration keeps its state. -/
theorem stalled_step {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {root : V} {k : ℕ}
    (h : Stalled lft rgt n ω root k) :
    istate lft rgt n ω root (k + 1) = istate lft rgt n ω root k := by
  rw [istate_succ]
  rcases h with hbig | hemp
  · exact istep_of_ge hbig
  · by_cases hbig : n ≤ (istate lft rgt n ω root k).disc.card
    · exact istep_of_ge hbig
    · rw [istep_of_lt hbig, hemp]
      exact istepAux_none

theorem istate_eq_of_stalled {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {root : V} {j : ℕ}
    (h : Stalled lft rgt n ω root j) :
    ∀ k, j ≤ k → istate lft rgt n ω root k = istate lft rgt n ω root j := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [istate_succ, ih]
    exact stalled_step h

theorem stalled_mono {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {root : V} {j k : ℕ}
    (hjk : j ≤ k) (h : Stalled lft rgt n ω root j) : Stalled lft rgt n ω root k := by
  have hstate := istate_eq_of_stalled h k hjk
  have h1 : (idisc lft rgt n ω root k) = idisc lft rgt n ω root j := by
    rw [idisc, idisc, hstate]
  have h2 : (iquer lft rgt n ω root k) = iquer lft rgt n ω root j := by
    rw [iquer, iquer, hstate]
  rcases h with hbig | hemp
  · exact Or.inl (by rw [h1]; exact hbig)
  · exact Or.inr (by rw [h1, h2]; exact hemp)

/-- **Freshness**: at a non-stalled step the rule queries one edge, which is incident to the
discovered set and *not* among the previously queried edges. -/
theorem iquer_succ_eq_insert {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {root : V} {k : ℕ}
    (h : ¬ Stalled lft rgt n ω root k) :
    ∃ e : E, iquer lft rgt n ω root (k + 1) = insert e (iquer lft rgt n ω root k) ∧
      e ∉ iquer lft rgt n ω root k ∧
        (lft e ∈ idisc lft rgt n ω root k ∨ rgt e ∈ idisc lft rgt n ω root k) := by
  obtain ⟨hbig, e₀, he₀⟩ := not_stalled_iff.1 h
  have hne : nextEdge lft rgt (idisc lft rgt n ω root k) (iquer lft rgt n ω root k) ≠ none :=
    nextEdge_ne_none he₀
  obtain ⟨e, he⟩ : ∃ e, nextEdge lft rgt (idisc lft rgt n ω root k)
      (iquer lft rgt n ω root k) = some e := by
    cases hx : nextEdge lft rgt (idisc lft rgt n ω root k) (iquer lft rgt n ω root k) with
    | none => exact absurd hx hne
    | some e => exact ⟨e, rfl⟩
  have hcand := nextEdge_isCand he
  refine ⟨e, ?_, hcand.2, hcand.1⟩
  rw [iquer, istate_succ, istep_of_lt hbig, he, istepAux_some]
  by_cases hop : ω e = true
  · rw [ite_eq_left hop]
  · rw [ite_eq_right hop]

/-- **No queried-edge repetition**: before the exploration stalls, the queried set after `k` steps
has exactly `k` elements, so no edge is ever queried twice. -/
theorem iquer_card_eq {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {root : V} {k : ℕ}
    (h : ∀ j, j < k → ¬ Stalled lft rgt n ω root j) :
    (iquer lft rgt n ω root k).card = k := by
  induction k with
  | zero =>
    rw [iquer, istate_zero]
    simp
  | succ k ih =>
    obtain ⟨e, heq, hfresh, -⟩ := iquer_succ_eq_insert (h k (Nat.lt_succ_self k))
    rw [heq, Finset.card_insert_of_notMem hfresh,
      ih fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self k))]

/-- **The stopping identity, closed form**: at a stall the discovered set is the whole open
cluster of the root, or it has exactly `n` vertices. -/
theorem stalled_cluster_or_card {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {root : V}
    {k : ℕ} (hn : 1 ≤ n) (h : Stalled lft rgt n ω root k) :
    (∀ v : V, Reach lft rgt ω root v → v ∈ idisc lft rgt n ω root k) ∨
      (idisc lft rgt n ω root k).card = n := by
  rcases h with hbig | hemp
  · exact Or.inr (le_antisymm (idisc_card_le hn k) hbig)
  · left
    have hstep : ∀ x y : V, x ∈ idisc lft rgt n ω root k → Adj lft rgt ω x y →
        y ∈ idisc lft rgt n ω root k := by
      intro x y hx hadj
      obtain ⟨e, hop, hxy⟩ := hadj
      have hincid : lft e ∈ idisc lft rgt n ω root k ∨
          rgt e ∈ idisc lft rgt n ω root k := by
        rcases hxy with h | h
        · exact Or.inl (h.1.symm ▸ hx)
        · exact Or.inr (h.2.symm ▸ hx)
      by_cases hmem : e ∈ iquer lft rgt n ω root k
      · obtain ⟨h1, h2⟩ := iquer_open_discovered hn k e hmem hop
        rcases hxy with h | h
        · rw [← h.2]; exact h2
        · rw [← h.1]; exact h1
      · exact absurd hemp (nextEdge_ne_none ⟨hincid, hmem⟩)
    intro v hv
    exact mem_of_reach_closed (root_mem_idisc hn k) hstep hv

/-- The cardinality of the open cluster of the root, as an `ℕ∞` (`⊤` if it is infinite). -/
noncomputable def clusterCard (lft rgt : E → V) (ω : E → Bool) (root : V) : ℕ∞ :=
  {v : V | Reach lft rgt ω root v}.encard

/-- **The stopped truncation identity** `|disc| = |K_root| ∧ n`, in the form that is true on an
infinite vertex set: at a stall the number of discovered vertices equals the minimum of the cluster
size and the cap `n`. -/
theorem stalled_card_eq_min {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {root : V} {k : ℕ}
    (hn : 1 ≤ n) (h : Stalled lft rgt n ω root k) :
    ((idisc lft rgt n ω root k).card : ℕ∞) = min (clusterCard lft rgt ω root) n := by
  rcases stalled_cluster_or_card hn h with hcl | hcard
  · have hsub : {v : V | Reach lft rgt ω root v} = (↑(idisc lft rgt n ω root k) : Set V) :=
      Set.eq_of_subset_of_subset (fun v hv => hcl v hv) (fun v hv => idisc_reach hn k v hv)
    have henc : clusterCard lft rgt ω root = ((idisc lft rgt n ω root k).card : ℕ∞) := by
      rw [clusterCard, hsub, Set.encard_coe_eq_coe_finsetCard]
    have hcle : ((idisc lft rgt n ω root k).card : ℕ∞) ≤ (n : ℕ∞) :=
      ENat.natCast_le_natCast.2 (idisc_card_le hn k)
    rw [henc]
    exact (min_eq_left hcle).symm
  · rw [hcard]
    refine (min_eq_right ?_).symm
    have hsub : (↑(idisc lft rgt n ω root k) : Set V) ⊆ {v : V | Reach lft rgt ω root v} :=
      fun v hv => idisc_reach hn k v hv
    have hmono := Set.encard_mono hsub
    rw [Set.encard_coe_eq_coe_finsetCard, hcard] at hmono
    exact hmono

/-- If every candidate edge at every time lies in a fixed finite set `Γ`, then every queried edge
lies in `Γ`. -/
theorem iquer_subset_of_cand_subset {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {root : V}
    {Γ : Finset E}
    (hΓ : ∀ (j : ℕ) (e : E),
      IsCand lft rgt (idisc lft rgt n ω root j) (iquer lft rgt n ω root j) e → e ∈ Γ) :
    ∀ j, iquer lft rgt n ω root j ⊆ Γ := by
  intro j
  induction j with
  | zero =>
    rw [iquer, istate_zero]
    exact Finset.empty_subset Γ
  | succ j ih =>
    by_cases hst : Stalled lft rgt n ω root j
    · rw [iquer, stalled_step hst]
      exact ih
    · obtain ⟨hj1, ⟨e₀, he₀⟩⟩ := not_stalled_iff.1 hst
      obtain ⟨e, he⟩ : ∃ e : E, nextEdge lft rgt (idisc lft rgt n ω root j)
          (iquer lft rgt n ω root j) = some e := by
        cases hx : nextEdge lft rgt (idisc lft rgt n ω root j) (iquer lft rgt n ω root j) with
        | none => exact absurd hx (nextEdge_ne_none he₀)
        | some e => exact ⟨e, rfl⟩
      have hc := nextEdge_isCand he
      have hmem : e ∈ Γ := hΓ j e hc
      rw [iquer, istate_succ, istep_of_lt hj1, he, istepAux_some]
      by_cases hop : ω e = true
      · rw [ite_eq_left hop]
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · exact hmem
        · exact ih hx'
      · rw [ite_eq_right hop]
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · exact hmem
        · exact ih hx'

/-- **Halting from finitely many incident edges.**  If the candidate edges of the exploration stay
inside one finite set `Γ` — in particular if the open cluster of the root has only finitely many
incident edges — then the rule stalls within `#Γ` steps.  This is the positive halting statement
that the cap `|disc| <= n` alone does not give (`star_closed_not_stalled` in
`InfiniteInstance.lean` shows a run that queries a fresh closed edge forever), and it recovers
the finite-edge-type stopping bound `LRP.Reveal.stalled_at_card` with `Γ = univ`. -/
theorem exists_stalled_of_cand_subset {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {root : V}
    {Γ : Finset E}
    (hΓ : ∀ (j : ℕ) (e : E),
      IsCand lft rgt (idisc lft rgt n ω root j) (iquer lft rgt n ω root j) e → e ∈ Γ) :
    ∃ j ≤ Γ.card, Stalled lft rgt n ω root j := by
  by_contra hcon
  rw [not_exists] at hcon
  have hnot : ∀ j, j ≤ Γ.card → ¬ Stalled lft rgt n ω root j :=
    fun j hj hS => hcon j ⟨hj, hS⟩
  have hcard : (iquer lft rgt n ω root Γ.card).card = Γ.card :=
    iquer_card_eq fun j hj => hnot j (le_of_lt hj)
  have hsub : iquer lft rgt n ω root Γ.card ⊆ Γ := iquer_subset_of_cand_subset hΓ Γ.card
  have heq : iquer lft rgt n ω root Γ.card = Γ :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard])
  obtain ⟨-, e, hc⟩ := not_stalled_iff.1 (hnot Γ.card le_rfl)
  have hmem : e ∈ iquer lft rgt n ω root Γ.card := by
    rw [heq]
    exact hΓ Γ.card e hc
  exact hc.2 hmem

/-- On a finite edge type `Γ = univ` satisfies the hypothesis, so the rule stalls within `#E`
steps: the infinite-edge stopping rule contains the finite stopping bound. -/
theorem exists_stalled_of_fintype [Fintype E] (lft rgt : E → V) (n : ℕ) (ω : E → Bool)
    (root : V) : ∃ j ≤ Fintype.card E, Stalled lft rgt n ω root j :=
  exists_stalled_of_cand_subset fun _ e _ => Finset.mem_univ e

/-- **The source's display**: the edges queried by the tree all have an endpoint in a set of at
most `n` vertices contained in the open cluster of the root. -/
theorem exists_quer_witness {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {root : V}
    (hn : 1 ≤ n) (k : ℕ) : ∃ S : Finset V, S.card ≤ n ∧
      (∀ v ∈ S, Reach lft rgt ω root v) ∧
        ∀ e ∈ iquer lft rgt n ω root k, lft e ∈ S ∨ rgt e ∈ S :=
  ⟨idisc lft rgt n ω root k, idisc_card_le hn k, idisc_reach hn k, iquer_incident hn k⟩

end Stop

/-! ### The finite vertex case: agreement with production's `clusterF`

For a finite vertex type the reachable-set cardinal `clusterCard` is the cardinality of the
production cluster `LRP.Reveal.clusterF`, so the `ℕ∞` identity of `stalled_card_eq_min`
specialises to `#disc = min #K n` in `ℕ`, the form of `LRP.Reveal.disc_card_at_card`. -/

section FiniteVertex

variable [Fintype V] [DecidableEq V] [DecidableEq E] [Encodable E]

omit [DecidableEq V] [DecidableEq E] [Encodable E] in
/-- On a finite vertex type the reachable set is production's `clusterF`. -/
theorem clusterCard_eq_clusterF_card (lft rgt : E → V) (ω : E → Bool) (root : V) :
    clusterCard lft rgt ω root = ((clusterF lft rgt ω root).card : ℕ∞) := by
  rw [clusterCard]
  have h : {v : V | Reach lft rgt ω root v} = (↑(clusterF lft rgt ω root) : Set V) := by
    ext v
    simp [mem_clusterF]
  rw [h, Set.encard_coe_eq_coe_finsetCard]

/-- **The finite-cardinality truncation identity**: at a stall the discovered set has
`min #K n` vertices, with production's finite `clusterF` for `K`. -/
theorem stalled_card_eq_min_clusterF {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {root : V}
    {k : ℕ} (hn : 1 ≤ n) (h : Stalled lft rgt n ω root k) :
    (idisc lft rgt n ω root k).card = min (clusterF lft rgt ω root).card n := by
  have hcardE : ((idisc lft rgt n ω root k).card : ℕ∞) =
      min ((clusterF lft rgt ω root).card : ℕ∞) (n : ℕ∞) := by
    have h0 := stalled_card_eq_min (lft := lft) (rgt := rgt) hn h
    rw [clusterCard_eq_clusterF_card (lft := lft) (rgt := rgt) (ω := ω) (root := root)] at h0
    exact h0
  rcases le_total (clusterF lft rgt ω root).card n with hc | hc
  · have h1 : ((idisc lft rgt n ω root k).card : ℕ∞) =
        ((clusterF lft rgt ω root).card : ℕ∞) := by
      rw [hcardE, min_eq_left (ENat.natCast_le_natCast.2 hc)]
    rw [min_eq_left hc]
    exact ENat.natCast_inj.1 h1
  · have h1 : ((idisc lft rgt n ω root k).card : ℕ∞) = (n : ℕ∞) := by
      rw [hcardE, min_eq_right (ENat.natCast_le_natCast.2 hc)]
    rw [min_eq_right hc]
    exact ENat.natCast_inj.1 h1

end FiniteVertex

end Inf
end Reveal
end LRP

/-! ### Axiom scope -/

namespace LRP
namespace Reveal
namespace Inf

set_option linter.hashCommand false

#print axioms iquer_succ_eq_insert
#print axioms iquer_card_eq
#print axioms idisc_card_le
#print axioms idisc_reach
#print axioms iquer_incident
#print axioms iquer_open_discovered
#print axioms exists_quer_witness
#print axioms iquer_subset_of_cand_subset
#print axioms exists_stalled_of_cand_subset
#print axioms exists_stalled_of_fintype
#print axioms stalled_cluster_or_card
#print axioms stalled_card_eq_min
#print axioms clusterCard_eq_clusterF_card
#print axioms stalled_card_eq_min_clusterF

end Inf
end Reveal
end LRP
