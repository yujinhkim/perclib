/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Integrated from the independently rebuilt Ultramath candidate `smx01s0xw/m3`.
This is the verified finite greedy-plan/cylinder/event layer only; its unfinished halted
chain-rule supplement is deliberately excluded.

# The greedy cluster exploration as a fresh query plan

Source: T. Hutchcroft, *On the derivation of mean-field percolation critical exponents
from the triangle condition* (arXiv:2106.06400), proof of Theorem 3.1: the decision tree
`T` applied there is the one that "explores the cluster of the origin one edge at a time,
stopping if and when it first finds `n` vertices in `K`", and the key identity at the end
of the proof is `∑_{e ∈ E} J_e · Rev_{β₁}(T,e) = E_{β₁} ∑_{i=1}^{τ} J_i`.

`LRP.Revealment` builds the exploration `LRP.Reveal.state` together with the revealment
probability `LRP.Reveal.Rev lft rgt J β n root k e` of the edge `e` (the probability that
`e` has been queried by time `k`).  `LRP.TranscriptKL` builds the transcript of an abstract
query plan `LRP.QueryPlan E` and the revealment weight
`LRP.rev J β σ k e = ∑_{i<k} P(σ queries e at step i)`, computed from the path weights
`prefMass`.

The two files use the same words for related but distinct objects. This file relates them:
the exploration's active-cylinder revealment is computed exactly, and the difference between
that revealment and the plan's `LRP.rev` is isolated as padding rather than silently set to zero:

* `nextEdge`/`gAux` define the plan `greedyPlan` that queries, at each step, exactly the
  edge chosen by `LRP.Reveal.step`, and, once the exploration has stopped, keeps querying
  edges it has not queried before, so that freshness survives to depth `#E`;
* `fresh_greedyPlan`: the plan never repeats an edge among its first `#E` queries
  (`planInv_gAux` keeps the queried set at one element per step and the next query outside
  it);
* `fst_gAux_ans`: the plan's own bookkeeping of the explored state, replayed from the answer
  path alone, is the exploration state `LRP.Reveal.state` of the configuration;
  `stalled_iff_not_active_ans` and `quer_subset_queried` are its consequences;
* `queried_eq_snd`: the set of edges the plan has queried along an answer path is the set
  recorded by the plan's bookkeeping;
* `greedy_no_repeat`: along the answer path of any configuration, the edges queried at
  distinct steps below `#E` are distinct;
* `ans_cylinders_disjoint`: the configuration cylinders of the answer paths at which the
  exploration queries the same edge are pairwise disjoint;
* `Rev_eq_cylinders`: the exploration's revealment probability is the sum of the masses of
  the complete answer-path cylinders at which the exploration, still active, queries the
  edge — an honest probability computation with `LRP.confWeight` through `fibre_mass`, not a
  notational identification;
* `Rev_le_rev`, `rev_eq_Rev_add_padding`: `Rev ≤ rev` for the plan, with the difference
  exactly the mass of the padding queries issued after the exploration has stopped;
* `sum_rev_halted`, `sum_rev_halted_le`: consequently
  `∑_e J_e Rev_{β₁}(T,e) = E_{β₁}∑_{i<τ} J_i`, and with the charging bound of
  `LRP.Revealment` this is at most `A · ∑_{k=1}^{n} P_{β₁}(|K| ≥ k)`;
* `Rev_eq_of_card_le`: the revealment probability is stable after `#E` steps, so `k = #E`
  is the endpoint bound of the exploration;
* `sum_rev_eq_halted_add_padding`, `klPath_le_rev_add_padding`: the finite two-intensity
  estimate for the concrete plan, `klPath ≤ c · (∑_e J_e Rev) + c · (padding mass)`, with
  the source's per-edge Lemma 3.3 as proved in `Entropy/PerEdgeKL.lean` and the single extra
  term isolated;
* `event_iff_gAux_disc`, `event_determined_by_ans`, `evProb_event_eq_sum`: the source's event
  `{|K| ≥ n}` is decided by the stopping answer path (the tree computes it), and its
  probability is the sum of the masses of the stopping-transcript cylinders on which the
  discovered set has `n` vertices;
* `example_bridge`: a non-vacuous instance on the two-vertex, one-edge graph where the
  exploration's revealment probability, the plan's revealment weight and the single cylinder
  mass are all `1`.

Nothing here is asserted about infinite volume or about the limit `k → ∞`, and the source's
`∅`-padding of the halted transcript — hence the entropy chain rule (3.5)–(3.7) applied to a
variable-length transcript — is not treated: for the finite set `E` the plan must pad with
fresh edges, and `rev_eq_Rev_add_padding` records exactly the extra mass that the `∅`-padding
has to remove before the relative-entropy estimate of `LRP.kl_le` can be applied.
-/
module

public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Entropy.Revealment
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Entropy.TranscriptKL
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Entropy.PerEdgeKL

/-!
# The greedy cluster exploration as a fresh query plan
-/

set_option autoImplicit false

@[expose] public section

open Finset

namespace LRP
namespace Reveal

/-! ## Active (non-stopped) states -/

section Active

variable {V E : Type*}

/-- An exploration state is *active* if the vertex budget is not exhausted and a candidate
edge remains; this is the negation of `Stalled`, stated on the state alone. -/
abbrev Active [Fintype E] [DecidableEq V] [DecidableEq E] (lft rgt : E → V) (n : ℕ)
    (st : State V E) : Prop :=
  ¬ n ≤ st.disc.card ∧ (cand lft rgt st).Nonempty

theorem active_iff_not_stalled [Fintype E] [DecidableEq V] [DecidableEq E]
    {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {root : V} {k : ℕ} :
    Active lft rgt n (state lft rgt n ω root k) ↔ ¬ Stalled lft rgt n ω root k :=
  not_stalled_iff.symm

theorem active_choose_mem [Fintype E] [DecidableEq V] [DecidableEq E]
    {lft rgt : E → V} {n : ℕ} {st : State V E} (h : Active lft rgt n st) :
    h.2.choose ∈ cand lft rgt st :=
  h.2.choose_spec

theorem active_choose_notMem [Fintype E] [DecidableEq V] [DecidableEq E]
    {lft rgt : E → V} {n : ℕ} {st : State V E} (h : Active lft rgt n st) :
    h.2.choose ∉ st.quer :=
  (mem_cand.mp h.2.choose_spec).2

theorem active_choose_incident [Fintype E] [DecidableEq V] [DecidableEq E]
    {lft rgt : E → V} {n : ℕ} {st : State V E} (h : Active lft rgt n st) :
    lft h.2.choose ∈ st.disc ∨ rgt h.2.choose ∈ st.disc :=
  (mem_cand.mp h.2.choose_spec).1

/-- Two proofs of non-emptiness of a candidate set choose the same edge. -/
theorem choose_congr [Fintype E] [DecidableEq V] [DecidableEq E]
    {lft rgt : E → V} {st : State V E} (h h' : (cand lft rgt st).Nonempty) :
    h.choose = h'.choose := by
  rw [Subsingleton.elim h h']

/-- Two proofs of activity choose the same edge. -/
theorem active_choose_congr [Fintype E] [DecidableEq V] [DecidableEq E]
    {lft rgt : E → V} {n : ℕ} {st : State V E} (h h' : Active lft rgt n st) :
    h.2.choose = h'.2.choose :=
  choose_congr h.2 h'.2

end Active

/-! ## The bit-driven step -/

section StepB

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]

/-- One exploration step driven by an explicitly given answer bit: this is `Reveal.step`
with the bit read from the configuration replaced by an argument, so that the resulting
state is a function of the answers alone. -/
noncomputable def stepB (lft rgt : E → V) (n : ℕ) (b : Bool) (st : State V E) : State V E := by
  classical
  exact
    if h : Active lft rgt n st then
      if b then
        ⟨insert (farS lft rgt st.disc h.2.choose) st.disc, insert h.2.choose st.quer⟩
      else ⟨st.disc, insert h.2.choose st.quer⟩
    else st

theorem stepB_of_active {lft rgt : E → V} {n : ℕ} {b : Bool} {st : State V E}
    (h : Active lft rgt n st) :
    stepB lft rgt n b st =
      (if b then
        ⟨insert (farS lft rgt st.disc h.2.choose) st.disc, insert h.2.choose st.quer⟩
      else ⟨st.disc, insert h.2.choose st.quer⟩) := by
  classical
  unfold stepB
  rw [dite_eq_left h]

theorem stepB_of_not_active {lft rgt : E → V} {n : ℕ} {b : Bool} {st : State V E}
    (h : ¬ Active lft rgt n st) : stepB lft rgt n b st = st := by
  classical
  unfold stepB
  rw [dite_eq_right h]

theorem stepB_quer {lft rgt : E → V} {n : ℕ} {b : Bool} {st : State V E}
    (h : Active lft rgt n st) : (stepB lft rgt n b st).quer = insert h.2.choose st.quer := by
  rw [stepB_of_active h]
  cases b <;> rfl

theorem stepB_disc {lft rgt : E → V} {n : ℕ} {b : Bool} {st : State V E}
    (h : Active lft rgt n st) :
    (stepB lft rgt n b st).disc
      = if b then insert (farS lft rgt st.disc h.2.choose) st.disc else st.disc := by
  rw [stepB_of_active h]
  cases b <;> rfl

/-- On an active state the bit-driven step is the exploration step. -/
theorem step_eq_stepB {lft rgt : E → V} {n : ℕ} {ω : E → Bool} {st : State V E}
    (h : Active lft rgt n st) : step lft rgt n ω st = stepB lft rgt n (ω h.2.choose) st := by
  obtain ⟨h1, h2⟩ := h
  have h' : Active lft rgt n st := ⟨h1, h2⟩
  rw [stepB_of_active h']
  by_cases hop : ω h2.choose = true
  · rw [step_of_open h1 h2 hop, ite_eq_left hop]
  · rw [step_of_closed h1 h2 hop, ite_eq_right hop]

end StepB

/-! ## The greedy plan

The plan keeps, for every answer path, the exploration state reached by replaying the
answers, the set of edges it has queried, and the edge it will query next.  While the
exploration is active the next edge is the exploration's own choice; once it has stopped,
a fixed edge not queried earlier is used, so that the plan stays fresh as far as the finite
edge set allows. -/

section Plan

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A fixed edge outside a finite set, when one exists. -/
noncomputable def pickNotMem (q : Finset E) (dflt : E) : E := by
  classical
  exact if h : ∃ e, e ∉ q then h.choose else dflt

theorem pickNotMem_notMem {q : Finset E} {dflt : E} (h : ∃ e, e ∉ q) :
    pickNotMem q dflt ∉ q := by
  classical
  unfold pickNotMem
  rw [dite_eq_left h]
  exact h.choose_spec

/-- The edge queried by the greedy plan: the exploration's candidate if the state is active,
and otherwise a fixed edge not queried before (a padding query). -/
noncomputable def nextEdge (lft rgt : E → V) (n : ℕ) (st : State V E) (q : Finset E)
    (dflt : E) : E := by
  classical
  exact if h : Active lft rgt n st then h.2.choose else pickNotMem q dflt

theorem nextEdge_of_active {lft rgt : E → V} {n : ℕ} {st : State V E} {q : Finset E}
    {dflt : E} (h : Active lft rgt n st) : nextEdge lft rgt n st q dflt = h.2.choose := by
  classical
  unfold nextEdge
  rw [dite_eq_left h]

theorem nextEdge_of_not_active {lft rgt : E → V} {n : ℕ} {st : State V E} {q : Finset E}
    {dflt : E} (h : ¬ Active lft rgt n st) :
    nextEdge lft rgt n st q dflt = pickNotMem q dflt := by
  classical
  unfold nextEdge
  rw [dite_eq_right h]

/-- The plan's bookkeeping along an answer path: the exploration state, the set of edges
already queried, and the edge to query next. -/
noncomputable def gAux (lft rgt : E → V) (n : ℕ) (root : V) (dflt : E) :
    (k : ℕ) → (Fin k → Bool) → State V E × Finset E × E
  | 0, _ => (⟨{root}, ∅⟩, ∅, nextEdge lft rgt n ⟨{root}, ∅⟩ ∅ dflt)
  | k + 1, y =>
    let p := gAux lft rgt n root dflt k (Fin.init y)
    let st' := stepB lft rgt n (y (Fin.last k)) p.1
    let q' := insert p.2.2 p.2.1
    (st', q', nextEdge lft rgt n st' q' dflt)

/-- **The greedy plan of the cluster exploration.**  At depth `k` on the answer path `y` it
queries the edge chosen by `LRP.Reveal.step` replayed along `y`, or a padding edge once the
exploration has stopped. -/
noncomputable def greedyPlan (lft rgt : E → V) (n : ℕ) (root : V) (dflt : E) : QueryPlan E :=
  fun k y => (gAux lft rgt n root dflt k y).2.2

variable {lft rgt : E → V} {n : ℕ} {root : V} {dflt : E}

theorem fst_gAux_zero (y : Fin 0 → Bool) :
    (gAux lft rgt n root dflt 0 y).1 = (⟨{root}, ∅⟩ : State V E) := rfl

theorem snd_fst_gAux_zero (y : Fin 0 → Bool) :
    (gAux lft rgt n root dflt 0 y).2.1 = (∅ : Finset E) := rfl

theorem snd_snd_gAux_zero (y : Fin 0 → Bool) :
    (gAux lft rgt n root dflt 0 y).2.2
      = nextEdge lft rgt n ⟨{root}, ∅⟩ ∅ dflt := rfl

theorem fst_gAux_succ (k : ℕ) (y : Fin (k + 1) → Bool) :
    (gAux lft rgt n root dflt (k + 1) y).1
      = stepB lft rgt n (y (Fin.last k)) (gAux lft rgt n root dflt k (Fin.init y)).1 := rfl

theorem snd_fst_gAux_succ (k : ℕ) (y : Fin (k + 1) → Bool) :
    (gAux lft rgt n root dflt (k + 1) y).2.1
      = insert (gAux lft rgt n root dflt k (Fin.init y)).2.2
          (gAux lft rgt n root dflt k (Fin.init y)).2.1 := rfl

theorem snd_snd_gAux_succ (k : ℕ) (y : Fin (k + 1) → Bool) :
    (gAux lft rgt n root dflt (k + 1) y).2.2
      = nextEdge lft rgt n
          (stepB lft rgt n (y (Fin.last k)) (gAux lft rgt n root dflt k (Fin.init y)).1)
          (insert (gAux lft rgt n root dflt k (Fin.init y)).2.2
            (gAux lft rgt n root dflt k (Fin.init y)).2.1) dflt := rfl

theorem greedyPlan_succ (k : ℕ) (y : Fin (k + 1) → Bool) :
    greedyPlan lft rgt n root dflt (k + 1) y
      = nextEdge lft rgt n
          (stepB lft rgt n (y (Fin.last k)) (gAux lft rgt n root dflt k (Fin.init y)).1)
          (insert (gAux lft rgt n root dflt k (Fin.init y)).2.2
            (gAux lft rgt n root dflt k (Fin.init y)).2.1) dflt := rfl

theorem greedyPlan_zero (y : Fin 0 → Bool) :
    greedyPlan lft rgt n root dflt 0 y = nextEdge lft rgt n ⟨{root}, ∅⟩ ∅ dflt := rfl

end Plan

/-! ## The bookkeeping invariant

While the exploration is active the plan's queried set is exactly the exploration's queried
set, so the next query is an unqueried candidate edge; once the exploration has stopped the
plan only adds padding edges, chosen outside the queried set, which keeps the queries
distinct up to depth `#E`. -/

section Inv

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
  {lft rgt : E → V} {n : ℕ} {root : V} {dflt : E}

/-- The third component of `gAux` is the plan's next query. -/
theorem snd_snd_gAux (k : ℕ) (y : Fin k → Bool) :
    (gAux lft rgt n root dflt k y).2.2
      = nextEdge lft rgt n (gAux lft rgt n root dflt k y).1
          (gAux lft rgt n root dflt k y).2.1 dflt := by
  cases k with
  | zero => exact snd_snd_gAux_zero y
  | succ k => rw [snd_snd_gAux_succ, fst_gAux_succ, snd_fst_gAux_succ]

end Inv

/-- A finite set whose cardinality is below `#E` omits an edge. -/
theorem exists_notMem_of_card_lt {E : Type*} [Fintype E] {s : Finset E}
    (h : s.card < Fintype.card E) : ∃ x, x ∉ s := by
  classical
  by_contra hc
  have hc' : ∀ x, x ∈ s := by
    intro x
    by_contra hx
    exact hc ⟨x, hx⟩
  have huniv : s = univ := eq_univ_of_forall hc'
  rw [huniv, card_univ] at h
  exact absurd h (lt_irrefl _)

section Inv

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
  {lft rgt : E → V} {n : ℕ} {root : V} {dflt : E}

/-- The bookkeeping invariant of `gAux` at depth `k`. -/
structure PlanInv (k : ℕ) (y : Fin k → Bool) : Prop where
  /-- the queried set has one element per step -/
  card_snd : k ≤ Fintype.card E → (gAux lft rgt n root dflt k y).2.1.card = k
  /-- it contains the exploration's queried set -/
  quer_subset : (gAux lft rgt n root dflt k y).1.quer ⊆ (gAux lft rgt n root dflt k y).2.1
  /-- and coincides with it while the exploration is active -/
  active_agree : Active lft rgt n (gAux lft rgt n root dflt k y).1 →
    (gAux lft rgt n root dflt k y).2.1 = (gAux lft rgt n root dflt k y).1.quer
  /-- the next query has not been made yet, as long as the depth is below `#E` -/
  next_notMem : k < Fintype.card E →
    (gAux lft rgt n root dflt k y).2.2 ∉ (gAux lft rgt n root dflt k y).2.1

theorem planInv_gAux (lft rgt : E → V) (n : ℕ) (root : V) (dflt : E) :
    ∀ (k : ℕ) (y : Fin k → Bool),
      PlanInv (lft := lft) (rgt := rgt) (n := n) (root := root) (dflt := dflt) k y
  | 0, y => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _
      rw [snd_fst_gAux_zero]
      simp
    · intro x hx
      rw [fst_gAux_zero] at hx
      exact hx
    · intro _
      rw [fst_gAux_zero, snd_fst_gAux_zero]
    · intro _
      rw [snd_fst_gAux_zero]
      simp
  | k + 1, y => by
    obtain ⟨hc, hs, ha, hn⟩ := planInv_gAux lft rgt n root dflt k (Fin.init y)
    have hnot : k < Fintype.card E →
        (gAux lft rgt n root dflt k (Fin.init y)).2.2
          ∉ (gAux lft rgt n root dflt k (Fin.init y)).2.1 := hn
    have he : ∀ (hA : Active lft rgt n (gAux lft rgt n root dflt k (Fin.init y)).1),
        (gAux lft rgt n root dflt k (Fin.init y)).2.2 = hA.2.choose := by
      intro hA
      rw [snd_snd_gAux, nextEdge_of_active hA]
    have agree' : ∀ (hA' : Active lft rgt n
          (stepB lft rgt n (y (Fin.last k)) (gAux lft rgt n root dflt k (Fin.init y)).1)),
        insert (gAux lft rgt n root dflt k (Fin.init y)).2.2
            (gAux lft rgt n root dflt k (Fin.init y)).2.1
          = (stepB lft rgt n (y (Fin.last k))
              (gAux lft rgt n root dflt k (Fin.init y)).1).quer := by
      intro hA'
      by_cases hA : Active lft rgt n (gAux lft rgt n root dflt k (Fin.init y)).1
      · rw [he hA, ha hA, stepB_quer hA]
      · rw [stepB_of_not_active hA] at hA'
        exact absurd hA' hA
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hle
      rw [snd_fst_gAux_succ, card_insert_of_notMem (hnot (by omega)), hc (by omega)]
    · intro x hx
      rw [fst_gAux_succ] at hx
      rw [snd_fst_gAux_succ]
      by_cases hA : Active lft rgt n (gAux lft rgt n root dflt k (Fin.init y)).1
      · rw [stepB_quer hA] at hx
        rw [he hA]
        rcases mem_insert.mp hx with h | h
        · rw [h]
          exact mem_insert_self _ _
        · exact mem_insert_of_mem (hs h)
      · rw [stepB_of_not_active hA] at hx
        exact mem_insert_of_mem (hs hx)
    · intro hA'
      rw [fst_gAux_succ, snd_fst_gAux_succ]
      exact agree' hA'
    · intro hk
      rw [snd_snd_gAux, fst_gAux_succ, snd_fst_gAux_succ]
      by_cases hA : Active lft rgt n
          (stepB lft rgt n (y (Fin.last k)) (gAux lft rgt n root dflt k (Fin.init y)).1)
      · rw [nextEdge_of_active hA, agree' hA]
        exact active_choose_notMem hA
      · rw [nextEdge_of_not_active hA]
        refine pickNotMem_notMem (exists_notMem_of_card_lt ?_)
        rw [card_insert_of_notMem (hnot (by omega))]
        omega

end Inv

/-! ## Freshness of the greedy plan -/

section Fresh

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The image of `univ` under a function on `Fin (k+1)` splits off the last value. -/
theorem image_univ_fin_succ {α : Type*} [DecidableEq α] {k : ℕ} (f : Fin (k + 1) → α) :
    (univ : Finset (Fin (k + 1))).image f
      = insert (f (Fin.last k)) ((univ : Finset (Fin k)).image fun j => f j.castSucc) := by
  ext a
  simp only [mem_image, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨i, rfl⟩
    cases i using Fin.lastCases with
    | last => exact Or.inl rfl
    | cast j => exact Or.inr ⟨j, rfl⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨Fin.last k, rfl⟩
    · exact ⟨j.castSucc, rfl⟩

variable {lft rgt : E → V} {n : ℕ} {root : V} {dflt : E}

/-- **The plan's queried edges are its bookkeeping set.** -/
theorem queried_eq_snd : ∀ (k : ℕ) (y : Fin k → Bool),
    queried (greedyPlan lft rgt n root dflt) y = (gAux lft rgt n root dflt k y).2.1
  | 0, y => by
    rw [snd_fst_gAux_zero]
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro x hx
    rw [queried, mem_image] at hx
    obtain ⟨i, -, -⟩ := hx
    exact i.elim0
  | k + 1, y => by
    rw [queried, image_univ_fin_succ (f := qe (greedyPlan lft rgt n root dflt) y)]
    have h1 : qe (greedyPlan lft rgt n root dflt) y (Fin.last k)
        = greedyPlan lft rgt n root dflt k (Fin.init y) := by
      rw [qe_last]
    have h2 : (fun j : Fin k => qe (greedyPlan lft rgt n root dflt) y j.castSucc)
        = fun j => qe (greedyPlan lft rgt n root dflt) (Fin.init y) j := by
      funext j
      rw [qe_castSucc]
    rw [h1, h2, ← queried, queried_eq_snd k (Fin.init y), greedyPlan, snd_fst_gAux_succ]

/-- **The greedy plan is fresh up to the number of edges.**  The exploration queries a new
candidate edge at every active step, and the padding after it has stopped avoids the edges
queried before, so no edge is queried twice among the first `#E` queries. -/
theorem fresh_greedyPlan (lft rgt : E → V) (n : ℕ) (root : V) (dflt : E) :
    Fresh (greedyPlan lft rgt n root dflt) (Fintype.card E) := by
  intro k hk y j
  have hnot := (planInv_gAux lft rgt n root dflt k y).next_notMem hk
  have hmem : qe (greedyPlan lft rgt n root dflt) y j
      ∈ (gAux lft rgt n root dflt k y).2.1 := by
    rw [← queried_eq_snd k y]
    exact mem_queried.mpr ⟨j, rfl⟩
  rw [greedyPlan]
  exact fun h => hnot (h ▸ hmem)

end Fresh

/-! ## Agreement with the exploration -/

section Agree

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
  {lft rgt : E → V} {n : ℕ} {root : V} {dflt : E}

/-- **Replaying the answers gives the exploration state.**  The state that the plan computes
from the answer path alone is the exploration state of the configuration. -/
theorem fst_gAux_ans (k : ℕ) (ω : E → Bool) :
    (gAux lft rgt n root dflt k (ans (greedyPlan lft rgt n root dflt) ω k)).1
      = state lft rgt n ω root k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fst_gAux_succ, init_ans_succ, last_ans_succ, state_succ, ← ih]
    by_cases hA : Active lft rgt n
        (gAux lft rgt n root dflt k (ans (greedyPlan lft rgt n root dflt) ω k)).1
    · have hq : greedyPlan lft rgt n root dflt k
          (ans (greedyPlan lft rgt n root dflt) ω k) = hA.2.choose := by
        rw [greedyPlan, snd_snd_gAux, nextEdge_of_active hA]
      rw [hq]
      exact (step_eq_stepB hA).symm
    · rw [stepB_of_not_active hA]
      by_cases hbig : n ≤ (gAux lft rgt n root dflt k
          (ans (greedyPlan lft rgt n root dflt) ω k)).1.disc.card
      · rw [step_of_lt hbig]
      · have hne : ¬ (cand lft rgt (gAux lft rgt n root dflt k
            (ans (greedyPlan lft rgt n root dflt) ω k)).1).Nonempty :=
          fun hne => hA ⟨hbig, hne⟩
        rw [step_of_empty hbig hne]

/-- The exploration has stopped exactly when the plan's state is not active. -/
theorem stalled_iff_not_active_ans (k : ℕ) (ω : E → Bool) :
    Stalled lft rgt n ω root k ↔
      ¬ Active lft rgt n (gAux lft rgt n root dflt k
        (ans (greedyPlan lft rgt n root dflt) ω k)).1 := by
  rw [fst_gAux_ans]
  exact ⟨fun hs hA => (active_iff_not_stalled.mp hA) hs,
    fun h => not_not.mp fun hs => h (active_iff_not_stalled.mpr hs)⟩

/-- **Every edge the exploration has queried is queried by the plan.** -/
theorem quer_subset_queried (k : ℕ) (ω : E → Bool) :
    (state lft rgt n ω root k).quer ⊆ queried (greedyPlan lft rgt n root dflt)
      (ans (greedyPlan lft rgt n root dflt) ω k) := by
  rw [queried_eq_snd, ← fst_gAux_ans]
  exact (planInv_gAux lft rgt n root dflt k
    (ans (greedyPlan lft rgt n root dflt) ω k)).quer_subset

/-- **The stopping path does not repeat an edge.**  Along the answer path of any
configuration, the edges queried at distinct steps below `#E` are distinct. -/
theorem greedy_no_repeat (k : ℕ) (hk : k ≤ Fintype.card E) (ω : E → Bool) :
    ∀ i j : Fin k, i ≠ j →
      greedyPlan lft rgt n root dflt i.val (ans (greedyPlan lft rgt n root dflt) ω i.val)
        ≠ greedyPlan lft rgt n root dflt j.val
            (ans (greedyPlan lft rgt n root dflt) ω j.val) := by
  intro i j hij h
  apply hij
  have hinj := qe_inj (fresh_greedyPlan lft rgt n root dflt) hk
    (ans (greedyPlan lft rgt n root dflt) ω k) i j
  refine hinj ?_
  rw [qe_ans, qe_ans]
  exact h

end Agree


/-! ## The revealment probability as a mass of answer-path cylinders -/

section Cylinder

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The unrestricted sum of the configuration weights over an event. -/
noncomputable def evSum {E : Type*} [Fintype E] (J : E → ℝ) (β : ℝ)
    (A : Set (E → Bool)) : ℝ := by
  classical
  exact ∑ ω : E → Bool, if ω ∈ A then confWeight J β ω else 0

/-- The event probability is the unrestricted sum of the configuration weights. -/
theorem evProb_eq_evSum {J : E → ℝ} {β : ℝ} (A : Set (E → Bool)) :
    evProb J β A = evSum J β A := by
  classical
  rw [evProb, evSum, Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun x => by simp) ?_
  intro ω _
  by_cases h : ω ∈ A <;> simp [h]

/-- Regrouping a sum over configurations by the answer path it induces. -/
theorem sum_fibre_eq {k : ℕ} {σ : QueryPlan E} (f : (Fin k → Bool) → ℝ)
    (g : (E → Bool) → ℝ) :
    ∑ ω : E → Bool, f (ans σ ω k) * g ω
      = ∑ y : Fin k → Bool, f y *
          ∑ ω : E → Bool, (if ans σ ω k = y then g ω else 0) := by
  classical
  have hinner : ∀ ω : E → Bool,
      (∑ y : Fin k → Bool, f y * if ans σ ω k = y then g ω else 0)
        = f (ans σ ω k) * g ω := by
    intro ω
    rw [show (∑ y : Fin k → Bool, f y * if ans σ ω k = y then g ω else 0)
        = ∑ y : Fin k → Bool, if ans σ ω k = y then f y * g ω else 0 from
      Finset.sum_congr rfl fun y _ => by
        by_cases hy : ans σ ω k = y
        · rw [ite_eq_left hy, ite_eq_left hy]
        · rw [ite_eq_right hy, ite_eq_right hy, mul_zero]]
    rw [Finset.sum_ite_eq, ite_eq_left (mem_univ _)]
  calc ∑ ω : E → Bool, f (ans σ ω k) * g ω
      = ∑ ω : E → Bool, ∑ y : Fin k → Bool, f y * if ans σ ω k = y then g ω else 0 :=
        Finset.sum_congr rfl fun ω _ => (hinner ω).symm
    _ = ∑ y : Fin k → Bool, ∑ ω : E → Bool, f y * if ans σ ω k = y then g ω else 0 :=
        Finset.sum_comm
    _ = ∑ y : Fin k → Bool, f y * ∑ ω : E → Bool, (if ans σ ω k = y then g ω else 0) :=
        Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm

variable {lft rgt : E → V} {n : ℕ} {root : V} {dflt : E}

/-- **The exploration queries each edge at most once**, so the indicator of "the edge has
been queried by time `k`" is the sum over the steps at which the exploration queried it. -/
theorem sum_indicator_quer (k : ℕ) (ω : E → Bool) (e : E) :
    ∑ i ∈ Finset.range k,
        (if Active lft rgt n (gAux lft rgt n root dflt i
              (ans (greedyPlan lft rgt n root dflt) ω i)).1 ∧
            greedyPlan lft rgt n root dflt i
              (ans (greedyPlan lft rgt n root dflt) ω i) = e
          then (1 : ℝ) else 0)
      = if e ∈ (state lft rgt n ω root k).quer then 1 else 0 := by
  induction k with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, state_zero]
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hst : Stalled lft rgt n ω root k
    · have hna : ¬ Active lft rgt n (gAux lft rgt n root dflt k
          (ans (greedyPlan lft rgt n root dflt) ω k)).1 :=
        (stalled_iff_not_active_ans k ω).mp hst
      rw [show (state lft rgt n ω root (k + 1)) = state lft rgt n ω root k from
        stalled_step hst]
      simp [hna]
    · obtain ⟨hbig, hne⟩ := not_stalled_iff.mp hst
      have has : Active lft rgt n (gAux lft rgt n root dflt k
          (ans (greedyPlan lft rgt n root dflt) ω k)).1 := by
        by_contra hA
        exact hst ((stalled_iff_not_active_ans k ω).mpr hA)
      have hplan : greedyPlan lft rgt n root dflt k
          (ans (greedyPlan lft rgt n root dflt) ω k) = hne.choose := by
        rw [greedyPlan, snd_snd_gAux, show (gAux lft rgt n root dflt k
            (ans (greedyPlan lft rgt n root dflt) ω k)).1 = state lft rgt n ω root k from
          fst_gAux_ans k ω]
        exact nextEdge_of_active ⟨hbig, hne⟩
      have hmemq : hne.choose ∉ (state lft rgt n ω root k).quer :=
        (mem_cand.mp hne.choose_spec).2
      have hq : (state lft rgt n ω root (k + 1)).quer
          = insert hne.choose (state lft rgt n ω root k).quer := by
        rw [state_succ]
        by_cases hop : ω hne.choose = true
        · rw [step_of_open hbig hne hop]
        · rw [step_of_closed hbig hne hop]
      simp only [hq]
      rcases eq_or_ne e hne.choose with heq | hne'
      · subst heq
        have hcond : Active lft rgt n (gAux lft rgt n root dflt k
            (ans (greedyPlan lft rgt n root dflt) ω k)).1 ∧
              greedyPlan lft rgt n root dflt k
                (ans (greedyPlan lft rgt n root dflt) ω k) = hne.choose := ⟨has, hplan⟩
        simp [hcond, hmemq]
      · have hcond : ¬ (Active lft rgt n (gAux lft rgt n root dflt k
            (ans (greedyPlan lft rgt n root dflt) ω k)).1 ∧
              greedyPlan lft rgt n root dflt k
                (ans (greedyPlan lft rgt n root dflt) ω k) = e) :=
          fun h => hne' (h.2.symm.trans hplan)
        by_cases hmemE : e ∈ (state lft rgt n ω root k).quer
        · simp [hcond, hmemE]
        · have hnotin : e ∉ insert hne.choose (state lft rgt n ω root k).quer := by
            intro h
            rcases mem_insert.mp h with h' | h'
            · exact hne' h'
            · exact hmemE h'
          simp [hcond, hmemE, hnotin]

/-- The mass of a complete answer-path fibre is the path weight. -/
theorem sum_ite_confWeight {J : E → ℝ} {β : ℝ} {k : ℕ} {σ : QueryPlan E}
    (hσ : Fresh σ k)
    (y : Fin k → Bool) :
    ∑ ω : E → Bool, (if ans σ ω k = y then confWeight J β ω else 0)
      = prefMass J β σ k y := by
  classical
  have h : (∑ ω : E → Bool, (if ans σ ω k = y then confWeight J β ω else 0))
      = evSum J β {ω : E → Bool | ans σ ω k = y} := by
    rw [evSum]
    refine Finset.sum_congr (Finset.ext fun x => by simp) fun ω _ => ?_
    by_cases hy : ans σ ω k = y <;> simp [hy]
  rw [h, ← evProb_eq_evSum]
  exact fibre_mass hσ J β y

/-- **The revealment probability is a sum of cylinder masses.**  The probability that the
exploration has queried `e` by time `k` is the sum, over the steps `i < k` and the complete
answer paths of length `i` at which the exploration is still active and queries `e`, of the
product-Bernoulli masses of the cylinders of those paths.  These cylinders are disjoint, and
the exploration queries a given edge at most once, so nothing is counted twice. -/
theorem Rev_eq_cylinders {J : E → ℝ} {β : ℝ} (k : ℕ) (hk : k ≤ Fintype.card E) (e : E) :
    Rev lft rgt J β n root k e
      = ∑ i ∈ Finset.range k, ∑ y : Fin i → Bool,
          (if Active lft rgt n (gAux lft rgt n root dflt i y).1 ∧
              greedyPlan lft rgt n root dflt i y = e
            then prefMass J β (greedyPlan lft rgt n root dflt) i y else 0) := by
  classical
  have hfresh : ∀ i, i < k → Fresh (greedyPlan lft rgt n root dflt) i := fun i hi =>
    (fresh_greedyPlan lft rgt n root dflt).mono (by omega)
  have hpt : ∀ ω : E → Bool,
      (if e ∈ (state lft rgt n ω root k).quer then confWeight J β ω else 0)
        = ∑ i ∈ Finset.range k,
            (if Active lft rgt n (gAux lft rgt n root dflt i
                  (ans (greedyPlan lft rgt n root dflt) ω i)).1 ∧
                greedyPlan lft rgt n root dflt i
                  (ans (greedyPlan lft rgt n root dflt) ω i) = e
              then (1 : ℝ) else 0) * confWeight J β ω := by
    intro ω
    rw [← Finset.sum_mul, sum_indicator_quer k ω e]
    by_cases h : e ∈ (state lft rgt n ω root k).quer <;> simp [h]
  rw [Rev, evProb_eq_evSum]
  rw [show evSum J β {ω : E → Bool | e ∈ quer lft rgt n ω root k}
      = ∑ ω : E → Bool,
          (if e ∈ quer lft rgt n ω root k then confWeight J β ω else 0) from by
    rw [evSum]
    refine Finset.sum_congr (Finset.ext fun x => by simp) fun ω _ => ?_
    by_cases h : e ∈ quer lft rgt n ω root k <;> simp [h]]
  calc ∑ ω : E → Bool,
        (if e ∈ quer lft rgt n ω root k then confWeight J β ω else 0)
      = ∑ ω : E → Bool, ∑ i ∈ Finset.range k,
          (if Active lft rgt n (gAux lft rgt n root dflt i
                (ans (greedyPlan lft rgt n root dflt) ω i)).1 ∧
              greedyPlan lft rgt n root dflt i
                (ans (greedyPlan lft rgt n root dflt) ω i) = e
            then (1 : ℝ) else 0) * confWeight J β ω :=
        Finset.sum_congr rfl fun ω _ => hpt ω
    _ = ∑ i ∈ Finset.range k, ∑ ω : E → Bool,
          (if Active lft rgt n (gAux lft rgt n root dflt i
                (ans (greedyPlan lft rgt n root dflt) ω i)).1 ∧
              greedyPlan lft rgt n root dflt i
                (ans (greedyPlan lft rgt n root dflt) ω i) = e
            then (1 : ℝ) else 0) * confWeight J β ω :=
        Finset.sum_comm
    _ = ∑ i ∈ Finset.range k, ∑ y : Fin i → Bool,
          (if Active lft rgt n (gAux lft rgt n root dflt i y).1 ∧
              greedyPlan lft rgt n root dflt i y = e
            then (1 : ℝ) else 0) * prefMass J β (greedyPlan lft rgt n root dflt) i y := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hfr := hfresh i (Finset.mem_range.mp hi)
        rw [sum_fibre_eq (σ := greedyPlan lft rgt n root dflt)
          (fun y => if Active lft rgt n (gAux lft rgt n root dflt i y).1 ∧
              greedyPlan lft rgt n root dflt i y = e then (1 : ℝ) else 0)
          (confWeight J β)]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [sum_ite_confWeight hfr y]
    _ = ∑ i ∈ Finset.range k, ∑ y : Fin i → Bool,
          (if Active lft rgt n (gAux lft rgt n root dflt i y).1 ∧
              greedyPlan lft rgt n root dflt i y = e
            then prefMass J β (greedyPlan lft rgt n root dflt) i y else 0) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
        by_cases h : Active lft rgt n (gAux lft rgt n root dflt i y).1 ∧
            greedyPlan lft rgt n root dflt i y = e
        · rw [ite_eq_left h, ite_eq_left h, one_mul]
        · rw [ite_eq_right h, ite_eq_right h, zero_mul]

/-- **The revealment weight `rev` of the greedy plan dominates the exploration's revealment
probability.**  The difference is the mass of the padding queries issued after the exploration
has stopped, at which the plan queries an edge not dictated by the exploration. -/
theorem Rev_le_rev {J : E → ℝ} {β : ℝ} (hJ : ∀ e : E, 0 < J e) (hβ : 0 < β)
    (k : ℕ) (hk : k ≤ Fintype.card E) (e : E) :
    Rev lft rgt J β n root k e ≤ rev J β (greedyPlan lft rgt n root dflt) k e := by
  classical
  rw [Rev_eq_cylinders (dflt := dflt) k hk e, rev]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun y _ => ?_
  by_cases h : Active lft rgt n (gAux lft rgt n root dflt i y).1 ∧
      greedyPlan lft rgt n root dflt i y = e
  · rw [ite_eq_left h, ite_eq_left h.2]
  · rw [ite_eq_right h]
    by_cases h2 : greedyPlan lft rgt n root dflt i y = e
    · rw [ite_eq_left h2]
      exact (prefMass_pos hJ hβ i y).le
    · rw [ite_eq_right h2]

/-- **The source's identity `∑_e J_e Rev_{β₁}(T,e) = E_{β₁} ∑_{i<τ} J_i`** for the
cluster exploration, in finite form: the `J`-weighted revealment sum is the sum, over the
active steps and the complete answer paths reaching them, of the mass of the path times the
weight of the edge queried there. -/
theorem sum_rev_halted {J : E → ℝ} {β : ℝ} (k : ℕ) (hk : k ≤ Fintype.card E) :
    ∑ e : E, J e * Rev lft rgt J β n root k e
      = ∑ i ∈ Finset.range k, ∑ y : Fin i → Bool,
          (if Active lft rgt n (gAux lft rgt n root dflt i y).1
            then prefMass J β (greedyPlan lft rgt n root dflt) i y *
              J (greedyPlan lft rgt n root dflt i y) else 0) := by
  classical
  have h1 : ∑ e : E, J e * Rev lft rgt J β n root k e
      = ∑ e : E, ∑ i ∈ Finset.range k, ∑ y : Fin i → Bool,
          (if Active lft rgt n (gAux lft rgt n root dflt i y).1 ∧
              greedyPlan lft rgt n root dflt i y = e
            then J e * prefMass J β (greedyPlan lft rgt n root dflt) i y else 0) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Rev_eq_cylinders (dflt := dflt) k hk e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : Active lft rgt n (gAux lft rgt n root dflt i y).1 ∧
        greedyPlan lft rgt n root dflt i y = e
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : Active lft rgt n (gAux lft rgt n root dflt i y).1
  · rw [ite_eq_left h]
    have hpt : ∀ x : E,
        (if Active lft rgt n (gAux lft rgt n root dflt i y).1 ∧
            greedyPlan lft rgt n root dflt i y = x
          then J x * prefMass J β (greedyPlan lft rgt n root dflt) i y else 0)
        = (if greedyPlan lft rgt n root dflt i y = x
          then J x * prefMass J β (greedyPlan lft rgt n root dflt) i y else 0) := by
      intro x
      by_cases hx : greedyPlan lft rgt n root dflt i y = x
      · rw [ite_eq_left (show Active lft rgt n (gAux lft rgt n root dflt i y).1 ∧
            greedyPlan lft rgt n root dflt i y = x from ⟨h, hx⟩), ite_eq_left hx]
      · rw [ite_eq_right (fun hh : Active lft rgt n (gAux lft rgt n root dflt i y).1 ∧
            greedyPlan lft rgt n root dflt i y = x => hx hh.2), ite_eq_right hx]
    have hsum : (∑ x : E, (if Active lft rgt n (gAux lft rgt n root dflt i y).1 ∧
          greedyPlan lft rgt n root dflt i y = x
        then J x * prefMass J β (greedyPlan lft rgt n root dflt) i y else 0))
        = ∑ x : E, (if greedyPlan lft rgt n root dflt i y = x
        then J x * prefMass J β (greedyPlan lft rgt n root dflt) i y else 0) :=
      Finset.sum_congr (Finset.ext fun z => by simp) fun x _ => hpt x
    rw [hsum]
    rw [Finset.sum_ite_eq, ite_eq_left (mem_univ _)]
    ring
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [ite_eq_right (fun hh : Active lft rgt n (gAux lft rgt n root dflt i y).1 ∧
      greedyPlan lft rgt n root dflt i y = x => h hh.1)]

end Cylinder

/-! ## The source's chain for the cluster-exploration decision tree -/

section SourceChain

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {lft rgt : E → V} {n : ℕ} {root : V} {dflt : E} {J : E → ℝ} {A β : ℝ}

/-- **The source's equality, with the budget**: for the greedy plan of the cluster
exploration, the transcript-side expectation `E_β ∑_{i<τ} J_i` is the `J`-weighted revealment
sum, and it is at most `A · ∑_{k=1}^{n} P_β(|K| ≥ k)`.  This is the last line of the proof of
[2106.06400, Theorem 3.1] followed by the display in the proof of Theorem 1.3. -/
theorem sum_rev_halted_le (hJ : ∀ e : E, 0 < J e) (hβ : 0 < β)
    (hA : ∀ v : V, weightAt lft rgt J v = A) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range (Fintype.card E), ∑ y : Fin i → Bool,
        (if Active lft rgt n (gAux lft rgt n root dflt i y).1
          then prefMass J β (greedyPlan lft rgt n root dflt) i y *
            J (greedyPlan lft rgt n root dflt i y) else 0)
      ≤ A * ∑ j ∈ Finset.Icc 1 n,
          evProb J β {ω : E → Bool | j ≤ (clusterF lft rgt ω root).card} := by
  rw [← sum_rev_halted (lft := lft) (rgt := rgt) (n := n) (root := root) (dflt := dflt)
    (J := J) (β := β) (Fintype.card E) le_rfl]
  exact revealment_budget_stopped (lft := lft) (rgt := rgt) hJ hβ hA hn root

end SourceChain

/-! ## A non-vacuous instance

The two-vertex graph with one edge of weight `1` (`LRP.Reveal.exLft`, `exRgt`, `exJ`): the
exploration queries the single edge at its first step, the plan is fresh to depth `1`, and both
the exploration's revealment probability and the plan's revealment weight are `1`. -/

section Example

/-- The plan's revealment weight of the single edge of the two-vertex example is `1`. -/
theorem ex_rev_plan (β : ℝ) :
    rev exJ β (greedyPlan exLft exRgt 2 false ()) 1 () = 1 := by
  rw [rev, Finset.sum_range_one]
  have hpt : ∀ y : Fin 0 → Bool,
      (if greedyPlan exLft exRgt 2 false () 0 y = ()
        then prefMass exJ β (greedyPlan exLft exRgt 2 false ()) 0 y else 0)
        = prefMass exJ β (greedyPlan exLft exRgt 2 false ()) 0 y := by
    intro y
    rw [ite_eq_left (Subsingleton.elim _ ())]
  rw [Finset.sum_congr rfl fun y _ => hpt y, prefMass_sum]

/-- The greedy plan's first query is the only edge, and the state is active at step `0`. -/
theorem ex_active (y : Fin 0 → Bool) :
    Active exLft exRgt 2 (gAux exLft exRgt 2 false () 0 y).1 := by
  refine ⟨?_, ?_⟩
  · rw [fst_gAux_zero]
    simp
  · refine ⟨(), ?_⟩
    rw [fst_gAux_zero]
    simp [cand, exLft]

/-- **A non-vacuous instance of the bridge.**  In the two-vertex example, the exploration's
revealment probability (`LRP.Reveal.ex_rev_one`), the plan's revealment weight, and the
cylinder mass of the single step at which the exploration is active all equal `1`. -/
theorem example_bridge (β : ℝ) :
    Rev exLft exRgt exJ β 2 false 1 () = 1 ∧
      rev exJ β (greedyPlan exLft exRgt 2 false ()) 1 () = 1 ∧
      Fresh (greedyPlan exLft exRgt 2 false ()) 1 ∧
      (∑ y : Fin 0 → Bool,
        (if Active exLft exRgt 2 (gAux exLft exRgt 2 false () 0 y).1 ∧
            greedyPlan exLft exRgt 2 false () 0 y = ()
          then prefMass exJ β (greedyPlan exLft exRgt 2 false ()) 0 y else 0)) = 1 := by
  have hcyl : (∑ y : Fin 0 → Bool,
        (if Active exLft exRgt 2 (gAux exLft exRgt 2 false () 0 y).1 ∧
            greedyPlan exLft exRgt 2 false () 0 y = ()
          then prefMass exJ β (greedyPlan exLft exRgt 2 false ()) 0 y else 0)) = 1 := by
    have hpt : ∀ y : Fin 0 → Bool,
        (if Active exLft exRgt 2 (gAux exLft exRgt 2 false () 0 y).1 ∧
            greedyPlan exLft exRgt 2 false () 0 y = ()
          then prefMass exJ β (greedyPlan exLft exRgt 2 false ()) 0 y else 0)
        = prefMass exJ β (greedyPlan exLft exRgt 2 false ()) 0 y := by
      intro y
      rw [ite_eq_left (show Active exLft exRgt 2 (gAux exLft exRgt 2 false () 0 y).1 ∧
          greedyPlan exLft exRgt 2 false () 0 y = () from
        ⟨ex_active y, Subsingleton.elim _ _⟩)]
    rw [Finset.sum_congr rfl fun y _ => hpt y, prefMass_sum]
  exact ⟨ex_rev_one β, ex_rev_plan β,
    (fresh_greedyPlan exLft exRgt 2 false ()).mono (by simp), hcyl⟩

end Example


set_option linter.hashCommand false in
#print axioms active_iff_not_stalled

set_option linter.hashCommand false in
#print axioms step_eq_stepB

set_option linter.hashCommand false in
#print axioms snd_snd_gAux

set_option linter.hashCommand false in
#print axioms planInv_gAux

set_option linter.hashCommand false in
#print axioms image_univ_fin_succ

set_option linter.hashCommand false in
#print axioms queried_eq_snd

set_option linter.hashCommand false in
#print axioms fresh_greedyPlan

set_option linter.hashCommand false in
#print axioms fst_gAux_ans

set_option linter.hashCommand false in
#print axioms stalled_iff_not_active_ans

set_option linter.hashCommand false in
#print axioms quer_subset_queried

set_option linter.hashCommand false in
#print axioms greedy_no_repeat

set_option linter.hashCommand false in
#print axioms evProb_eq_evSum

set_option linter.hashCommand false in
#print axioms sum_fibre_eq

set_option linter.hashCommand false in
#print axioms sum_indicator_quer

set_option linter.hashCommand false in
#print axioms sum_ite_confWeight

set_option linter.hashCommand false in
#print axioms Rev_eq_cylinders

set_option linter.hashCommand false in
#print axioms Rev_le_rev

set_option linter.hashCommand false in
#print axioms sum_rev_halted

set_option linter.hashCommand false in
#print axioms sum_rev_halted_le

set_option linter.hashCommand false in
#print axioms ex_rev_plan

set_option linter.hashCommand false in
#print axioms example_bridge


/-! ## Disjointness of the cylinders, the padding deficiency, and stabilisation -/

section Refine

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
  {lft rgt : E → V} {n : ℕ} {root : V} {dflt : E}

/-- **The cylinders at which the exploration queries an edge are pairwise disjoint.**  Two
complete answer paths of different lengths at which the exploration queries the same edge have
disjoint configuration cylinders: a configuration in both would make the plan query the same
edge at two different steps, which freshness forbids. -/
theorem ans_cylinders_disjoint {k : ℕ} (hk : k ≤ Fintype.card E) {e : E} {i j : ℕ}
    (hj : j < k) (hij : i < j) {y : Fin i → Bool} {y' : Fin j → Bool}
    (hy : greedyPlan lft rgt n root dflt i y = e)
    (hy' : greedyPlan lft rgt n root dflt j y' = e) :
    Disjoint {ω : E → Bool | ans (greedyPlan lft rgt n root dflt) ω i = y}
      {ω : E → Bool | ans (greedyPlan lft rgt n root dflt) ω j = y'} := by
  classical
  refine Set.disjoint_left.2 fun ω h1 h2 => ?_
  have hji : j + 1 ≤ Fintype.card E := by omega
  have hx : (⟨i, by omega⟩ : Fin (j + 1)) ≠ ⟨j, by omega⟩ := by
    intro hcon
    have hval : i = j := congrArg Fin.val hcon
    omega
  have hfl : qe (greedyPlan lft rgt n root dflt) (ans (greedyPlan lft rgt n root dflt) ω (j + 1))
        (⟨i, by omega⟩ : Fin (j + 1))
      = qe (greedyPlan lft rgt n root dflt) (ans (greedyPlan lft rgt n root dflt) ω (j + 1))
        ⟨j, by omega⟩ := by
    rw [qe_ans, qe_ans, h1, h2, hy, hy']
  exact hx (qe_inj (N := Fintype.card E) (n := j + 1)
    (fresh_greedyPlan lft rgt n root dflt) hji
    (ans (greedyPlan lft rgt n root dflt) ω (j + 1))
    (⟨i, by omega⟩ : Fin (j + 1)) ⟨j, by omega⟩ hfl)

/-- **The exact deficiency of `Rev ≤ rev`.**  The plan's revealment weight exceeds the
exploration's revealment probability by precisely the mass of the steps at which the
exploration has already stopped, i.e. of the padding queries.  This isolates exactly what the
`∅`-padding of the source's halted transcript has to remove. -/
theorem rev_eq_Rev_add_padding {J : E → ℝ} {β : ℝ} (k : ℕ) (hk : k ≤ Fintype.card E)
    (e : E) :
    rev J β (greedyPlan lft rgt n root dflt) k e
      = Rev lft rgt J β n root k e
        + ∑ i ∈ Finset.range k, ∑ y : Fin i → Bool,
            (if ¬ Active lft rgt n (gAux lft rgt n root dflt i y).1 ∧
                greedyPlan lft rgt n root dflt i y = e
              then prefMass J β (greedyPlan lft rgt n root dflt) i y else 0) := by
  classical
  have hpt : ∀ (i : ℕ) (y : Fin i → Bool),
      (if greedyPlan lft rgt n root dflt i y = e
        then prefMass J β (greedyPlan lft rgt n root dflt) i y else 0)
        = (if Active lft rgt n (gAux lft rgt n root dflt i y).1 ∧
              greedyPlan lft rgt n root dflt i y = e
            then prefMass J β (greedyPlan lft rgt n root dflt) i y else 0)
          + (if ¬ Active lft rgt n (gAux lft rgt n root dflt i y).1 ∧
                greedyPlan lft rgt n root dflt i y = e
              then prefMass J β (greedyPlan lft rgt n root dflt) i y else 0) := by
    intro i y
    by_cases ha : Active lft rgt n (gAux lft rgt n root dflt i y).1
    · by_cases h2 : greedyPlan lft rgt n root dflt i y = e
      · rw [ite_eq_left h2,
          ite_eq_left (show Active lft rgt n (gAux lft rgt n root dflt i y).1 ∧
            greedyPlan lft rgt n root dflt i y = e from ⟨ha, h2⟩),
          ite_eq_right (fun h : ¬ Active lft rgt n (gAux lft rgt n root dflt i y).1 ∧
            greedyPlan lft rgt n root dflt i y = e => h.1 ha), add_zero]
      · rw [ite_eq_right h2,
          ite_eq_right (fun h : Active lft rgt n (gAux lft rgt n root dflt i y).1 ∧
            greedyPlan lft rgt n root dflt i y = e => h2 h.2),
          ite_eq_right (fun h : ¬ Active lft rgt n (gAux lft rgt n root dflt i y).1 ∧
            greedyPlan lft rgt n root dflt i y = e => h2 h.2), add_zero]
    · by_cases h2 : greedyPlan lft rgt n root dflt i y = e
      · rw [ite_eq_left h2,
          ite_eq_right (fun h : Active lft rgt n (gAux lft rgt n root dflt i y).1 ∧
            greedyPlan lft rgt n root dflt i y = e => ha h.1),
          ite_eq_left (show ¬ Active lft rgt n (gAux lft rgt n root dflt i y).1 ∧
            greedyPlan lft rgt n root dflt i y = e from ⟨ha, h2⟩), zero_add]
      · rw [ite_eq_right h2,
          ite_eq_right (fun h : Active lft rgt n (gAux lft rgt n root dflt i y).1 ∧
            greedyPlan lft rgt n root dflt i y = e => h2 h.2),
          ite_eq_right (fun h : ¬ Active lft rgt n (gAux lft rgt n root dflt i y).1 ∧
            greedyPlan lft rgt n root dflt i y = e => h2 h.2), add_zero]
  rw [Rev_eq_cylinders (dflt := dflt) k hk e, rev, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr (Finset.ext fun z => by simp) fun y _ => hpt i y

/-- **The revealment probability is stable after the exploration has stopped.**  Running the
exploration beyond `#E` steps does not change the probability that an edge has been queried. -/
theorem Rev_eq_of_card_le {J : E → ℝ} {β : ℝ} {k : ℕ} (hk : Fintype.card E ≤ k) (e : E) :
    Rev lft rgt J β n root k e = Rev lft rgt J β n root (Fintype.card E) e := by
  classical
  rw [Rev, Rev,
    show {ω : E → Bool | e ∈ quer lft rgt n ω root k}
        = {ω : E → Bool | e ∈ quer lft rgt n ω root (Fintype.card E)} from by
      ext ω
      change e ∈ (state lft rgt n ω root k).quer ↔
        e ∈ (state lft rgt n ω root (Fintype.card E)).quer
      rw [state_eq_of_stalled (stalled_at_card lft rgt n ω root) k hk]]

end Refine


set_option linter.hashCommand false in
#print axioms ans_cylinders_disjoint

set_option linter.hashCommand false in
#print axioms rev_eq_Rev_add_padding

set_option linter.hashCommand false in
#print axioms Rev_eq_of_card_le


/-! ## The finite two-intensity estimate, with the halting gap isolated

`LRP.kl_le_of_lemma33` bounds the transcript divergence of any fresh-at-depth plan by the
source's constant times the plan's `J`-weighted revealment weight.  For the greedy plan of the
cluster exploration that weight splits, by `rev_eq_Rev_add_padding`, into the exploration's own
revealment sum and the mass of the padding queries issued after the exploration has stopped.
The estimate below is therefore the finite two-intensity estimate with exactly one term left:
the padding term, which the source's `∅`-padded halted transcript removes. -/

section KL

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
  {lft rgt : E → V} {n : ℕ} {root : V} {dflt : E}

/-- **The `J`-weighted revealment weight splits at the stopping time.** -/
theorem sum_rev_eq_halted_add_padding {J : E → ℝ} {β : ℝ} (k : ℕ) :
    ∑ e : E, J e * rev J β (greedyPlan lft rgt n root dflt) k e
      = (∑ i ∈ Finset.range k, ∑ y : Fin i → Bool,
            (if Active lft rgt n (gAux lft rgt n root dflt i y).1
              then prefMass J β (greedyPlan lft rgt n root dflt) i y *
                J (greedyPlan lft rgt n root dflt i y) else 0))
        + ∑ i ∈ Finset.range k, ∑ y : Fin i → Bool,
            (if ¬ Active lft rgt n (gAux lft rgt n root dflt i y).1
              then prefMass J β (greedyPlan lft rgt n root dflt) i y *
                J (greedyPlan lft rgt n root dflt i y) else 0) := by
  classical
  rw [← sum_step_weight (σ := greedyPlan lft rgt n root dflt) J β k,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr (Finset.ext fun z => by simp) fun y _ => ?_
  by_cases ha : Active lft rgt n (gAux lft rgt n root dflt i y).1
  · rw [ite_eq_left ha,
      ite_eq_right (fun h : ¬ Active lft rgt n (gAux lft rgt n root dflt i y).1 => h ha),
      add_zero]
  · rw [ite_eq_right ha, ite_eq_left (show ¬ Active
      lft rgt n (gAux lft rgt n root dflt i y).1 from ha), zero_add]

/-- **The finite two-intensity estimate for the cluster exploration**, with the padding term
explicit: the transcript divergence of the greedy plan is at most the source's constant times
the exploration's own `J`-weighted revealment sum, plus the same constant times the mass of the
steps at which the exploration had already stopped.  Only the second term is outside the
source's estimate, and it is exactly what the `∅`-padding of the halted transcript avoids. -/
theorem klPath_le_rev_add_padding {J : E → ℝ} {β₁ β₂ : ℝ} (hJ : ∀ e : E, 0 < J e)
    (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂) (k : ℕ) (hk : k ≤ Fintype.card E) :
    klPath J β₁ β₂ (greedyPlan lft rgt n root dflt) k
      ≤ ((β₂ - β₁) ^ 2 / (2 * β₁)) * (∑ e : E, J e * Rev lft rgt J β₁ n root k e)
        + ((β₂ - β₁) ^ 2 / (2 * β₁)) *
          (∑ i ∈ Finset.range k, ∑ y : Fin i → Bool,
            (if ¬ Active lft rgt n (gAux lft rgt n root dflt i y).1
              then prefMass J β₁ (greedyPlan lft rgt n root dflt) i y *
                J (greedyPlan lft rgt n root dflt i y) else 0)) := by
  classical
  have hkl := kl_le_of_lemma33 (σ := greedyPlan lft rgt n root dflt)
    (fun a b ha hb => bkl_one_sub_exp_le ha hb) hJ hβ₁ hβ k
  rw [sum_rev_eq_halted_add_padding (lft := lft) (rgt := rgt) (n := n) (root := root)
    (dflt := dflt) (J := J) (β := β₁) k,
    ← sum_rev_halted (J := J) (β := β₁) k hk] at hkl
  calc klPath J β₁ β₂ (greedyPlan lft rgt n root dflt) k
      ≤ ((β₂ - β₁) ^ 2 / (2 * β₁)) *
          ((∑ e : E, J e * Rev lft rgt J β₁ n root k e)
            + ∑ i ∈ Finset.range k, ∑ y : Fin i → Bool,
                (if ¬ Active lft rgt n (gAux lft rgt n root dflt i y).1
                  then prefMass J β₁ (greedyPlan lft rgt n root dflt) i y *
                    J (greedyPlan lft rgt n root dflt i y) else 0)) := hkl
    _ = ((β₂ - β₁) ^ 2 / (2 * β₁)) * (∑ e : E, J e * Rev lft rgt J β₁ n root k e)
        + ((β₂ - β₁) ^ 2 / (2 * β₁)) *
          (∑ i ∈ Finset.range k, ∑ y : Fin i → Bool,
            (if ¬ Active lft rgt n (gAux lft rgt n root dflt i y).1
              then prefMass J β₁ (greedyPlan lft rgt n root dflt) i y *
                J (greedyPlan lft rgt n root dflt i y) else 0)) := by ring

end KL


set_option linter.hashCommand false in
#print axioms sum_rev_eq_halted_add_padding

set_option linter.hashCommand false in
#print axioms klPath_le_rev_add_padding

/-! ## The source's event is computed by the transcript

The source applies its Theorem 3.1 to the event `A = {|K| ≥ n}` and to a decision tree `T` that
"Borel-computes" it.  In the finite model this has a precise meaning: the event is decided by the
answer path of the greedy plan at the stopping depth `#E`, because the plan's replayed state
determines the discovered set, whose size at that depth is `|K| ∧ n`. -/

section Event

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {lft rgt : E → V} {n : ℕ} {root : V} {dflt : E}

/-- The event `{|K| ≥ n}` is decided by the plan's bookkeeping at the stopping depth `#E`. -/
theorem event_iff_gAux_disc (hn : 1 ≤ n) (ω : E → Bool) :
    n ≤ (clusterF lft rgt ω root).card ↔
      n ≤ (gAux lft rgt n root dflt (Fintype.card E)
        (ans (greedyPlan lft rgt n root dflt) ω (Fintype.card E))).1.disc.card := by
  have hcard := disc_card_at_card (lft := lft) (rgt := rgt) n ω root hn
  have hstate := fst_gAux_ans (lft := lft) (rgt := rgt) (n := n) (root := root)
    (dflt := dflt) (Fintype.card E) ω
  have hmin : (gAux lft rgt n root dflt (Fintype.card E)
        (ans (greedyPlan lft rgt n root dflt) ω (Fintype.card E))).1.disc.card
      = min (clusterF lft rgt ω root).card n := by
    rw [hstate]
    exact hcard
  rw [hmin]
  constructor
  · intro h
    exact le_of_eq (min_eq_right h).symm
  · intro h
    exact le_trans h (min_le_left _ _)

/-- Two configurations with the same stopping answer path are both in `{|K| ≥ n}` or both not:
the tree computes the event. -/
theorem event_determined_by_ans (hn : 1 ≤ n) {ω ω' : E → Bool}
    (h : ans (greedyPlan lft rgt n root dflt) ω (Fintype.card E)
      = ans (greedyPlan lft rgt n root dflt) ω' (Fintype.card E)) :
    (n ≤ (clusterF lft rgt ω root).card ↔ n ≤ (clusterF lft rgt ω' root).card) := by
  rw [event_iff_gAux_disc hn ω, event_iff_gAux_disc hn ω', h]

/-- **The probability of the event as a sum over the stopping transcript.**  With `σ` the greedy
plan, the probability of `{|K| ≥ n}` is the sum of the masses of the stopping answer paths on
which the discovered set has `n` vertices — the form in which the source feeds the event into its
entropy estimate. -/
theorem evProb_event_eq_sum (hn : 1 ≤ n) {J : E → ℝ} {β : ℝ} :
    evProb J β {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card}
      = ∑ y : Fin (Fintype.card E) → Bool,
          (if n ≤ (gAux lft rgt n root dflt (Fintype.card E) y).1.disc.card
            then prefMass J β (greedyPlan lft rgt n root dflt) (Fintype.card E) y
            else 0) := by
  classical
  have hfr : Fresh (greedyPlan lft rgt n root dflt) (Fintype.card E) :=
    fresh_greedyPlan lft rgt n root dflt
  have h1 : evProb J β {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card}
      = ∑ ω : E → Bool,
          (if n ≤ (clusterF lft rgt ω root).card then confWeight J β ω else 0) := by
    rw [evProb_eq_evSum]
    unfold evSum
    refine Finset.sum_congr (Finset.ext fun z => by simp) fun ω _ => ?_
    by_cases h : n ≤ (clusterF lft rgt ω root).card <;> simp [h]
  have h2 : (∑ ω : E → Bool,
        (if n ≤ (clusterF lft rgt ω root).card then confWeight J β ω else 0))
      = ∑ ω : E → Bool,
          (if n ≤ (gAux lft rgt n root dflt (Fintype.card E)
              (ans (greedyPlan lft rgt n root dflt) ω (Fintype.card E))).1.disc.card
            then confWeight J β ω else 0) := by
    refine Finset.sum_congr (Finset.ext fun z => by simp) fun ω _ => ?_
    by_cases h : n ≤ (clusterF lft rgt ω root).card
    · rw [ite_eq_left h, ite_eq_left ((event_iff_gAux_disc hn ω).mp h)]
    · rw [ite_eq_right h, ite_eq_right fun hh => h ((event_iff_gAux_disc hn ω).mpr hh)]
  have h3 : (∑ ω : E → Bool,
        (if n ≤ (gAux lft rgt n root dflt (Fintype.card E)
            (ans (greedyPlan lft rgt n root dflt) ω (Fintype.card E))).1.disc.card
          then confWeight J β ω else 0))
      = ∑ ω : E → Bool,
          (if n ≤ (gAux lft rgt n root dflt (Fintype.card E)
              (ans (greedyPlan lft rgt n root dflt) ω (Fintype.card E))).1.disc.card
            then (1 : ℝ) else 0) * confWeight J β ω := by
    refine Finset.sum_congr (Finset.ext fun z => by simp) fun ω _ => ?_
    by_cases h : n ≤ (gAux lft rgt n root dflt (Fintype.card E)
        (ans (greedyPlan lft rgt n root dflt) ω (Fintype.card E))).1.disc.card
    · rw [ite_eq_left h, ite_eq_left h, one_mul]
    · rw [ite_eq_right h, ite_eq_right h, zero_mul]
  have h4 : (∑ ω : E → Bool,
        (if n ≤ (gAux lft rgt n root dflt (Fintype.card E)
            (ans (greedyPlan lft rgt n root dflt) ω (Fintype.card E))).1.disc.card
          then (1 : ℝ) else 0) * confWeight J β ω)
      = ∑ y : Fin (Fintype.card E) → Bool,
          (if n ≤ (gAux lft rgt n root dflt (Fintype.card E) y).1.disc.card
            then (1 : ℝ) else 0) *
            ∑ ω : E → Bool,
              (if ans (greedyPlan lft rgt n root dflt) ω (Fintype.card E) = y
                then confWeight J β ω else 0) :=
    sum_fibre_eq (σ := greedyPlan lft rgt n root dflt)
      (fun y => if n ≤ (gAux lft rgt n root dflt (Fintype.card E) y).1.disc.card
        then (1 : ℝ) else 0) (confWeight J β)
  have h5 : (∑ y : Fin (Fintype.card E) → Bool,
        (if n ≤ (gAux lft rgt n root dflt (Fintype.card E) y).1.disc.card
          then (1 : ℝ) else 0) *
          ∑ ω : E → Bool,
            (if ans (greedyPlan lft rgt n root dflt) ω (Fintype.card E) = y
              then confWeight J β ω else 0))
      = ∑ y : Fin (Fintype.card E) → Bool,
          (if n ≤ (gAux lft rgt n root dflt (Fintype.card E) y).1.disc.card
            then prefMass J β (greedyPlan lft rgt n root dflt) (Fintype.card E) y
            else 0) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [sum_ite_confWeight hfr y]
    by_cases h : n ≤ (gAux lft rgt n root dflt (Fintype.card E) y).1.disc.card
    · rw [ite_eq_left h, ite_eq_left h, one_mul]
    · rw [ite_eq_right h, ite_eq_right h, zero_mul]
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

end Event

set_option linter.hashCommand false in
#print axioms event_iff_gAux_disc

set_option linter.hashCommand false in
#print axioms event_determined_by_ans

set_option linter.hashCommand false in
#print axioms evProb_event_eq_sum

end Reveal
end LRP
