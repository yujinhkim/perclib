/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Direction (A) of swarm `smx3b3o7d`, member `m1`.

# No uniform bound on the halting time of the cap-`n` exploration

Source: T. Hutchcroft, arXiv:2106.06400v3, pp. 16--19.  The source's Theorem 3.1 is proved for an
**infinite** ternary answer sequence `X = (X_1, X_2, …)`, padded by `∅` after the halting time
`τ`; the finite-depth chain rule (3.5)--(3.6) is then passed to the limit by lower semicontinuity.
Nothing in that argument bounds `τ` uniformly, and this file records that such a bound provably
fails, so a finite cap-`B` replay cannot be substituted for the infinite stream.

The witness is the star on `ℕ` (edge `k` joins `0` to `k+1`, `LRP.Reveal.Inf.starLft/starRgt`
already in the library) with the *single* open edge `j`:

* `istate_update_le` / `istate_update_frozen` — the exploration queries the edges `0, 1, …, j` in
  order and freezes at time `j+1` with two discovered vertices;
* `step_update_le` / `step_update_ge` — the tree's step is a query at every depth `≤ j` and halts
  from depth `j+1` on;
* `seq_update_le` / `seq_update_ge` — the ternary answer stream is `some` at every depth `≤ j`;
* `no_uniform_halting_bound` — for every `B` there is a configuration in the cluster tail
  `{|K_0| ≥ 2}` whose answer stream still has **no** `∅` in its first `B+1` entries.

So the Borel set `𝔸 = {f | ∃ k, f k = none}` of `BorelComputes.lean` is a countable union
`⋃ k {f | f k = none}` that no single term of the union covers on the configurations that occur:
the depth really is infinite.
-/
module
public import PercLib.CriticalLRP.Analysis.DecisionTree.StreamLaw
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.ClusterDecides.HaltingLaw
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Entropy.InfiniteInstance

public import PercLib.CriticalLRP.Analysis.DecisionTree.BorelComputes.Defs

/-! # Unbounded halting time for canonical exploration -/

/-! # Unbounded halting time for canonical exploration -/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open Finset

namespace LRP
namespace ClusterReveal
namespace BorelCompute
namespace StarWitness

open LRP.Reveal LRP.Reveal.Inf

theorem oneOpen_self (j : ℕ) : oneOpen j j = true := by
  simp [oneOpen]

theorem oneOpen_of_ne {j k : ℕ} (h : k ≠ j) : oneOpen j k = false := by
  simp [oneOpen, Function.update_of_ne h, Inf.starClosed]

/-! ## The trajectory of the exploration -/

/-- **Before the open edge is reached the discovered set is `{0}`** and the queried set is the
initial segment `{0, …, k-1}`: every query is closed. -/
theorem istate_oneOpen_le (j : ℕ) : ∀ k, k ≤ j →
    Inf.istate Inf.starLft Inf.starRgt 2 (oneOpen j) 0 k = ⟨{0}, Finset.range k⟩ := by
  intro k
  induction k with
  | zero => intro _; rw [Inf.istate_zero, Finset.range_zero]
  | succ k ih =>
    intro hk
    rw [Inf.istate_succ, ih (by omega),
      Inf.istep_of_lt (by rw [Finset.card_singleton]; omega),
      Inf.star_nextEdge {0} k (Finset.mem_singleton_self 0),
      Inf.istepAux_some,
      ite_eq_right (by rw [oneOpen_of_ne (by omega)]; simp),
      Finset.range_add_one]

/-- **Frozen from time `j+1` on**: two vertices are discovered and the exploration stops. -/
theorem istate_oneOpen_frozen (j t : ℕ) :
    Inf.istate Inf.starLft Inf.starRgt 2 (oneOpen j) 0 (j + 1 + t) =
      ⟨{0, j + 1}, Finset.range (j + 1)⟩ := by
  induction t with
  | zero =>
    rw [Nat.add_zero, Inf.istate_succ, istate_oneOpen_le j j le_rfl,
      Inf.istep_of_lt (by rw [Finset.card_singleton]; omega),
      Inf.star_nextEdge {0} j (Finset.mem_singleton_self 0),
      Inf.istepAux_some,
      ite_eq_left (by rw [oneOpen_self])]
    have hfar : Reveal.farS Inf.starLft Inf.starRgt ({0} : Finset ℕ) j = j + 1 := by
      rw [Reveal.farS, ite_eq_left (show Inf.starLft j ∈ ({0} : Finset ℕ) from by
        rw [Inf.starLft]
        exact Finset.mem_singleton_self 0)]
      rfl
    rw [hfar, show insert (j + 1) ({0} : Finset ℕ) = {0, j + 1} from by
      ext v
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto, Finset.range_add_one]
  | succ t ih =>
    rw [show j + 1 + (t + 1) = (j + 1 + t) + 1 from by omega, Inf.istate_succ, ih,
      Inf.istep_of_ge (by rw [Finset.card_pair (by omega)])]

/-- The same statement in "eventually" form. -/
theorem istate_oneOpen_of_ge (j : ℕ) {k : ℕ} (hk : j + 1 ≤ k) :
    Inf.istate Inf.starLft Inf.starRgt 2 (oneOpen j) 0 k =
      ⟨{0, j + 1}, Finset.range (j + 1)⟩ := by
  obtain ⟨t, rfl⟩ : ∃ t, k = j + 1 + t := ⟨k - (j + 1), by omega⟩
  exact istate_oneOpen_frozen j t

/-! ## The tree queries up to depth `j` and halts from depth `j+1` on -/

/-- **The tree queries edge `k` at depth `k`** as long as `k ≤ j`. -/
theorem step_oneOpen_le (j k : ℕ) (hk : k ≤ j) :
    (ClusterReplay.replayTree Inf.starLft Inf.starRgt 2 0).step
      (Tree.transcriptFrom (ClusterReplay.replayTree Inf.starLft Inf.starRgt 2 0)
        (oneOpen j) [] k) = some k := by
  rw [ClusterReplay.replayTree_step, ← Tree.transcript,
    ClusterReplay.historyState_transcript, istate_oneOpen_le j k hk,
    ite_eq_right (by rw [Finset.card_singleton]; omega),
    Inf.star_nextEdge {0} k (Finset.mem_singleton_self 0)]

/-- **The tree halts from depth `j+1` on.** -/
theorem step_oneOpen_ge (j : ℕ) {k : ℕ} (hk : j + 1 ≤ k) :
    (ClusterReplay.replayTree Inf.starLft Inf.starRgt 2 0).step
      (Tree.transcriptFrom (ClusterReplay.replayTree Inf.starLft Inf.starRgt 2 0)
        (oneOpen j) [] k) = none := by
  rw [ClusterReplay.replayTree_step, ← Tree.transcript,
    ClusterReplay.historyState_transcript, istate_oneOpen_of_ge j hk,
    ite_eq_left (by rw [Finset.card_pair (by omega)])]

/-- **Every answer up to depth `j` is `some`** (and is the truth value of the queried edge). -/
theorem seq_oneOpen_le (j k : ℕ) (hk : k ≤ j) :
    ClusterReplay.AdaptiveSequence.seq
        (ClusterReplay.replayTree Inf.starLft Inf.starRgt 2 0) (oneOpen j) k = some (oneOpen j k) :=
  ClusterReplay.AdaptiveSequence.seq_of_step_some _ _ (step_oneOpen_le j k hk)

/-- **From depth `j+1` on the answer is `∅`.** -/
theorem seq_oneOpen_ge (j : ℕ) {k : ℕ} (hk : j + 1 ≤ k) :
    ClusterReplay.AdaptiveSequence.seq
        (ClusterReplay.replayTree Inf.starLft Inf.starRgt 2 0) (oneOpen j) k = none :=
  ClusterReplay.AdaptiveSequence.seq_of_step_none _ _ (step_oneOpen_ge j hk)

/-! ## The witness -/

/-- **There is no uniform bound on the halting depth.**  For every `B` there is a configuration
whose root cluster has at least `2` vertices — so the cap-`2` exploration does halt on it — but
whose ternary answer stream contains no `∅` among its first `B+1` entries.

Equivalently: the Borel halting event `𝔸 = {f | ∃ k, f k = none}` of `BorelComputes.lean` is not
equivalent, on the configurations that occur, to any of its finite-depth pieces
`{f | ∃ k ≤ B, f k = none}`.  A finite cap-`B` replay therefore cannot stand in for the infinite
answer sequence in the source's proof. -/
theorem no_uniform_halting_bound (B : ℕ) :
    ∃ ω : ℕ → Bool,
      (2 : ℕ∞) ≤ Inf.clusterCard Inf.starLft Inf.starRgt ω 0 ∧
        (∃ k, ClusterReplay.AdaptiveSequence.seq
          (ClusterReplay.replayTree Inf.starLft Inf.starRgt 2 0) ω k = none) ∧
        ∀ k ≤ B, ClusterReplay.AdaptiveSequence.seq
          (ClusterReplay.replayTree Inf.starLft Inf.starRgt 2 0) ω k ≠ none := by
  refine ⟨oneOpen (B + 1), ?_, ⟨B + 2, seq_oneOpen_ge (B + 1) (by omega)⟩, fun k hk => ?_⟩
  · refine (Inf.exists_cap_iff Inf.starLft Inf.starRgt 2 (oneOpen (B + 1)) 0).1
      ⟨B + 2, ?_⟩
    change 2 ≤ (Inf.istate Inf.starLft Inf.starRgt 2 (oneOpen (B + 1)) 0 (B + 2)).disc.card
    rw [istate_oneOpen_of_ge (B + 1) (by omega), Finset.card_pair (by omega)]
  · rw [seq_oneOpen_le (B + 1) k (by omega)]
    exact Option.some_ne_none _

end StarWitness
end BorelCompute
end ClusterReveal
end LRP

/-! ## Axiom audit -/

namespace LRP
namespace ClusterReveal
namespace BorelCompute
namespace StarWitness

#print axioms istate_oneOpen_le
#print axioms istate_oneOpen_frozen
#print axioms step_oneOpen_le
#print axioms step_oneOpen_ge
#print axioms seq_oneOpen_le
#print axioms seq_oneOpen_ge
#print axioms no_uniform_halting_bound

end StarWitness
end BorelCompute
end ClusterReveal
end LRP
