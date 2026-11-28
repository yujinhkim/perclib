/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Integrated from the accepted Ultramath candidate `smx0r4i5b/m1`, based on production revision
`ff6f98be2d0a6737fe0fbde11c5969395c394044`; candidate proof bodies are preserved
unchanged after production-qualified imports.

# Infinite-edge instances of the canonical exploration

The star graph on `ℕ`: the vertex type is `ℕ` and the edge type is `ℕ`, edge `k` joining `0`
to `k + 1`.  Both are infinite, the cluster of the root is either all of `ℕ` (all edges open)
or `{0}` (all edges closed), and the canonical rule of `CanonRule.lean` queries the edges in
order.  The two instances give opposite behaviour of the stopping rule:

* `star_open_stalled`: with every edge open the rule stalls after `n - 1` steps with `n` vertices
  discovered, and `stalled_card_eq_min` computes `#disc = min #K n = n` (`#K = ⊤`);
* `star_closed_not_stalled`: with every edge closed the cluster is the single vertex `{0}`, and yet
  the rule *never* stalls — it queries a fresh closed edge at every step.  So `|disc| <= n`
  does not give halting for an infinite edge type, and `Stalled` is the right hypothesis for the
  truncation identity rather than a consequence of the cap.

The first instance shows the stopped identity is non-vacuous; the second shows that no
almost-sure-halting or finite-support hypothesis is being smuggled in.
-/
module

public import
  PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Entropy.InfiniteExplore

/-!
# The star graph on `ℕ` as an infinite-edge instance
-/

set_option autoImplicit false

@[expose] public section

open Finset

namespace LRP
namespace Reveal
namespace Inf

/-- The left endpoint of every edge of the star: the centre `0`. -/
def starLft : ℕ → ℕ := fun _ => 0

/-- The right endpoint of the edge `k`: the leaf `k + 1`. -/
def starRgt : ℕ → ℕ := fun k => k + 1

/-- **The canonical rule on the star with `Q = range k` queries the edge `k`**: the edges
`0, …, k - 1` have already been queried and every other edge is incident to the centre `0`. -/
theorem star_nextIdx (S : Finset ℕ) (k : ℕ) (hS : 0 ∈ S) :
    nextIdx starLft starRgt S (Finset.range k) = some k := by
  have hcand : IsCand starLft starRgt S (Finset.range k) k :=
    ⟨Or.inl hS, Finset.notMem_range_self⟩
  have hcandAt : candAt starLft starRgt S (Finset.range k) k = true :=
    (candAt_decode (k := k) (e := k) (by simp)).2 hcand
  have hex : ∃ j, candAt starLft starRgt S (Finset.range k) j = true := ⟨k, hcandAt⟩
  rw [nextIdx_eq_some_find hex, Option.some.injEq]
  refine le_antisymm (Nat.find_min' hex hcandAt) ?_
  by_contra hkk
  rw [not_le] at hkk
  have hspec : IsCand starLft starRgt S (Finset.range k) (Nat.find hex) :=
    (candAt_decode (k := Nat.find hex) (e := Nat.find hex) (by simp)).1 (Nat.find_spec hex)
  exact hspec.2 (Finset.mem_range.2 hkk)

/-- The canonical rule queries the edge `k` when the first `k` edges have been queried. -/
theorem star_nextEdge (S : Finset ℕ) (k : ℕ) (hS : 0 ∈ S) :
    nextEdge starLft starRgt S (Finset.range k) = some k := by
  rw [nextEdge, star_nextIdx S k hS]
  simp

/-! ### All edges open: the stall at the cap -/

/-- The star with every edge open. -/
def starOpen : ℕ → Bool := fun _ => true

/-- The star with every edge closed. -/
def starClosed : ℕ → Bool := fun _ => false

theorem star_open_reach (v : ℕ) : Reach starLft starRgt starOpen 0 v := by
  cases v with
  | zero => exact reach_refl starLft starRgt starOpen 0
  | succ m =>
    refine reach_tail (reach_refl starLft starRgt starOpen 0) ?_
    exact ⟨m, rfl, Or.inl ⟨rfl, rfl⟩⟩

/-- With every edge open the cluster of the root is all of `ℕ`. -/
theorem star_open_cluster_univ :
    {v : ℕ | Reach starLft starRgt starOpen 0 v} = Set.univ :=
  Set.eq_univ_of_forall star_open_reach

/-- The cluster of the root is infinite: `#K = ⊤`. -/
theorem star_open_clusterCard : clusterCard starLft starRgt starOpen 0 = ⊤ := by
  rw [clusterCard, star_open_cluster_univ]
  exact Set.encard_eq_top Set.infinite_univ

/-- **The trajectory of the open star**: after `k` steps (for `k < n`) the discovered set is
`{0, …, k}` and the queried edges are `0, …, k - 1`. -/
theorem star_open_istate (n : ℕ) :
    ∀ k, k + 1 ≤ n →
      istate starLft starRgt n starOpen 0 k = ⟨Finset.range (k + 1), Finset.range k⟩ := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [istate_zero, Finset.range_one, Finset.range_zero]
  | succ k ih =>
    intro hk
    rw [istate_succ, ih (by omega),
      istep_of_lt (by rw [Finset.card_range]; omega),
      star_nextEdge (Finset.range (k + 1)) k (Finset.mem_range.2 (Nat.succ_pos k)),
      istepAux_some, ite_eq_left (show starOpen k = true from rfl)]
    have hfar : farS starLft starRgt (Finset.range (k + 1)) k = k + 1 := by
      rw [farS, ite_eq_left (show starLft k ∈ Finset.range (k + 1) from
        Finset.mem_range.2 (Nat.succ_pos k))]
      rfl
    rw [hfar, State.mk.injEq]
    exact ⟨(Finset.range_add_one).symm, (Finset.range_add_one).symm⟩

/-- **The open star stalls at the cap**: after `n - 1` steps it has discovered exactly `n`
vertices. -/
theorem star_open_stalled (n : ℕ) (hn : 1 ≤ n) :
    Stalled starLft starRgt n starOpen 0 (n - 1) := by
  refine Or.inl ?_
  rw [idisc, star_open_istate n (n - 1) (by omega)]
  rw [Finset.card_range, Nat.sub_add_cancel hn]

/-- **The stopped truncation identity computes on the open star**: the discovered set has exactly
`n` vertices, which is `min ⊤ n = min #K n`, so `stalled_card_eq_min` is non-vacuous here. -/
theorem star_open_stalled_card_eq_min (n : ℕ) (hn : 1 ≤ n) :
    (idisc starLft starRgt n starOpen 0 (n - 1)).card = n ∧
      ((idisc starLft starRgt n starOpen 0 (n - 1)).card : ℕ∞) =
        min (clusterCard starLft starRgt starOpen 0) n := by
  refine ⟨?_, stalled_card_eq_min hn (star_open_stalled n hn)⟩
  rw [idisc, star_open_istate n (n - 1) (by omega)]
  rw [Finset.card_range, Nat.sub_add_cancel hn]

/-! ### All edges closed: no stall, although the cluster is a single vertex -/

/-- With every edge closed the only reachable vertex is the root. -/
theorem star_closed_reach {v : ℕ} (h : Reach starLft starRgt starClosed 0 v) : v = 0 := by
  induction h with
  | refl => rfl
  | tail _ hadj ih =>
    obtain ⟨e, hop, -⟩ := hadj
    rw [starClosed] at hop
    exact absurd hop (by simp)

/-- The cluster of the root in the closed star is `{0}`. -/
theorem star_closed_cluster : {v : ℕ | Reach starLft starRgt starClosed 0 v} = {0} := by
  ext v
  refine ⟨fun h => by simpa using star_closed_reach h, ?_⟩
  rintro rfl
  exact reach_refl starLft starRgt starClosed 0

/-- The cluster of the root in the closed star has exactly one vertex. -/
theorem star_closed_clusterCard : clusterCard starLft starRgt starClosed 0 = 1 := by
  rw [clusterCard, star_closed_cluster]
  simp

/-- **The trajectory of the closed star**: the discovered set stays `{0}` and a fresh edge is
queried at every step, as long as the cap is at least `2`. -/
theorem star_closed_istate (n : ℕ) (hn : 2 ≤ n) :
    ∀ k, istate starLft starRgt n starClosed 0 k = ⟨{0}, Finset.range k⟩ := by
  intro k
  induction k with
  | zero => rw [istate_zero, Finset.range_zero]
  | succ k ih =>
    rw [istate_succ, ih,
      istep_of_lt (by rw [Finset.card_singleton]; omega),
      star_nextEdge {0} k (Finset.mem_singleton_self 0),
      istepAux_some, ite_eq_right (by simp [starClosed]), Finset.range_add_one]

/-- **The closed star never stalls**: the exploration queries a fresh closed edge at every step,
even though the cluster of the root is the single vertex `{0}`.  Hence the cap `|disc| <= n` gives
no halting statement on an infinite edge type, and `Stalled` cannot be derived from it. -/
theorem star_closed_not_stalled (n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    ¬ Stalled starLft starRgt n starClosed 0 k := by
  rintro (hbig | hemp)
  · rw [idisc, star_closed_istate n hn k, Finset.card_singleton] at hbig
    omega
  · rw [idisc, iquer, star_closed_istate n hn k,
      star_nextEdge {0} k (Finset.mem_singleton_self 0)] at hemp
    exact absurd hemp (by simp)

/-- **The closed star has no finite candidate cover**: for any finite set `Γ` of edges some
candidate edge lies outside `Γ`.  Otherwise `exists_stalled_of_cand_subset` would produce a stall,
contradicting `star_closed_not_stalled`: the non-halting of the closed star is exactly the failure
of finiteness of the incident edge set, not of the cap `n`. -/
theorem star_closed_no_finite_cand_set (n : ℕ) (hn : 2 ≤ n) (Γ : Finset ℕ) :
    ∃ (j : ℕ) (e : ℕ),
      IsCand starLft starRgt (idisc starLft starRgt n starClosed 0 j)
        (iquer starLft starRgt n starClosed 0 j) e ∧ e ∉ Γ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨j, -, hst⟩ := exists_stalled_of_cand_subset (lft := starLft) (rgt := starRgt)
    (n := n) (ω := starClosed) (root := 0) (Γ := Γ) fun j e he => hcon j e he
  exact star_closed_not_stalled n hn j hst

end Inf
end Reveal
end LRP

/-! ### Axiom scope -/

namespace LRP
namespace Reveal
namespace Inf

set_option linter.hashCommand false

#print axioms star_nextIdx
#print axioms star_nextEdge
#print axioms star_open_clusterCard
#print axioms star_open_istate
#print axioms star_open_stalled
#print axioms star_open_stalled_card_eq_min
#print axioms star_closed_clusterCard
#print axioms star_closed_istate
#print axioms star_closed_not_stalled
#print axioms star_closed_no_finite_cand_set

end Inf
end Reveal
end LRP
