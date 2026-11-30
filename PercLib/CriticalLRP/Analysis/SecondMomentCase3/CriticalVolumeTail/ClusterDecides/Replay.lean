module

public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.ClusterDecides.Cap

/-! # Canonical cluster-tail exploration and finite witnesses -/

/-
Direction (C) of swarm `smx2xm106`, member `m2`.

# The canonical replay decision tree halts exactly on the cluster-tail event

`LRP.ClusterReplay.replayTree lft rgt n root` is the cap-aware canonical decision tree: it queries
the least-index edge incident to the set discovered so far and halts when the cap `n` is reached
or when no candidate edge is left (`LRP.ClusterReplay.replayTree_halt_iff_stalled`).

`S2Cap.exists_cap_iff` identifies "the cap is reached at some time" with `n ≤ |K_root|` for the
canonical exploration.  This file transports that identity to the decision tree:

* `replayTree_halts_iff_clusterCard`: the tree halts at some finite time **iff**
  `n ≤ |K_root|`, under the single combinatorial hypothesis that no finite vertex set has only
  finitely many incident edges — which holds at the canonical model and is proved there in
  `S4Canonical`;
* `replayTree_haltingSet`: the same statement as an identity of *sets of configurations*, i.e. the
  halting set of the canonical tree is exactly the cluster-tail event;
* `replayTree_not_halts_of_not_tail` / `replayTree_halts_some`: off the tail event the tree never
  halts, so its answer stream is `none` at every depth — `none` semantics is retained, and no
  almost-sure halting is assumed or asserted.

No probability is used.
-/

set_option autoImplicit false

@[expose] public section

open Finset

namespace LRP
namespace ClusterReplay

open LRP.Reveal LRP.Reveal.Inf

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Encodable E]

/-- **The canonical replay tree halts exactly on `{|K_root| ≥ n}`.**

`hCand` is the combinatorial non-finiteness hypothesis: every finite discovered set with at least
one vertex has an incident edge outside any prescribed finite set of queried edges.  It holds at
the canonical long-range model (`S4Canonical.exists_cand_canonical`); it is exactly what makes the
tree's `none` step mean "the cap has been reached", not "the incident edges ran out". -/
theorem replayTree_halts_iff_clusterCard (lft rgt : E → V) (n : ℕ) (root : V)
    (hCand : ∀ (S : Finset V), S.Nonempty → ∀ Q : Finset E, ∃ e : E, IsCand lft rgt S Q e)
    (u : E → Bool) :
    (∃ k, (replayTree lft rgt n root).step
        (LRP.Tree.transcriptFrom (replayTree lft rgt n root) u [] k) = none) ↔
      (n : ℕ∞) ≤ Inf.clusterCard lft rgt u root := by
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    constructor
    · intro _
      exact zero_le
    · intro _
      refine ⟨0, ?_⟩
      rw [LRP.Tree.transcriptFrom_zero, replayTree_step]
      simp [historyState]
  constructor
  · rintro ⟨k, hk⟩
    have hst := (replayTree_halt_iff_stalled lft rgt n root u k).1 hk
    rcases hst with hbig | hemp
    · exact Inf.encard_le_clusterCard lft rgt n u root hn hbig
    · obtain ⟨e, he⟩ := hCand (Inf.idisc lft rgt n u root k)
        ⟨root, Inf.root_mem_idisc hn k⟩ (Inf.iquer lft rgt n u root k)
      exact absurd hemp (Inf.nextEdge_ne_none he)
  · intro h
    obtain ⟨k, hk⟩ := (Inf.exists_cap_iff lft rgt n u root).2 h
    exact ⟨k, (replayTree_halt_iff_stalled lft rgt n root u k).2 (Or.inl hk)⟩

/-- **The halting set of the canonical tree is the cluster-tail event**, as an identity of sets of
configurations. -/
theorem replayTree_haltingSet (lft rgt : E → V) (n : ℕ) (root : V)
    (hCand : ∀ (S : Finset V), S.Nonempty → ∀ Q : Finset E, ∃ e : E, IsCand lft rgt S Q e) :
    {u : E → Bool | ∃ k, (replayTree lft rgt n root).step
        (LRP.Tree.transcriptFrom (replayTree lft rgt n root) u [] k) = none} =
      {u : E → Bool | (n : ℕ∞) ≤ Inf.clusterCard lft rgt u root} :=
  Set.ext fun u => replayTree_halts_iff_clusterCard lft rgt n root hCand u

/-- **Off the tail event the canonical tree never halts**: every finite answer prefix is present,
so the requirement "no almost-sure halting" is met with no extra hypothesis. -/
theorem replayTree_step_some_of_not_tail (lft rgt : E → V) (n : ℕ) (root : V)
    (hCand : ∀ (S : Finset V), S.Nonempty → ∀ Q : Finset E, ∃ e : E, IsCand lft rgt S Q e)
    {u : E → Bool} (hu : ¬ (n : ℕ∞) ≤ Inf.clusterCard lft rgt u root) (k : ℕ) :
    ∃ e : E, (replayTree lft rgt n root).step
        (LRP.Tree.transcriptFrom (replayTree lft rgt n root) u [] k) = some e := by
  have hne : (replayTree lft rgt n root).step
      (LRP.Tree.transcriptFrom (replayTree lft rgt n root) u [] k) ≠ none :=
    fun h => hu ((replayTree_halts_iff_clusterCard lft rgt n root hCand u).1 ⟨k, h⟩)
  cases hx : (replayTree lft rgt n root).step
      (LRP.Tree.transcriptFrom (replayTree lft rgt n root) u [] k) with
  | none => exact absurd hx hne
  | some e => exact ⟨e, rfl⟩

/-- **On the tail event the tree halts with a witness time.** -/
theorem replayTree_halts_of_tail (lft rgt : E → V) (n : ℕ) (root : V)
    (hCand : ∀ (S : Finset V), S.Nonempty → ∀ Q : Finset E, ∃ e : E, IsCand lft rgt S Q e)
    {u : E → Bool} (hu : (n : ℕ∞) ≤ Inf.clusterCard lft rgt u root) :
    ∃ k, (replayTree lft rgt n root).step
      (LRP.Tree.transcriptFrom (replayTree lft rgt n root) u [] k) = none :=
  (replayTree_halts_iff_clusterCard lft rgt n root hCand u).2 hu

end ClusterReplay
end LRP
