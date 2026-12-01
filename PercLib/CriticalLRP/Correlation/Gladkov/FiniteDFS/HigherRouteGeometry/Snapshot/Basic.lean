/-
New work in Ultramath `smx58k2i8`, member `m2`, direction `d6`.
Production source base `371f2ac671d4397ff3dc6f47be97d824a3a6fe57`.
Original formalization; no third-party source code is copied.
-/

module

public import PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.HigherRouteGeometry.Snapshot.Defs
public import PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.HigherRouteGeometry.TreeSplit.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Realization of a higher-DFS snapshot

This module proves the deterministic first-stage component of the shared-tree
argument in Theorem II.3.1 of arXiv:2508.18808v1.  It is not a proof of the
higher Gladkov inequality or of Lemma I.5.10: terminal splitting,
continuation/HK valuation, terminal sums and square assembly are not asserted.
-/

set_option autoImplicit false

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set

noncomputable section

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The initial state has the trivial revealed walk to its root. -/
theorem snapshotValid_initial (G : SimpleGraph V) (root : V) (ω : Config V) :
    SnapshotValid G ω root (initial G root ∅) := by
  refine ⟨routeValid_initial G root ∅ ω, ?_⟩
  intro v hv
  have hvr : v = root := by simpa [initial] using hv
  subst v
  exact ⟨.nil, by simp⟩

/-- One concrete DFS transition preserves the revealed discovery-walk
invariant.  On an open discovery, the new vertex inherits its parent's walk
followed by the newly revealed edge. -/
theorem snapshotValid_step (G : SimpleGraph V) (ω : Config V)
    (root : V) (st : State V) (hS : SnapshotValid G ω root st)
    (hh : ¬st.halted) (hs : st.stack ≠ []) :
    SnapshotValid G ω root (step G ω ∅ st) := by
  classical
  refine ⟨routeValid_step G ω ∅ root st hS.routeValid hh hs, ?_⟩
  obtain ⟨fr, rest, hstack⟩ := List.exists_cons_of_ne_nil hs
  obtain ⟨v, remaining⟩ := fr
  unfold step
  simp only [hh, ↓reduceIte, hstack]
  cases remaining with
  | nil => simpa using hS.revealed_walk
  | cons w ws =>
      by_cases he : s(v, w) ∈ st.revealed
      · simpa [he] using hS.revealed_walk
      · by_cases hnew : s(v, w) ∈ ω ∧ w ∉ st.visited
        · simp only [he, ↓reduceIte]
          rw [ite_eq_left hnew]
          intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with hx | hx
          · subst x
            have hG : G.Adj v w :=
              hS.routeValid.valid.remaining_neighbours ⟨v, w :: ws⟩ (by simp [hstack])
                w (by simp)
            have hv : v ∈ st.visited :=
              hS.routeValid.valid.stack_mem ⟨v, w :: ws⟩ (by simp [hstack])
            obtain ⟨p, hp⟩ := hS.revealed_walk v hv
            refine ⟨p.append hG.toWalk, ?_⟩
            intro f hf
            simp only [SimpleGraph.Walk.edges_append, List.mem_append] at hf
            rcases hf with hf | hf
            · have hpf := hp f hf
              exact ⟨hpf.1, Finset.mem_insert_of_mem hpf.2⟩
            · have hfw : f = s(v, w) := by simpa using hf
              subst f
              exact ⟨hnew.1, Finset.mem_insert_self _ _⟩
          · obtain ⟨p, hp⟩ := hS.revealed_walk x hx
            refine ⟨p, ?_⟩
            intro f hf
            have hpf := hp f hf
            exact ⟨hpf.1, Finset.mem_insert_of_mem hpf.2⟩
        · simp only [he, hnew, ↓reduceIte]
          intro x hx
          obtain ⟨p, hp⟩ := hS.revealed_walk x hx
          refine ⟨p, ?_⟩
          intro f hf
          have hpf := hp f hf
          exact ⟨hpf.1, Finset.mem_insert_of_mem hpf.2⟩

/-- Every bounded prefix of the stopped higher DFS preserves the snapshot
invariants. -/
theorem snapshotValid_higherRun (G : SimpleGraph V) (ω : Config V)
    (A : Finset V) (missing root : V) (fuel : ℕ) :
    ∀ st : State V, SnapshotValid G ω root st →
      SnapshotValid G ω root (higherRun G ω A missing fuel st) := by
  induction fuel with
  | zero => intro st hS; exact hS
  | succ fuel ih =>
      intro st hS
      rw [higherRun]
      by_cases ht : retainedFound A missing st ∨ st.halted ∨ st.stack = []
      · simpa [ht] using hS
      · simp only [ht, ↓reduceIte]
        push Not at ht
        exact ih _ (snapshotValid_step G ω root st hS ht.2.1 ht.2.2)

/-- The completed multi-terminal stopped DFS satisfies every snapshot
invariant. -/
theorem snapshotValid_higherDfs (G : SimpleGraph V) (root : V)
    (A : Finset V) (missing : V) (ω : Config V) :
    SnapshotValid G ω root (higherDfs G root A missing ω) := by
  exact snapshotValid_higherRun G ω A missing root _ _
    (snapshotValid_initial G root ω)

/-- The original work bound also suffices for the multi-terminal stopping
rule: at the final state either all retained terminals have been found, the
native DFS has halted, or its stack is empty. -/
theorem higherRun_terminal_of_work_lt (G : SimpleGraph V) (ω : Config V)
    (A : Finset V) (missing : V) (fuel : ℕ) :
    ∀ st : State V, work st < fuel →
      retainedFound A missing (higherRun G ω A missing fuel st) ∨
        (higherRun G ω A missing fuel st).halted ∨
        (higherRun G ω A missing fuel st).stack = [] := by
  induction fuel with
  | zero => intro st h; simp at h
  | succ fuel ih =>
      intro st h
      rw [higherRun]
      by_cases ht : retainedFound A missing st ∨ st.halted ∨ st.stack = []
      · simp [ht]
      · simp only [ht, ↓reduceIte]
        push Not at ht
        exact ih _ ((work_step_lt G ω ∅ st ht.2.1 ht.2.2).trans_le
          (Nat.le_of_lt_succ h))

/-- Terminal disjunction for the actual stopped higher DFS. -/
theorem higherDfs_terminal (G : SimpleGraph V) (root : V)
    (A : Finset V) (missing : V) (ω : Config V) :
    retainedFound A missing (higherDfs G root A missing ω) ∨
      (higherDfs G root A missing ω).halted ∨
      (higherDfs G root A missing ω).stack = [] := by
  exact higherRun_terminal_of_work_lt G ω A missing _ _ (Nat.lt_succ_self _)

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set

noncomputable section

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A revealed discovery walk lies in the discovered subgraph. -/
theorem reachable_discoverySubgraph_of_walk {G : SimpleGraph V} {ω : Config V}
    {root v : V} {st : State V} (hV : Valid G ω root ∅ st)
    (p : G.Walk root v)
    (hp : ∀ e ∈ p.edges, e ∈ ω ∧ e ∈ st.revealed) :
    ∀ hv : v ∈ st.visited,
      (discoverySubgraph G ω root st hV).coe.Reachable
        ⟨root, hV.root_mem⟩ ⟨v, hv⟩ := by
  intro hv
  have hpvis : ∀ w ∈ p.support, w ∈ st.visited := by
    intro w hw
    rw [SimpleGraph.Walk.mem_support_iff_exists_mem_edges] at hw
    rcases hw with rfl | ⟨e, he, hwe⟩
    · exact hv
    · induction e using Sym2.inductionOn with
      | _ x y =>
          have he' := hp s(x, y) he
          have hxy := hV.open_revealed x y he'.2 he'.1
          simp only [Sym2.mem_iff] at hwe
          rcases hwe with rfl | rfl
          · exact hxy.1
          · exact hxy.2
  let D := discoverySubgraph G ω root st hV
  have hle : p.toSubgraph ≤ D := by
    refine ⟨?_, ?_⟩
    · intro w hw
      exact hpvis w (p.mem_verts_toSubgraph.mp hw)
    · intro x y hxy
      have he := hp s(x, y) (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp hxy)
      exact ⟨p.toSubgraph.adj_sub hxy, he.1, he.2⟩
  have hr : p.toSubgraph.coe.Reachable
      ⟨root, p.start_mem_verts_toSubgraph⟩ ⟨v, p.end_mem_verts_toSubgraph⟩ :=
    ⟨p.mapToSubgraph⟩
  have hr' := hr.map (SimpleGraph.Subgraph.inclusion hle)
  exact hr'

/-- The discovered subgraph of a valid snapshot is connected: every visited
vertex is reachable from the root along revealed open edges. -/
theorem discoverySubgraph_connected {G : SimpleGraph V} {ω : Config V}
    {root : V} {st : State V} (hS : SnapshotValid G ω root st) :
    (discoverySubgraph G ω root st hS.routeValid.valid).coe.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨root, hS.routeValid.valid.root_mem⟩, ?_⟩
  rintro ⟨v, hv⟩
  obtain ⟨p, hp⟩ := hS.revealed_walk v hv
  exact reachable_discoverySubgraph_of_walk hS.routeValid.valid p hp hv

/-- **Shared explored tree.**  Every multi-terminal stopped DFS snapshot has a
spanning tree on exactly its visited vertices.  Every edge of this tree is an
open host edge revealed in the first stage. -/
theorem exists_snapshot_tree {G : SimpleGraph V} {ω : Config V}
    {root : V} {st : State V} (hS : SnapshotValid G ω root st) :
    ∃ T : SimpleGraph st.visited, T.IsTree ∧
      ∀ u v : st.visited, T.Adj u v →
        G.Adj u.val v.val ∧ s(u.val, v.val) ∈ ω ∧ s(u.val, v.val) ∈ st.revealed := by
  obtain ⟨T, hTle, hT⟩ := (discoverySubgraph_connected hS).exists_isTree_le
  refine ⟨T, hT, ?_⟩
  intro u v huv
  exact hTle huv

/-- The two actual continuation connections give two first-hit connectors to
the active DFS path.  All their edges are absent from the first-stage revealed
set; the second configuration need only agree with the explored configuration
on revealed open edges. -/
theorem exists_higherDfs_connectors {G : SimpleGraph V} {σ τ : Config V}
    {root missing : V} {A : Finset V}
    (hσ : σ ⊆ G.edgeSet) (hτ : τ ⊆ G.edgeSet)
    (hroute : σ ∈ higherRouteAt G root A missing)
    (hagree : ∀ e ∈ (higherDfs G root A missing σ).revealed, e ∈ τ → e ∈ σ)
    (hconnσ : (openGraph σ).Reachable missing root)
    (hconnτ : (openGraph τ).Reachable missing root) :
    ∃ v₁, ∃ q₁ : G.Walk missing v₁, ∃ v₂, ∃ q₂ : G.Walk missing v₂,
      v₁ ∈ pathVertices (higherDfs G root A missing σ) ∧
      v₂ ∈ pathVertices (higherDfs G root A missing σ) ∧
      (∀ e ∈ q₁.edges, e ∈ σ) ∧
      (∀ e ∈ q₁.edges, e ∉ (higherDfs G root A missing σ).revealed) ∧
      (∀ e ∈ q₂.edges, e ∈ τ) ∧
      (∀ e ∈ q₂.edges, e ∉ (higherDfs G root A missing σ).revealed) := by
  let st := higherDfs G root A missing σ
  have hS := snapshotValid_higherDfs G root A missing σ
  have hmissing : missing ∉ st.visited := hroute.2.2
  obtain ⟨v₁, q₁, hv₁, hq₁σ, hq₁⟩ := exists_offS_connector hS.routeValid
    (fun _ _ hopen => hopen) hσ hmissing hconnσ
  obtain ⟨v₂, q₂, hv₂, hq₂τ, hq₂⟩ := exists_offS_connector hS.routeValid
    hagree hτ hmissing hconnτ
  exact ⟨v₁, q₁, v₂, q₂, hv₁, hv₂, hq₁σ, hq₁, hq₂τ, hq₂⟩

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set

noncomputable section

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **First-hit connector with a unique explored vertex.**  This strengthens
`exists_offS_connector` by recording the source's second geometric property:
the constructed continuation meets the visited set only at its attachment. -/
theorem exists_offS_connector_unique_visit {G : SimpleGraph V} {ω : Config V}
    {root : V} {st : State V} (hR : RouteValid G ω root ∅ st)
    {ξ : Config V} (hξ : ∀ e ∈ st.revealed, e ∈ ξ → e ∈ ω)
    (hhost : ξ ⊆ G.edgeSet) {z : V} (hz : z ∉ st.visited)
    (hconn : (openGraph ξ).Reachable z root) :
    ∃ v, ∃ q : G.Walk z v, v ∈ pathVertices st ∧
      (∀ e ∈ q.edges, e ∈ ξ) ∧ (∀ e ∈ q.edges, e ∉ st.revealed) ∧
      ∀ w ∈ q.support, w ∈ st.visited → w = v := by
  obtain ⟨p⟩ := hconn
  induction p with
  | nil => exact (hz hR.valid.root_mem).elim
  | cons hadj p ih =>
      rename_i u v w
      have hopen : s(u, v) ∈ ξ := (openGraph_adj_iff ξ u v).1 hadj |>.1
      have hG : G.Adj u v :=
        (SimpleGraph.mem_edgeSet G).1 (hhost ((openGraph_adj_iff ξ u v).1 hadj).1)
      have hnotrev : s(u, v) ∉ st.revealed := by
        intro hrev
        exact hz (hR.valid.open_revealed u v hrev (hξ _ hrev hopen)).1
      by_cases hv : v ∈ st.visited
      · rcases hR.valid.active_cover v hv with hc | ⟨fr, hfr, hvert⟩
        · have hrev := hR.valid.completed_scanned v hc u (mem_neighbours.2 hG.symm)
          exact (hnotrev (by simpa [Sym2.eq_swap] using hrev)).elim
        · refine ⟨v, hG.toWalk, mem_pathVertices.2 ⟨fr, hfr, hvert⟩, ?_, ?_, ?_⟩
          · intro e he
            have heq : e = s(u, v) := by simpa using he
            subst e
            exact hopen
          · intro e he
            have heq : e = s(u, v) := by simpa using he
            subst e
            exact hnotrev
          · intro x hx hxvis
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact (hz hxvis).elim
            · rfl
      · obtain ⟨x, q, hx, hopenq, hoffq, hunique⟩ := ih hR hv
        refine ⟨x, .cons hG q, hx, ?_, ?_, ?_⟩
        · intro e he
          simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
          rcases he with rfl | he
          · exact hopen
          · exact hopenq e he
        · intro e he
          simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
          rcases he with rfl | he
          · exact hnotrev
          · exact hoffq e he
        · intro y hy hyvis
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact (hz hyvis).elim
          · exact hunique y hy hyvis

/-- The stopped higher-DFS route and the two genuine joint connection events
give a shared explored tree and two complement-`S` continuation connectors.
Each connector meets the tree's vertex set only at its attachment. -/
theorem exists_snapshot_tree_and_unique_connectors {G : SimpleGraph V} {σ τ : Config V}
    {root missing : V} {A : Finset V}
    (hσ : σ ⊆ G.edgeSet) (hτ : τ ⊆ G.edgeSet)
    (hroute : σ ∈ higherRouteAt G root A missing) (hrootA : root ∈ A)
    (hAσ : σ ∈ jointConn A) (hAτ : τ ∈ jointConn A)
    (hagree : ∀ e ∈ (higherDfs G root A missing σ).revealed, e ∈ τ → e ∈ σ) :
    ∃ T : SimpleGraph (higherDfs G root A missing σ).visited, T.IsTree ∧
      (∀ u v : (higherDfs G root A missing σ).visited, T.Adj u v →
        G.Adj u.val v.val ∧ s(u.val, v.val) ∈ σ ∧
          s(u.val, v.val) ∈ (higherDfs G root A missing σ).revealed) ∧
      (∀ x ∈ A.erase missing, x ∈ (higherDfs G root A missing σ).visited) ∧
      ∃ v₁, ∃ q₁ : G.Walk missing v₁, ∃ v₂, ∃ q₂ : G.Walk missing v₂,
        v₁ ∈ pathVertices (higherDfs G root A missing σ) ∧
        v₂ ∈ pathVertices (higherDfs G root A missing σ) ∧
        (∀ e ∈ q₁.edges, e ∈ σ) ∧
        (∀ e ∈ q₁.edges, e ∉ (higherDfs G root A missing σ).revealed) ∧
        (∀ w ∈ q₁.support, w ∈ (higherDfs G root A missing σ).visited → w = v₁) ∧
        (∀ e ∈ q₂.edges, e ∈ τ) ∧
        (∀ e ∈ q₂.edges, e ∉ (higherDfs G root A missing σ).revealed) ∧
        (∀ w ∈ q₂.support, w ∈ (higherDfs G root A missing σ).visited → w = v₂) := by
  let st := higherDfs G root A missing σ
  have hS := snapshotValid_higherDfs G root A missing σ
  obtain ⟨T, hT, hedge⟩ := exists_snapshot_tree hS
  have hmissingA : missing ∈ A := (Finset.mem_erase.1 hroute.1).2
  have hconnσ : (openGraph σ).Reachable missing root := by
    exact (hAσ root hrootA missing hmissingA).symm
  have hconnτ : (openGraph τ).Reachable missing root := by
    exact (hAτ root hrootA missing hmissingA).symm
  have hmissing : missing ∉ st.visited := hroute.2.2
  obtain ⟨v₁, q₁, hv₁, hq₁σ, hq₁, hu₁⟩ := exists_offS_connector_unique_visit
    hS.routeValid (fun _ _ hopen => hopen) hσ hmissing hconnσ
  obtain ⟨v₂, q₂, hv₂, hq₂τ, hq₂, hu₂⟩ := exists_offS_connector_unique_visit
    hS.routeValid hagree hτ hmissing hconnτ
  exact ⟨T, hT, hedge, hroute.2.1, v₁, q₁, v₂, q₂, hv₁, hv₂, hq₁σ, hq₁,
    hu₁, hq₂τ, hq₂, hu₂⟩

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set

noncomputable section

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The native target set is empty, so the higher stopping rule never halts
through the old first-target mechanism. -/
theorem higherDfs_not_halted (G : SimpleGraph V) (root : V)
    (A : Finset V) (missing : V) (ω : Config V) :
    ¬(higherDfs G root A missing ω).halted := by
  intro hh
  have hV := (snapshotValid_higherDfs G root A missing ω).routeValid.valid
  obtain ⟨t, ht⟩ := hV.halted_iff.1 hh
  have htA := (hV.hit_valid t ht).2
  simp at htA

/-- On a genuinely joint-connected, host-supported configuration, the stopped
run discovers every terminal other than the selected missing one.  If the stack
is exhausted first, the usual component-exhaustion theorem supplies the same
conclusion. -/
theorem retainedFound_higherDfs_of_jointConn {G : SimpleGraph V} {σ : Config V}
    {root missing : V} {A : Finset V}
    (hσ : σ ⊆ G.edgeSet) (hrootA : root ∈ A) (hAσ : σ ∈ jointConn A) :
    retainedFound A missing (higherDfs G root A missing σ) := by
  let st := higherDfs G root A missing σ
  have hS := snapshotValid_higherDfs G root A missing σ
  rcases higherDfs_terminal G root A missing σ with hf | hh | hs
  · exact hf
  · exact (higherDfs_not_halted G root A missing σ hh).elim
  · intro x hx
    apply visited_of_reachable_of_stack_empty G σ ∅ root x st hS.routeValid.valid hs hσ
    exact hAσ root hrootA x (Finset.mem_of_mem_erase hx)

/-- On an actual joint connection event, the source route indexed by `missing`
has exactly the expected characterization: all other terminals are discovered
automatically, while `missing` must remain unexplored. -/
theorem mem_higherRouteAt_iff_of_jointConn {G : SimpleGraph V} {σ : Config V}
    {root missing : V} {A : Finset V}
    (hσ : σ ⊆ G.edgeSet) (hrootA : root ∈ A)
    (hAσ : σ ∈ jointConn A) :
    σ ∈ higherRouteAt G root A missing ↔
      missing ∈ A.erase root ∧ missing ∉ (higherDfs G root A missing σ).visited := by
  constructor
  · intro h
    exact ⟨h.1, h.2.2⟩
  · rintro ⟨hmissing, hunvisited⟩
    exact ⟨hmissing, retainedFound_higherDfs_of_jointConn hσ hrootA hAσ,
      hunvisited⟩

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.snapshotValid_higherDfs
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.higherDfs_terminal
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.exists_snapshot_tree
#print axioms
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.exists_offS_connector_unique_visit
#print axioms
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.exists_snapshot_tree_and_unique_connectors
#print axioms
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.retainedFound_higherDfs_of_jointConn
#print axioms
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.mem_higherRouteAt_iff_of_jointConn
