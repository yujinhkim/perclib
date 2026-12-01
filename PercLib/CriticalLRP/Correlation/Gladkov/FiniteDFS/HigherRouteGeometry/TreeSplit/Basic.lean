/-
New work in Ultramath `smx57g043`, member `m5`, direction `d6`.
Production source base `aede80a19b766338aed92a30e2ae13c91edf967c`;
read-only build evidence `b56e2c8f51c01699db9fc84218e96eda518fb256`.
Original formalization; no third-party source code is copied.
-/

module

public import PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.HigherRouteGeometry.SharedY.Basic
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# General two-piece shared-tree certificates

Theorem II.3.1 of arXiv:2508.18808v1, cited by Lemma I.5.10 of
arXiv:2508.18807v1, splits the shared exploration tree into two connected
edge-disjoint subgraphs meeting at one vertex.  This file formalizes that
split for arbitrary retained-terminal sets, not just three terminals on a
path or Y.  The two pieces are connected acyclic subgraphs with exactly one
common vertex; both terminal sets are explicitly nonempty.

Off-revealed-set continuation paths connect the missing terminal to the two
pieces.  We prove exact forcing certificates, occurrence in the native
adaptive finite-tree vdBK event, and its product-Bernoulli upper bound.  This
is still a geometric component: DFS realization, the symmetry factor,
continuation/HK estimates, terminal summation and square assembly are absent.
-/

set_option autoImplicit false

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set

noncomputable section

variable {V : Type*}

/-- All vertices of `A` lie in one open cluster.  This is the set-event form
of the source's `τ(A)`, including coincident vertices and the empty set. -/
def jointConn (A : Set V) : Set (Config V) :=
  {ω | ∀ x ∈ A, ∀ y ∈ A, ω ∈ conn x y}

/-- Joint connection is an increasing event. -/
theorem isUpperSet_jointConn (A : Set V) : IsUpperSet (jointConn A) := by
  intro σ τ hστ hσ x hx y hy
  exact conn_mono hστ (hσ x hx y hy)

/-- A two-piece presentation of a shared tree.  Each piece is a connected
acyclic subgraph of the host, and their vertex intersection is exactly the
split vertex.  One-piece degeneracy is allowed, as in the source. -/
structure SharedTreeSplit (G : SimpleGraph V) (v : V) where
  left : G.Subgraph
  right : G.Subgraph
  left_connected : left.Connected
  right_connected : right.Connected
  left_acyclic : left.coe.IsAcyclic
  right_acyclic : right.coe.IsAcyclic
  left_mem : v ∈ left.verts
  right_mem : v ∈ right.verts
  common_eq : ∀ w, w ∈ left.verts → w ∈ right.verts → w = v

/-- The two pieces of a shared-tree split have disjoint edge sets. -/
theorem SharedTreeSplit.edge_disjoint {G : SimpleGraph V} {v : V}
    (H : SharedTreeSplit G v) : Disjoint H.left.edgeSet H.right.edgeSet := by
  rw [Set.disjoint_left]
  intro e heL heR
  induction e using Sym2.inductionOn with
  | _ u w =>
      have hu : u = v := H.common_eq u
        (H.left.edge_vert (SimpleGraph.Subgraph.mem_edgeSet.mp heL))
        (H.right.edge_vert (SimpleGraph.Subgraph.mem_edgeSet.mp heR))
      have hw : w = v := H.common_eq w
        (H.left.edge_vert (SimpleGraph.Subgraph.mem_edgeSet.mp heL).symm)
        (H.right.edge_vert (SimpleGraph.Subgraph.mem_edgeSet.mp heR).symm)
      have hadj : G.Adj u w := H.left.adj_sub (SimpleGraph.Subgraph.mem_edgeSet.mp heL)
      rw [hu, hw] at hadj
      exact hadj.ne rfl

/-- The union of the two pieces is connected. -/
theorem SharedTreeSplit.union_connected {G : SimpleGraph V} {v : V}
    (H : SharedTreeSplit G v) : (H.left ⊔ H.right).Connected := by
  apply SimpleGraph.Subgraph.connected_sup H.left_connected.preconnected
    H.right_connected.preconnected
  exact ⟨v, by simp [H.left_mem, H.right_mem]⟩

/-- Walks from every vertex of `A` to a common base give one certificate for
joint connection.  All walks must use edges in the same certificate. -/
theorem forcesOn_jointConn_of_walks {G : SimpleGraph V}
    {A : Set V} {z : V} {ω F : Set (Sym2 V)}
    (h : ∀ x ∈ A, ∃ p : G.Walk x z,
      (∀ e ∈ p.edges, e ∈ ω) ∧ (∀ e ∈ p.edges, e ∈ F)) :
    ForcesOn (jointConn A) ω F := by
  intro η hη x hx y hy
  obtain ⟨p, hpω, hpF⟩ := h x hx
  obtain ⟨q, hqω, hqF⟩ := h y hy
  apply mem_conn_of_walk_edges (p.append q.reverse)
  intro e he
  simp only [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse,
    List.mem_append, List.mem_reverse] at he
  rcases he with hep | heq
  · exact (hη e (hpF e hep)).2 (hpω e hep)
  · exact (hη e (hqF e heq)).2 (hqω e heq)

/-- A connected subgraph and a connector to its base vertex force the joint
connection of the missing terminal with every retained terminal in the
subgraph. -/
theorem forcesOn_jointConn_insert_of_subgraph {G : SimpleGraph V}
    {σ I : Set (Sym2 V)} {A : Set V} {v z : V}
    (H : G.Subgraph) (hH : H.Preconnected) (hA : A ⊆ H.verts)
    (hv : v ∈ H.verts) (q : G.Walk z v)
    (hHσ : ∀ e ∈ H.edgeSet, e ∈ σ) (hqσ : ∀ e ∈ q.edges, e ∈ σ)
    (hI : I = H.edgeSet ∪ q.edgeSet) :
    ForcesOn (jointConn (insert z A)) σ I := by
  classical
  refine forcesOn_jointConn_of_walks (G := G) (z := z) ?_
  intro x hx
  rcases hx with rfl | hx
  · exact ⟨.nil, by simp, by simp⟩
  · obtain ⟨p, hp⟩ := (SimpleGraph.Subgraph.preconnected_iff_forall_exists_walk_subgraph H).mp
      hH (hA hx) hv
    refine ⟨p.append q.reverse, ?_, ?_⟩
    · intro e he
      simp only [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse,
        List.mem_append, List.mem_reverse] at he
      rcases he with hep | heq
      · apply hHσ
        apply SimpleGraph.Subgraph.edgeSet_mono hp
        exact SimpleGraph.Walk.mem_edges_toSubgraph p |>.mpr hep
      · exact hqσ e heq
    · intro e he
      simp only [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse,
        List.mem_append, List.mem_reverse] at he
      rw [hI]
      rcases he with hep | heq
      · apply Set.mem_union_left
        apply SimpleGraph.Subgraph.edgeSet_mono hp
        exact SimpleGraph.Walk.mem_edges_toSubgraph p |>.mpr hep
      · exact Set.mem_union_right _ (by simpa using heq)

/-- **General shared-tree split certificates.**  The first connector starts
at the common split vertex and the second attaches anywhere in the right
piece.  The two retained-terminal sets are nonempty, exactly as in the
source's terminal-partition sum. -/
theorem sharedTreeSplit_certificates {G : SimpleGraph V}
    {σ τ S : Set (Sym2 V)} {L R : Set V} {v v₂ z : V}
    (H : SharedTreeSplit G v) (_hL0 : L.Nonempty) (_hR0 : R.Nonempty)
    (hL : L ⊆ H.left.verts) (hR : R ⊆ H.right.verts)
    (q₁ : G.Walk z v) (q₂ : G.Walk z v₂) (hv₂ : v₂ ∈ H.right.verts)
    (hLσ : ∀ e ∈ H.left.edgeSet, e ∈ σ)
    (hRτ : ∀ e ∈ H.right.edgeSet, e ∈ τ)
    (hq₁σ : ∀ e ∈ q₁.edges, e ∈ σ) (hq₂τ : ∀ e ∈ q₂.edges, e ∈ τ)
    (hq₁ : ∀ e ∈ q₁.edges, e ∉ S) (hq₂ : ∀ e ∈ q₂.edges, e ∉ S) :
    ∃ I J : Set (Sym2 V),
      ForcesOn (jointConn (insert z L)) σ I ∧
      ForcesOn (jointConn (insert z R)) τ J ∧ I ∩ J ⊆ Sᶜ := by
  classical
  let I := H.left.edgeSet ∪ q₁.edgeSet
  let J := H.right.edgeSet ∪ q₂.edgeSet
  have hI : I = H.left.edgeSet ∪ q₁.edgeSet := rfl
  have hJ : J = H.right.edgeSet ∪ q₂.edgeSet := rfl
  refine ⟨I, J, forcesOn_jointConn_insert_of_subgraph H.left
    H.left_connected.preconnected hL H.left_mem q₁ hLσ hq₁σ hI,
    forcesOn_jointConn_insert_of_subgraph H.right H.right_connected.preconnected
      hR hv₂ q₂ hRτ hq₂τ hJ, ?_⟩
  intro e he
  have heI : e ∈ H.left.edgeSet ∨ e ∈ q₁.edges := by simpa [I] using he.1
  have heJ : e ∈ H.right.edgeSet ∨ e ∈ q₂.edges := by simpa [J] using he.2
  change e ∉ S
  rcases heI with heL | heq₁
  · rcases heJ with heR | heq₂
    · exact ((Set.disjoint_left.mp H.edge_disjoint) heL heR).elim
    · exact hq₂ e heq₂
  · exact hq₁ e heq₁

/-- Actual split-tree and off-revealed-set connector data give membership in
the literal adaptive finite-tree vdBK event. -/
theorem mem_sharedTreeSplit_vdbk_of_connectors {G : SimpleGraph V}
    (T : PercLib.GladkovAmalgam.FiniteTree (Sym2 V))
    {ν : Set (Sym2 V × Bool)} {L R : Set V} {v v₂ z : V}
    (H : SharedTreeSplit G v) (_hL0 : L.Nonempty) (_hR0 : R.Nonempty)
    (hL : L ⊆ H.left.verts) (hR : R ⊆ H.right.verts)
    (q₁ : G.Walk z v) (q₂ : G.Walk z v₂) (hv₂ : v₂ ∈ H.right.verts)
    (hLσ : ∀ e ∈ H.left.edgeSet, e ∈ PercLib.GladkovAmalgam.copy false ν)
    (hRτ : ∀ e ∈ H.right.edgeSet,
      e ∈ PercLib.GladkovAmalgam.FiniteTree.evalFirst T ν)
    (hq₁σ : ∀ e ∈ q₁.edges, e ∈ PercLib.GladkovAmalgam.copy false ν)
    (hq₂τ : ∀ e ∈ q₂.edges,
      e ∈ PercLib.GladkovAmalgam.FiniteTree.evalFirst T ν)
    (hq₁ : ∀ e ∈ q₁.edges,
      e ∉ PercLib.GladkovAmalgam.FiniteTree.evalSet T ν)
    (hq₂ : ∀ e ∈ q₂.edges,
      e ∉ PercLib.GladkovAmalgam.FiniteTree.evalSet T ν) :
    ν ∈ PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T
      (jointConn (insert z L)) (jointConn (insert z R)) := by
  exact sharedTreeSplit_certificates H _hL0 _hR0 hL hR q₁ q₂ hv₂
    hLσ hRτ hq₁σ hq₂τ hq₁ hq₂

/-- The exact finite-tree vdBK valuation of a general terminal split. -/
theorem jointConn_vdbk_le [Finite (Sym2 V)]
    (T : PercLib.GladkovAmalgam.FiniteTree (Sym2 V))
    (hT : PercLib.GladkovAmalgam.FiniteTree.WellFormed T)
    (q : Sym2 V → unitInterval) (L R : Set V) (z : V) :
    prodBernoulli (PercLib.GladkovAmalgam.twoProfile q)
        (PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T
          (jointConn (insert z L)) (jointConn (insert z R))) ≤
      prodBernoulli q (jointConn (insert z L)) *
        prodBernoulli q (jointConn (insert z R)) :=
  PercLib.GladkovAmalgam.FiniteTree.prodBernoulli_finiteTree_vdbk T hT q
    (isUpperSet_jointConn _) (isUpperSet_jointConn _)

/-- A degree-four retained star is split into two nontrivial trees.  The
separate vertex `6` supplies nonempty off-`S` continuations, while `S`
contains every shared-tree edge. -/
example : True := by
  let G := SimpleGraph.starGraph (0 : Fin 7)
  let left : G.Subgraph := (⊤ : G.Subgraph).induce {0, 1, 2}
  let right : G.Subgraph := (⊤ : G.Subgraph).induce {0, 3, 4}
  have hconn (s : Set (Fin 7)) (hs : 0 ∈ s) :
      ((⊤ : G.Subgraph).induce s).Connected := by
    rw [← SimpleGraph.connected_induce_iff]
    apply SimpleGraph.Connected.of_isUniversal (v := ⟨0, hs⟩)
    intro w h0w
    change (SimpleGraph.starGraph (0 : Fin 7)).Adj 0 w.val
    apply SimpleGraph.starGraph_center_adj
    intro h0
    apply h0w
    exact Subtype.ext h0
  have hacyc (s : Set (Fin 7)) :
      (((⊤ : G.Subgraph).induce s).coe).IsAcyclic := by
    rw [← G.induce_eq_coe_induce_top]
    exact (SimpleGraph.isAcyclic_starGraph 0).induce s
  let H : SharedTreeSplit G 0 :=
    { left := left
      right := right
      left_connected := hconn {0, 1, 2} (by simp)
      right_connected := hconn {0, 3, 4} (by simp)
      left_acyclic := hacyc {0, 1, 2}
      right_acyclic := hacyc {0, 3, 4}
      left_mem := by simp [left]
      right_mem := by simp [right]
      common_eq := by
        intro w hwL hwR
        have hwL' : w = 0 ∨ w = 1 ∨ w = 2 := by simpa [left] using hwL
        have hwR' : w = 0 ∨ w = 3 ∨ w = 4 := by simpa [right] using hwR
        rcases hwL' with rfl | rfl | rfl
        · rfl
        · simp at hwR'
        · simp at hwR' }
  let L : Set (Fin 7) := {1, 2}
  let R : Set (Fin 7) := {3, 4}
  have hL : L ⊆ H.left.verts := by
    intro x hx
    have hx' : x = 1 ∨ x = 2 := by simpa [L] using hx
    rcases hx' with rfl | rfl <;> simp [H, left]
  have hR : R ⊆ H.right.verts := by
    intro x hx
    have hx' : x = 3 ∨ x = 4 := by simpa [R] using hx
    rcases hx' with rfl | rfl <;> simp [H, right]
  let q : G.Walk 6 0 := .cons (SimpleGraph.starGraph_center_adj' (by decide)) .nil
  let S : Set (Sym2 (Fin 7)) := H.left.edgeSet ∪ H.right.edgeSet
  have hq : ∀ e ∈ q.edges, e ∉ S := by
    intro e he
    have heq : e = s(6, 0) := by simpa [q] using he
    subst e
    simp [S, H, left, right, SimpleGraph.Subgraph.mem_edgeSet, G]
  have h := sharedTreeSplit_certificates
    (σ := (Set.univ : Config (Fin 7))) (τ := (Set.univ : Config (Fin 7)))
    (S := S) (L := L) (R := R) H ⟨1, by simp [L]⟩ ⟨3, by simp [R]⟩
    hL hR q q (by simp [H, right]) (fun _ _ => Set.mem_univ _)
    (fun _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _)
    (fun _ _ => Set.mem_univ _) hq hq
  rcases h with ⟨I, J, hI, hJ, hIJ⟩
  trivial


end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.isUpperSet_jointConn
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.SharedTreeSplit.edge_disjoint
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.SharedTreeSplit.union_connected
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.forcesOn_jointConn_of_walks
#print axioms
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.forcesOn_jointConn_insert_of_subgraph
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.sharedTreeSplit_certificates
#print axioms
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.mem_sharedTreeSplit_vdbk_of_connectors
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.jointConn_vdbk_le
