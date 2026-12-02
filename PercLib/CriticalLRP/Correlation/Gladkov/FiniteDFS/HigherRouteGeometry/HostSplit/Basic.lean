/-
New work in Ultramath `smx5gfhw9`, member `m2`, direction `d7`.
Production base `47cd9133991790fc2abc16eb7d473111006d9bca`.
Original formalization; no third-party source code is copied.
-/

module

public import PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.HigherRouteGeometry.Snapshot.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Host shared-tree splits from a discovered tree

This module constructs the deterministic split used in Theorem II.3.1 of
arXiv:2508.18808v1. The terminal partition is computed by the construction;
it is not an input.
-/

set_option autoImplicit false

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set

noncomputable section

variable {V : Type*}

/-- The subgraph supported on one connected component of a spanning subforest. -/
def componentSubgraph {F T : SimpleGraph V} (hFT : F ≤ T)
    (C : F.ConnectedComponent) : T.Subgraph where
  verts := C.supp
  Adj u v := F.Adj u v ∧ u ∈ C.supp ∧ v ∈ C.supp
  adj_sub h := hFT h.1
  edge_vert h := h.2.1
  symm := ⟨by
    intro u v h
    exact ⟨h.1.symm, h.2.2, h.2.1⟩⟩

/-- A connected-component subgraph is connected, also as a subgraph of any
supergraph of the forest. -/
theorem componentSubgraph_connected {F T : SimpleGraph V} (hFT : F ≤ T)
    (C : F.ConnectedComponent) : (componentSubgraph hFT C).Connected := by
  rw [SimpleGraph.Subgraph.connected_iff', SimpleGraph.connected_iff]
  refine ⟨?_, ?_⟩
  · intro u v
    let f : C.toSimpleGraph →g (componentSubgraph hFT C).coe :=
      { toFun := fun x => ⟨x.val, x.prop⟩
        map_rel' := by
          intro a b hab
          exact ⟨hab, a.prop, b.prop⟩ }
    exact (C.reachable_toSimpleGraph u.prop v.prop).map f
  · exact ⟨⟨C.out, C.out_eq⟩⟩

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set

noncomputable section

variable {V : Type*}

/-- Deleting one edge from a connected graph leaves every vertex on one of the
two specified sides whenever the deleted edge separates those sides. -/
theorem reachable_root_or_last_of_deleteEdge {T : SimpleGraph V}
    (hconn : T.Connected) (root last split u : V)
    (hroot : (T.deleteEdges {s(split, u)}).Reachable root split)
    (hlast : (T.deleteEdges {s(split, u)}).Reachable last u)
    (hcut : ¬(T.deleteEdges {s(split, u)}).Reachable split u) (x : V) :
    (T.deleteEdges {s(split, u)}).Reachable root x ∨
      (T.deleteEdges {s(split, u)}).Reachable last x := by
  classical
  by_cases hrx : (T.deleteEdges {s(split, u)}).Reachable root x
  · exact Or.inl hrx
  · apply Or.inr
    by_contra hlx
    let w : T.Path root x := (hconn.preconnected root x).some.toPath
    have he : s(split, u) ∈ (w : T.Walk root x).edges :=
      (w : T.Walk root x).mem_edges_of_not_reachable_deleteEdges hrx
    have hu : u ∈ (w : T.Walk root x).support :=
      (w : T.Walk root x).snd_mem_support_of_mem_edges he
    have hru : ¬(T.deleteEdges {s(split, u)}).Reachable root u := by
      intro h
      exact hcut (hroot.symm.trans h)
    have hxu : ¬(T.deleteEdges {s(split, u)}).Reachable x u := by
      intro h
      exact hlx (hlast.trans h.symm)
    exact w.isPath.isTrail.notMem_support_of_not_reachable hru hxu hu

/-- The first edge of a nonempty path can be deleted without disconnecting its
second vertex from its final vertex. -/
theorem reachable_snd_end_delete_first {T : SimpleGraph V} {split last : V}
    (q : T.Walk split last) (hq : ¬q.Nil) (hpath : q.IsPath) :
    (T.deleteEdges {s(split, q.snd)}).Reachable q.snd last := by
  cases q with
  | nil => exact (hq SimpleGraph.Walk.Nil.nil).elim
  | @cons a b c hadj r =>
      apply SimpleGraph.reachable_deleteEdges_iff_exists_walk.mpr
      rw [SimpleGraph.Walk.snd_cons]
      refine ⟨r, ?_⟩
      exact (List.nodup_cons.mp hpath.isTrail.edges_nodup).1


/-- A non-last split point on a tree path determines two actual shared-tree
splits. The second attachment selects the orientation. -/
theorem exists_sharedTreeSplit_of_isTree_path_ne {T : SimpleGraph V}
    (hT : T.IsTree) {root last split q₂ : V} (p : T.Walk root last)
    (hp : p.IsPath) (hsplit : split ∈ p.support) (hne : split ≠ last) :
    ∃ H : SharedTreeSplit T split, q₂ ∈ H.right.verts ∧
      ((root ∈ H.left.verts ∧ last ∈ H.right.verts) ∨
        (last ∈ H.left.verts ∧ root ∈ H.right.verts)) ∧
      ∀ x, x ∈ H.left.verts ∨ x ∈ H.right.verts := by
  classical
  let q := p.dropUntil split hsplit
  have hq : ¬q.Nil := SimpleGraph.Walk.not_nil_of_ne hne
  have hqpath : q.IsPath := hp.dropUntil hsplit
  let F := T.deleteEdges {s(split, q.snd)}
  have hFT : F ≤ T := SimpleGraph.deleteEdges_le _
  have hcut : ¬F.Reachable split q.snd :=
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic) (q.adj_snd hq)
  have hroot : F.Reachable root split := by
    apply SimpleGraph.reachable_deleteEdges_iff_exists_walk.mpr
    refine ⟨p.takeUntil split hsplit, ?_⟩
    have heq : s(split, q.snd) ∈ q.edges := q.mk_start_snd_mem_edges hq
    have hd := hp.isTrail.disjoint_edges_takeUntil_dropUntil hsplit
    exact fun he => (List.disjoint_left.mp hd he heq)
  have hlast : F.Reachable last q.snd :=
    (reachable_snd_end_delete_first q hq hqpath).symm
  have hrl : ¬F.Reachable root last := by
    intro h
    exact hcut (hroot.symm.trans (h.trans hlast))
  let R : F.ConnectedComponent := F.connectedComponentMk root
  let C : F.ConnectedComponent := F.connectedComponentMk last
  have hmem (x : V) : x ∈ R.supp ∨ x ∈ C.supp := by
    rcases reachable_root_or_last_of_deleteEdge hT.connected root last split q.snd
      hroot hlast hcut x with h | h
    · exact Or.inl (SimpleGraph.ConnectedComponent.eq.mpr h.symm)
    · exact Or.inr (SimpleGraph.ConnectedComponent.eq.mpr h.symm)
  have hdisj (x : V) (hxR : x ∈ R.supp) (hxC : x ∈ C.supp) : False := by
    apply hrl
    have hxroot : F.Reachable x root := SimpleGraph.ConnectedComponent.exact hxR
    have hxlast : F.Reachable x last := SimpleGraph.ConnectedComponent.exact hxC
    exact hxroot.symm.trans hxlast
  have hrootR : root ∈ R.supp := rfl
  have hlastC : last ∈ C.supp := rfl
  have huC : q.snd ∈ C.supp := SimpleGraph.ConnectedComponent.eq.mpr hlast.symm
  have hsplitR : split ∈ R.supp := SimpleGraph.ConnectedComponent.eq.mpr hroot.symm
  have hsplitC : split ∉ C.supp := fun h => hdisj split hsplitR h
  let B : T.Subgraph := componentSubgraph hFT R
  let D : T.Subgraph := componentSubgraph hFT C
  let E : T.Subgraph := T.subgraphOfAdj (q.adj_snd hq)
  have hB : B.Connected := componentSubgraph_connected hFT R
  have hD : D.Connected := componentSubgraph_connected hFT C
  have hDE : (D ⊔ E).Connected := by
    apply SimpleGraph.Subgraph.connected_sup hD.preconnected
      (SimpleGraph.Subgraph.subgraphOfAdj_connected (q.adj_snd hq)).preconnected
    exact ⟨q.snd, huC, by simp⟩
  have hDEsplit : split ∈ (D ⊔ E).verts := by
    apply Set.mem_union_right D.verts
    change split = split ∨ split = q.snd
    exact Or.inl rfl
  have hBEcommon (w : V) (hwB : w ∈ B.verts) (hwDE : w ∈ (D ⊔ E).verts) :
      w = split := by
    change w ∈ R.supp at hwB
    simp only [SimpleGraph.Subgraph.verts_sup, Set.mem_union] at hwDE
    rcases hwDE with hwD | hwE
    · exact (hdisj w hwB hwD).elim
    · change w = split ∨ w = q.snd at hwE
      rcases hwE with rfl | rfl
      · rfl
      · exact (hdisj q.snd hwB huC).elim
  let Hroot : SharedTreeSplit T split :=
    { left := B
      right := D ⊔ E
      left_connected := hB
      right_connected := hDE
      left_acyclic := hT.isAcyclic.subgraph B
      right_acyclic := hT.isAcyclic.subgraph (D ⊔ E)
      left_mem := hsplitR
      right_mem := hDEsplit
      common_eq := hBEcommon }
  let Hlast : SharedTreeSplit T split :=
    { left := D ⊔ E
      right := B
      left_connected := hDE
      right_connected := hB
      left_acyclic := hT.isAcyclic.subgraph (D ⊔ E)
      right_acyclic := hT.isAcyclic.subgraph B
      left_mem := hDEsplit
      right_mem := hsplitR
      common_eq := fun w hwL hwR => hBEcommon w hwR hwL }
  have hlastDE : last ∈ (D ⊔ E).verts := Set.mem_union_left _ hlastC
  by_cases hq₂ : q₂ ∈ C.supp
  · have hq₂DE : q₂ ∈ (D ⊔ E).verts := Set.mem_union_left _ hq₂
    refine ⟨Hroot, hq₂DE, Or.inl ⟨hrootR, hlastDE⟩, ?_⟩
    intro x
    rcases hmem x with hx | hx
    · exact Or.inl hx
    · exact Or.inr (Set.mem_union_left _ hx)
  · have hq₂R : q₂ ∈ R.supp := (hmem q₂).resolve_right hq₂
    refine ⟨Hlast, hq₂R, Or.inr ⟨hlastDE, hrootR⟩, ?_⟩
    intro x
    rcases hmem x with hx | hx
    · exact Or.inr hx
    · exact Or.inl (Set.mem_union_left _ hx)


/-- Every split point on a simple path in a tree gives an actual shared-tree
split. If the point is the last terminal, one piece may be a single vertex. -/
theorem exists_sharedTreeSplit_of_isTree_path {T : SimpleGraph V}
    (hT : T.IsTree) {root last split q₂ : V} (p : T.Walk root last)
    (hp : p.IsPath) (hsplit : split ∈ p.support) :
    ∃ H : SharedTreeSplit T split, q₂ ∈ H.right.verts ∧
      ((root ∈ H.left.verts ∧ last ∈ H.right.verts) ∨
        (last ∈ H.left.verts ∧ root ∈ H.right.verts)) ∧
      ∀ x, x ∈ H.left.verts ∨ x ∈ H.right.verts := by
  classical
  by_cases hne : split = last
  · subst last
    have htop : (⊤ : T.Subgraph).Connected := by
      rw [SimpleGraph.Subgraph.connected_iff']
      let f : T →g (⊤ : T.Subgraph).coe :=
        { toFun := fun x => ⟨x, Set.mem_univ x⟩
          map_rel' := fun h => h }
      apply hT.connected.map f
      rintro ⟨x, hx⟩
      exact ⟨x, rfl⟩
    by_cases hq₂ : q₂ = split
    · subst q₂
      let H : SharedTreeSplit T split :=
        { left := ⊤
          right := T.singletonSubgraph split
          left_connected := htop
          right_connected := SimpleGraph.Subgraph.singletonSubgraph_connected
          left_acyclic := hT.isAcyclic.subgraph ⊤
          right_acyclic := hT.isAcyclic.subgraph (T.singletonSubgraph split)
          left_mem := Set.mem_univ split
          right_mem := rfl
          common_eq := by
            intro w hwL hwR
            exact hwR }
      refine ⟨H, rfl, Or.inl ⟨Set.mem_univ root, rfl⟩, ?_⟩
      exact fun x => Or.inl (Set.mem_univ x)
    · let H : SharedTreeSplit T split :=
        { left := T.singletonSubgraph split
          right := ⊤
          left_connected := SimpleGraph.Subgraph.singletonSubgraph_connected
          right_connected := htop
          left_acyclic := hT.isAcyclic.subgraph (T.singletonSubgraph split)
          right_acyclic := hT.isAcyclic.subgraph ⊤
          left_mem := rfl
          right_mem := Set.mem_univ split
          common_eq := by
            intro w hwL hwR
            exact hwL }
      refine ⟨H, Set.mem_univ q₂, Or.inr ⟨rfl, Set.mem_univ root⟩, ?_⟩
      exact fun x => Or.inr (Set.mem_univ x)
  · exact exists_sharedTreeSplit_of_isTree_path_ne hT p hp hsplit hne


/-- Adding isolated vertices to an acyclic graph preserves acyclicity. -/
theorem isAcyclic_spanningCoe {s : Set V} {T : SimpleGraph s}
    (hT : T.IsAcyclic) : T.spanningCoe.IsAcyclic := by
  intro v c hc
  have walk_support : ∀ {a b : V} (p : T.spanningCoe.Walk a b), a ∈ s →
      ∀ w ∈ p.support, w ∈ s := by
    intro a b p ha
    induction p with
    | nil =>
        intro w hw
        rw [SimpleGraph.Walk.mem_support_nil_iff] at hw
        subst w
        exact ha
    | @cons a b d hadj p ih =>
        have hb : b ∈ s := by
          rcases (SimpleGraph.map_adj (Function.Embedding.subtype s) T a b).mp hadj with
            ⟨x, y, hxy, hx, hy⟩
          rw [← hy]
          exact y.prop
        intro w hw
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact ha
        · exact ih hb w hw
  have hadj := c.adj_snd hc.not_nil
  have hv : v ∈ s := by
    rcases (SimpleGraph.map_adj (Function.Embedding.subtype s) T v c.snd).mp hadj with
      ⟨x, y, hxy, hx, hy⟩
    rw [← hx]
    exact x.prop
  have hs : ∀ w ∈ c.support, w ∈ s := walk_support c hv
  let c' := c.induce s hs
  have hc'map : (c'.map (SimpleGraph.Embedding.induce s).toHom).IsCycle := by
    simpa [c'] using hc
  have hc' : c'.IsCycle := hc'map.of_map
  let f : T.spanningCoe.induce s →g T :=
    { toFun := id
      map_rel' := by
        intro a b hab
        change T.spanningCoe.Adj a.val b.val at hab
        exact SimpleGraph.map_adj_apply.mp hab }
  exact hT _ (hc'.map (f := f) Function.injective_id)


/-- The spanning graph of a simple path is acyclic. -/
theorem isAcyclic_toSubgraph_spanningCoe {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) : p.toSubgraph.spanningCoe.IsAcyclic := by
  induction p with
  | nil =>
      have hnil (a : V) : (G.singletonSubgraph a).spanningCoe.IsAcyclic := by
        have heq : (G.singletonSubgraph a).spanningCoe = (⊥ : SimpleGraph V) := by
          ext x y
          simp
        rw [heq]
        exact SimpleGraph.isAcyclic_bot
      simpa only [SimpleGraph.Walk.toSubgraph] using hnil _
  | @cons a b c hadj p ih =>
      rw [SimpleGraph.Walk.cons_isPath_iff] at hp
      have hu : a ∉ p.support := hp.2
      have htail : p.toSubgraph.spanningCoe.IsAcyclic := ih hp.1
      have hnreach : ¬p.toSubgraph.spanningCoe.Reachable a b := by
        intro hreach
        by_cases hab : a = b
        · subst b
          exact hu p.start_mem_support
        · have ha : a ∈ p.toSubgraph.spanningCoe.support :=
            SimpleGraph.mem_support_of_reachable hab hreach
          exact hu (p.mem_verts_toSubgraph.mp (p.toSubgraph.support_subset_verts ha))
      have hadd := htail.sup_edge_of_not_reachable hnreach
      simpa [SimpleGraph.Walk.toSubgraph, SimpleGraph.edge, sup_comm] using hadd


/-- A discovered simple path can be retained in a spanning tree of the whole
snapshot. Every edge of the resulting tree remains open and revealed. -/
theorem exists_snapshot_tree_containing_path [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ω : Config V} {root last : V} {st : State V}
    (hS : SnapshotValid G ω root st) (p : G.Walk root last)
    (hp : p.IsPath) (hpopen : ∀ e ∈ p.edges, e ∈ ω ∧ e ∈ st.revealed)
    (hlast : last ∈ st.visited) :
    ∃ T : SimpleGraph st.visited, T.IsTree ∧
      (∀ u v : st.visited, T.Adj u v →
        G.Adj u.val v.val ∧ s(u.val, v.val) ∈ ω ∧ s(u.val, v.val) ∈ st.revealed) ∧
      ∃ pT : T.Walk ⟨root, hS.routeValid.valid.root_mem⟩ ⟨last, hlast⟩,
        pT.IsPath ∧
        ∀ (x : V) (_hx : x ∈ p.support) (hxv : x ∈ st.visited),
          (⟨x, hxv⟩ : st.visited) ∈ pT.support := by
  classical
  let D := discoverySubgraph G ω root st hS.routeValid.valid
  have hpvis : ∀ w ∈ p.support, w ∈ st.visited := by
    intro w hw
    rw [SimpleGraph.Walk.mem_support_iff_exists_mem_edges] at hw
    rcases hw with rfl | ⟨e, he, hwe⟩
    · exact hlast
    · induction e using Sym2.inductionOn with
      | _ x y =>
          have he' := hpopen s(x, y) he
          have hxy := hS.routeValid.valid.open_revealed x y he'.2 he'.1
          simp only [Sym2.mem_iff] at hwe
          rcases hwe with rfl | rfl
          · exact hxy.1
          · exact hxy.2
  let p₀ : (G.induce (st.visited : Set V)).Walk
      ⟨root, hS.routeValid.valid.root_mem⟩ ⟨last, hlast⟩ := p.induce _ hpvis
  have hp₀ : p₀.IsPath := by
    apply SimpleGraph.Walk.IsPath.of_map
      (f := (SimpleGraph.Embedding.induce (st.visited : Set V)).toHom)
    have hmap : p₀.map (SimpleGraph.Embedding.induce (st.visited : Set V)).toHom = p :=
      p.map_induce hpvis
    rw [hmap]
    exact hp
  have he₀ {x y : st.visited} (he : s(x, y) ∈ p₀.edges) :
      G.Adj x.val y.val ∧ s(x.val, y.val) ∈ ω ∧ s(x.val, y.val) ∈ st.revealed := by
    have he' : s(x.val, y.val) ∈ (p₀.map
        (SimpleGraph.Embedding.induce (st.visited : Set V)).toHom).edges := by
      rw [SimpleGraph.Walk.edges_map]
      exact List.mem_map.mpr ⟨s(x, y), he, rfl⟩
    have hep : s(x.val, y.val) ∈ p.edges := by
      have hmap : p₀.map
          (SimpleGraph.Embedding.induce (st.visited : Set V)).toHom = p :=
        p.map_induce hpvis
      rw [hmap] at he'
      exact he'
    exact ⟨p₀.adj_of_mem_edges he, hpopen _ hep⟩
  have hPD : p₀.toSubgraph.spanningCoe ≤ D.coe := by
    intro x y hxy
    exact he₀ (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp hxy)
  obtain ⟨T, hpT, hTD, hT⟩ :=
    (discoverySubgraph_connected hS).exists_isTree_le_of_le_of_isAcyclic
      hPD (isAcyclic_toSubgraph_spanningCoe p₀ hp₀)
  refine ⟨T, hT, ?_, ?_⟩
  · intro u v huv
    exact hTD huv
  · have hmem : ∀ e ∈ p₀.edges, e ∈ T.edgeSet := by
      intro e he
      induction e using Sym2.inductionOn with
      | _ x y =>
          apply hpT
          exact SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr he
    let pT := p₀.transfer T hmem
    refine ⟨pT, hp₀.transfer _, ?_⟩
    intro x hx hxv
    change (⟨x, hxv⟩ : st.visited) ∈ (p₀.transfer T hmem).support
    have hs₀ : p₀.support = p.support.attachWith _ hpvis := p.support_induce hpvis
    rw [p₀.support_transfer hmem, hs₀]
    exact (List.mem_attachWith hpvis ⟨x, hxv⟩).mpr hx

/-- Connectivity of a subgraph is preserved by its image under a graph
homomorphism. -/
theorem subgraphConnected_map {W : Type*} {G : SimpleGraph V} {K : SimpleGraph W}
    (f : G →g K) (H : G.Subgraph) (hconn : H.Connected) : (H.map f).Connected := by
  rw [SimpleGraph.Subgraph.connected_iff]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.Subgraph.preconnected_iff]
    rintro ⟨y, x, hx, rfl⟩ ⟨z, w, hw, rfl⟩
    let F : H.coe →g (H.map f).coe :=
      { toFun := fun a => ⟨f a.val, ⟨a.val, a.prop, rfl⟩⟩
        map_rel' := by
          intro a b hab
          exact ⟨a.val, b.val, hab, rfl, rfl⟩ }
    exact (hconn.coe.preconnected ⟨x, hx⟩ ⟨w, hw⟩).map F
  · rcases hconn.nonempty with ⟨x, hx⟩
    exact ⟨f x, ⟨x, hx, rfl⟩⟩

/-- Transport a shared split on a graph to its version with isolated vertices. -/
def SharedTreeSplit.spanningCoe {s : Set V} {T : SimpleGraph s} {v : s}
    (hT : T.IsAcyclic) (H : SharedTreeSplit T v) :
    SharedTreeSplit T.spanningCoe v.val where
  left := H.left.map (SimpleGraph.Embedding.spanningCoe T).toHom
  right := H.right.map (SimpleGraph.Embedding.spanningCoe T).toHom
  left_connected := subgraphConnected_map _ _ H.left_connected
  right_connected := subgraphConnected_map _ _ H.right_connected
  left_acyclic := (isAcyclic_spanningCoe hT).subgraph _
  right_acyclic := (isAcyclic_spanningCoe hT).subgraph _
  left_mem := ⟨v, H.left_mem, rfl⟩
  right_mem := ⟨v, H.right_mem, rfl⟩
  common_eq := by
    intro w hwL hwR
    rcases hwL with ⟨a, ha, rfl⟩
    rcases hwR with ⟨b, hb, hba⟩
    have hba' : b = a := Subtype.ext hba
    subst b
    exact congrArg Subtype.val (H.common_eq a ha hb)

/-- Include a shared split in a supergraph on the same vertex type without
changing either piece. -/
def SharedTreeSplit.toHost {K G : SimpleGraph V} (hKG : K ≤ G) {v : V}
    (H : SharedTreeSplit K v) : SharedTreeSplit G v where
  left :=
    { verts := H.left.verts
      Adj := H.left.Adj
      adj_sub h := hKG (H.left.adj_sub h)
      edge_vert h := H.left.edge_vert h
      symm := H.left.symm }
  right :=
    { verts := H.right.verts
      Adj := H.right.Adj
      adj_sub h := hKG (H.right.adj_sub h)
      edge_vert h := H.right.edge_vert h
      symm := H.right.symm }
  left_connected := ⟨H.left_connected.coe⟩
  right_connected := ⟨H.right_connected.coe⟩
  left_acyclic := H.left_acyclic
  right_acyclic := H.right_acyclic
  left_mem := H.left_mem
  right_mem := H.right_mem
  common_eq := H.common_eq

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set

noncomputable section

variable {V : Type*}

/-- The host form of the deterministic tree-path split. Every retained vertex
of the visited subtype occurs in at least one of the two pieces. -/
theorem exists_host_sharedTreeSplit_of_tree_path {s : Set V} {T : SimpleGraph s}
    {G : SimpleGraph V} (hT : T.IsTree) (hKG : T.spanningCoe ≤ G)
    {root last split q₂ : s} (p : T.Walk root last) (hp : p.IsPath)
    (hsplit : split ∈ p.support) :
    ∃ H : SharedTreeSplit G split.val, q₂.val ∈ H.right.verts ∧
      ((root.val ∈ H.left.verts ∧ last.val ∈ H.right.verts) ∨
        (last.val ∈ H.left.verts ∧ root.val ∈ H.right.verts)) ∧
      ∀ x : s, x.val ∈ H.left.verts ∨ x.val ∈ H.right.verts := by
  obtain ⟨H, hq₂, hterm, hcover⟩ := exists_sharedTreeSplit_of_isTree_path hT p hp hsplit
  let Hs := H.spanningCoe hT.isAcyclic
  let HG := Hs.toHost hKG
  refine ⟨HG, ⟨q₂, hq₂, rfl⟩, ?_, ?_⟩
  · rcases hterm with h | h
    · exact Or.inl ⟨⟨root, h.1, rfl⟩, ⟨last, h.2, rfl⟩⟩
    · exact Or.inr ⟨⟨last, h.1, rfl⟩, ⟨root, h.2, rfl⟩⟩
  · intro x
    rcases hcover x with hx | hx
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨x, hx, rfl⟩

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set

noncomputable section

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The first higher-DFS step after which every retained terminal is visited
pushes a retained terminal at the head of the active stack. -/
theorem exists_retained_getLast_step (G : SimpleGraph V) (ω : Config V)
    (A : Finset V) (missing : V) (st : State V)
    (hn : ¬retainedFound A missing st)
    (hf : retainedFound A missing (step G ω ∅ st))
    (hh : ¬st.halted) (hs : st.stack ≠ []) :
    ∃ x ∈ A.erase missing, (finalPath (step G ω ∅ st)).getLast? = some x := by
  classical
  obtain ⟨x, hxA, hx⟩ := Finset.not_subset.mp hn
  obtain ⟨fr, rest, hstack⟩ := List.exists_cons_of_ne_nil hs
  obtain ⟨v, remaining⟩ := fr
  cases remaining with
  | nil =>
      exfalso
      apply hn
      have hv : (step G ω ∅ st).visited = st.visited := by
        simp [step, hh, hstack]
      rw [retainedFound, ← hv]
      exact hf
  | cons w ws =>
      by_cases he : s(v, w) ∈ st.revealed
      · exfalso
        apply hn
        have hv : (step G ω ∅ st).visited = st.visited := by
          simp [step, hh, hstack, he]
        rw [retainedFound, ← hv]
        exact hf
      · by_cases hnew : s(v, w) ∈ ω ∧ w ∉ st.visited
        · have hxi : x ∈ insert w st.visited := by
            have hxf := hf hxA
            simpa [step, hh, hstack, he, hnew] using hxf
          have hxw : x = w := by
            rw [Finset.mem_insert] at hxi
            exact hxi.resolve_right hx
          subst x
          refine ⟨w, hxA, ?_⟩
          simp [finalPath, step, hh, hstack, he, hnew, List.getLast?_reverse]
        · exfalso
          apply hn
          have hv : (step G ω ∅ st).visited = st.visited := by
            simp [step, hh, hstack, he, hnew]
          rw [retainedFound, ← hv]
          exact hf

/-- Once a higher run has found all retained terminals, its active path ends
at a retained terminal, provided that was not already true initially. -/
theorem exists_retained_getLast_higherRun (G : SimpleGraph V) (ω : Config V)
    (A : Finset V) (missing : V) (fuel : ℕ) :
    ∀ st : State V, ¬retainedFound A missing st →
      retainedFound A missing (higherRun G ω A missing fuel st) →
      ∃ x ∈ A.erase missing,
        (finalPath (higherRun G ω A missing fuel st)).getLast? = some x := by
  induction fuel with
  | zero =>
      intro st hn hf
      exact (hn hf).elim
  | succ fuel ih =>
      intro st hn hf
      rw [higherRun] at hf ⊢
      by_cases ht : retainedFound A missing st ∨ st.halted ∨ st.stack = []
      · simp only [ht, ↓reduceIte] at hf
        exact (hn hf).elim
      · simp only [ht, ↓reduceIte] at hf ⊢
        push Not at ht
        by_cases hfstep : retainedFound A missing (step G ω ∅ st)
        · obtain ⟨x, hxA, hx⟩ := exists_retained_getLast_step G ω A missing st
            ht.1 hfstep ht.2.1 ht.2.2
          have heq : higherRun G ω A missing fuel (step G ω ∅ st) = step G ω ∅ st := by
            cases fuel with
            | zero => rfl
            | succ fuel => simp [higherRun, hfstep]
          rw [heq]
          exact ⟨x, hxA, hx⟩
        · exact ih _ hfstep hf

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set

noncomputable section

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The concrete higher-DFS shared-tree split. The two attachment vertices are
on the actual final DFS path. The last endpoint is proved to be a retained
terminal, and both retained sides of the split are therefore nontrivial. -/
theorem exists_host_sharedTreeSplit_higherDfs {G : SimpleGraph V} {σ : Config V}
    {root missing split q₂ : V} {A : Finset V}
    (hinit : ¬retainedFound A missing (initial G root ∅))
    (hroute : σ ∈ higherRouteAt G root A missing)
    (hsplit : split ∈ pathVertices (higherDfs G root A missing σ))
    (hq₂ : q₂ ∈ pathVertices (higherDfs G root A missing σ)) :
    ∃ (H : SharedTreeSplit G split) (last : V), last ∈ A.erase missing ∧
      q₂ ∈ H.right.verts ∧
      ((root ∈ H.left.verts ∧ last ∈ H.right.verts) ∨
        (last ∈ H.left.verts ∧ root ∈ H.right.verts)) ∧
      ∀ x : (higherDfs G root A missing σ).visited,
        x.val ∈ H.left.verts ∨ x.val ∈ H.right.verts := by
  classical
  let st := higherDfs G root A missing σ
  have hS := snapshotValid_higherDfs G root A missing σ
  obtain ⟨last, hlastA, hgetLast⟩ := exists_retained_getLast_higherRun G σ A missing
    (work (initial G root ∅) + 1) (initial G root ∅) hinit hroute.2.1
  change (finalPath st).getLast? = some last at hgetLast
  have hpathne : finalPath st ≠ [] := by
    intro hnil
    rw [hnil] at hgetLast
    simp at hgetLast
  have hstack : st.stack ≠ [] := by
    intro hs
    apply hpathne
    simp [finalPath, hs]
  have hhead := (finalPath_head hS.routeValid).resolve_left hstack
  obtain ⟨p, hsupp, hp, hpopen⟩ := exists_walk_of_pathGood hpathne
    (finalPath_nodup hS.routeValid) (finalPath_pathGood hS.routeValid) hhead hgetLast
  have hlastPath : last ∈ finalPath st := by
    rw [← hsupp]
    exact p.end_mem_support
  have hlast := visited_of_mem_finalPath hS.routeValid hlastPath
  have hsplitPath : split ∈ finalPath st := mem_finalPath_iff_mem_pathVertices.mpr hsplit
  have hq₂Path : q₂ ∈ finalPath st := mem_finalPath_iff_mem_pathVertices.mpr hq₂
  have hsplitVis := visited_of_mem_finalPath hS.routeValid hsplitPath
  have hq₂Vis := visited_of_mem_finalPath hS.routeValid hq₂Path
  obtain ⟨T, hT, hedge, pT, hpT, hsuppT⟩ :=
    exists_snapshot_tree_containing_path hS p hp hpopen hlast
  have hsplitT : (⟨split, hsplitVis⟩ : st.visited) ∈ pT.support := by
    apply hsuppT
    · rw [hsupp]
      exact hsplitPath
  have hKG : T.spanningCoe ≤ G := by
    intro x y hxy
    rcases (SimpleGraph.map_adj (Function.Embedding.subtype (st.visited : Set V)) T x y).mp
      hxy with ⟨u, v, huv, hx, hy⟩
    rw [← hx, ← hy]
    exact (hedge u v huv).1
  obtain ⟨H, hq₂H, hterm, hcover⟩ := exists_host_sharedTreeSplit_of_tree_path
    hT hKG (q₂ := ⟨q₂, hq₂Vis⟩) pT hpT hsplitT
  exact ⟨H, last, hlastA, hq₂H, hterm, hcover⟩

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set

noncomputable section

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Retained-terminal form of the concrete host split. The sets are computed
from the two actual subgraphs, cover every retained terminal, and are nonempty. -/
theorem exists_host_sharedTreeSplit_higherDfs_nonempty {G : SimpleGraph V} {σ : Config V}
    {root missing split q₂ : V} {A : Finset V} (hrootA : root ∈ A)
    (hinit : ¬retainedFound A missing (initial G root ∅))
    (hroute : σ ∈ higherRouteAt G root A missing)
    (hsplit : split ∈ pathVertices (higherDfs G root A missing σ))
    (hq₂ : q₂ ∈ pathVertices (higherDfs G root A missing σ)) :
    ∃ (H : SharedTreeSplit G split) (L R : Set V),
      q₂ ∈ H.right.verts ∧ L.Nonempty ∧ R.Nonempty ∧
      L ⊆ H.left.verts ∧ R ⊆ H.right.verts ∧
      ∀ x ∈ A.erase missing, x ∈ L ∨ x ∈ R := by
  classical
  obtain ⟨H, last, hlastA, hq₂H, hterm, hcover⟩ :=
    exists_host_sharedTreeSplit_higherDfs hinit hroute hsplit hq₂
  let L : Set V := {x | x ∈ A.erase missing ∧ x ∈ H.left.verts}
  let R : Set V := {x | x ∈ A.erase missing ∧ x ∈ H.right.verts}
  have hrootA' : root ∈ A.erase missing := by
    apply Finset.mem_erase.mpr
    exact ⟨(Finset.mem_erase.mp hroute.1).1.symm, hrootA⟩
  have hsubL : L ⊆ H.left.verts := by
    intro x hx
    exact hx.2
  have hsubR : R ⊆ H.right.verts := by
    intro x hx
    exact hx.2
  have hL0 : L.Nonempty := by
    rcases hterm with h | h
    · exact ⟨root, hrootA', h.1⟩
    · exact ⟨last, hlastA, h.1⟩
  have hR0 : R.Nonempty := by
    rcases hterm with h | h
    · exact ⟨last, hlastA, h.2⟩
    · exact ⟨root, hrootA', h.2⟩
  refine ⟨H, L, R, hq₂H, hL0, hR0, hsubL, hsubR, ?_⟩
  intro x hx
  have hxv := hroute.2.1 hx
  rcases hcover ⟨x, hxv⟩ with h | h
  · exact Or.inl ⟨hx, h⟩
  · exact Or.inr ⟨hx, h⟩

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS


namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set

noncomputable section

variable {V : Type*}

/-- Edge-aware form of `exists_host_sharedTreeSplit_of_tree_path`. -/
theorem exists_host_sharedTreeSplit_of_tree_path_with_edges {s : Set V}
    {T : SimpleGraph s} {G : SimpleGraph V} (P : Sym2 V → Prop)
    (hT : T.IsTree) (hKG : T.spanningCoe ≤ G)
    (hP : ∀ u v : s, T.Adj u v → P s(u.val, v.val))
    {root last split q₂ : s} (p : T.Walk root last) (hp : p.IsPath)
    (hsplit : split ∈ p.support) :
    ∃ H : SharedTreeSplit G split.val, q₂.val ∈ H.right.verts ∧
      ((root.val ∈ H.left.verts ∧ last.val ∈ H.right.verts) ∨
        (last.val ∈ H.left.verts ∧ root.val ∈ H.right.verts)) ∧
      (∀ x : s, x.val ∈ H.left.verts ∨ x.val ∈ H.right.verts) ∧
      (∀ e ∈ H.left.edgeSet, P e) ∧ (∀ e ∈ H.right.edgeSet, P e) := by
  obtain ⟨H, hq₂, hterm, hcover⟩ := exists_sharedTreeSplit_of_isTree_path hT p hp hsplit
  let Hs := H.spanningCoe hT.isAcyclic
  let HG := Hs.toHost hKG
  refine ⟨HG, ⟨q₂, hq₂, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rcases hterm with h | h
    · exact Or.inl ⟨⟨root, h.1, rfl⟩, ⟨last, h.2, rfl⟩⟩
    · exact Or.inr ⟨⟨last, h.1, rfl⟩, ⟨root, h.2, rfl⟩⟩
  · intro x
    rcases hcover x with hx | hx
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨x, hx, rfl⟩
  · intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
        have hadj := SimpleGraph.Subgraph.mem_edgeSet.mp he
        rcases hadj with ⟨u, v, huv, hx, hy⟩
        rw [← hx, ← hy]
        exact hP u v (H.left.adj_sub huv)
  · intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
        have hadj := SimpleGraph.Subgraph.mem_edgeSet.mp he
        rcases hadj with ⟨u, v, huv, hx, hy⟩
        rw [← hx, ← hy]
        exact hP u v (H.right.adj_sub huv)

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set

noncomputable section

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Host split, retained cover, and first-copy edge certificates from the exact
higher-DFS snapshot. -/
theorem exists_host_sharedTreeSplit_higherDfs_certificate {G : SimpleGraph V}
    {σ : Config V} {root missing split q₂ : V} {A : Finset V}
    (hrootA : root ∈ A) (hinit : ¬retainedFound A missing (initial G root ∅))
    (hroute : σ ∈ higherRouteAt G root A missing)
    (hsplit : split ∈ pathVertices (higherDfs G root A missing σ))
    (hq₂ : q₂ ∈ pathVertices (higherDfs G root A missing σ)) :
    ∃ (H : SharedTreeSplit G split) (L R : Set V),
      q₂ ∈ H.right.verts ∧ L.Nonempty ∧ R.Nonempty ∧
      L ⊆ H.left.verts ∧ R ⊆ H.right.verts ∧
      (∀ x ∈ A.erase missing, x ∈ L ∨ x ∈ R) ∧
      (∀ e ∈ H.left.edgeSet, e ∈ σ ∧ e ∈ (higherDfs G root A missing σ).revealed) ∧
      (∀ e ∈ H.right.edgeSet, e ∈ σ ∧ e ∈ (higherDfs G root A missing σ).revealed) := by
  classical
  let st := higherDfs G root A missing σ
  have hS := snapshotValid_higherDfs G root A missing σ
  obtain ⟨last, hlastA, hgetLast⟩ := exists_retained_getLast_higherRun G σ A missing
    (work (initial G root ∅) + 1) (initial G root ∅) hinit hroute.2.1
  change (finalPath st).getLast? = some last at hgetLast
  have hpathne : finalPath st ≠ [] := by
    intro hnil
    rw [hnil] at hgetLast
    simp at hgetLast
  have hstack : st.stack ≠ [] := by
    intro hs
    apply hpathne
    simp [finalPath, hs]
  have hhead := (finalPath_head hS.routeValid).resolve_left hstack
  obtain ⟨p, hsupp, hp, hpopen⟩ := exists_walk_of_pathGood hpathne
    (finalPath_nodup hS.routeValid) (finalPath_pathGood hS.routeValid) hhead hgetLast
  have hlastPath : last ∈ finalPath st := by
    rw [← hsupp]
    exact p.end_mem_support
  have hlast := visited_of_mem_finalPath hS.routeValid hlastPath
  have hsplitPath : split ∈ finalPath st := mem_finalPath_iff_mem_pathVertices.mpr hsplit
  have hq₂Path : q₂ ∈ finalPath st := mem_finalPath_iff_mem_pathVertices.mpr hq₂
  have hsplitVis := visited_of_mem_finalPath hS.routeValid hsplitPath
  have hq₂Vis := visited_of_mem_finalPath hS.routeValid hq₂Path
  obtain ⟨T, hT, hedge, pT, hpT, hsuppT⟩ :=
    exists_snapshot_tree_containing_path hS p hp hpopen hlast
  have hsplitT : (⟨split, hsplitVis⟩ : st.visited) ∈ pT.support := by
    apply hsuppT
    · rw [hsupp]
      exact hsplitPath
  have hKG : T.spanningCoe ≤ G := by
    intro x y hxy
    rcases (SimpleGraph.map_adj (Function.Embedding.subtype (st.visited : Set V)) T x y).mp
      hxy with ⟨u, v, huv, hx, hy⟩
    rw [← hx, ← hy]
    exact (hedge u v huv).1
  obtain ⟨H, hq₂H, hterm, hcover, hleftE, hrightE⟩ :=
    exists_host_sharedTreeSplit_of_tree_path_with_edges
      (fun e => e ∈ σ ∧ e ∈ st.revealed) hT hKG (fun u v huv => (hedge u v huv).2)
      (q₂ := ⟨q₂, hq₂Vis⟩) pT hpT hsplitT
  let L : Set V := {x | x ∈ A.erase missing ∧ x ∈ H.left.verts}
  let R : Set V := {x | x ∈ A.erase missing ∧ x ∈ H.right.verts}
  have hrootA' : root ∈ A.erase missing := by
    apply Finset.mem_erase.mpr
    exact ⟨(Finset.mem_erase.mp hroute.1).1.symm, hrootA⟩
  have hL0 : L.Nonempty := by
    rcases hterm with h | h
    · exact ⟨root, hrootA', h.1⟩
    · exact ⟨last, hlastA, h.1⟩
  have hR0 : R.Nonempty := by
    rcases hterm with h | h
    · exact ⟨last, hlastA, h.2⟩
    · exact ⟨root, hrootA', h.2⟩
  refine ⟨H, L, R, hq₂H, hL0, hR0, ?_, ?_, ?_, hleftE, hrightE⟩
  · intro x hx
    exact hx.2
  · intro x hx
    exact hx.2
  · intro x hx
    have hxv := hroute.2.1 hx
    rcases hcover ⟨x, hxv⟩ with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set

noncomputable section

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Complete deterministic higher-DFS geometry: an actual host shared-tree
split, nonempty retained terminal covers, and unique off-revealed connectors.
The tree-edge certificates are deliberately stated in the first copy only. -/
theorem exists_higherDfs_host_geometry {G : SimpleGraph V} {σ τ : Config V}
    {root missing : V} {A : Finset V}
    (hσ : σ ⊆ G.edgeSet) (hτ : τ ⊆ G.edgeSet) (hrootA : root ∈ A)
    (hnonroot : ((A.erase missing).erase root).Nonempty)
    (hroute : σ ∈ higherRouteAt G root A missing)
    (hAσ : σ ∈ jointConn A) (hAτ : τ ∈ jointConn A)
    (hagree : ∀ e ∈ (higherDfs G root A missing σ).revealed, e ∈ τ → e ∈ σ) :
    ∃ (v₁ v₂ : V) (q₁ : G.Walk missing v₁) (q₂ : G.Walk missing v₂)
      (H : SharedTreeSplit G v₁) (L R : Set V),
      v₂ ∈ H.right.verts ∧ L ⊆ H.left.verts ∧ R ⊆ H.right.verts ∧
      L.Nonempty ∧ R.Nonempty ∧ (∀ x ∈ A.erase missing, x ∈ L ∨ x ∈ R) ∧
      (∀ e ∈ q₁.edges, e ∈ σ) ∧ (∀ e ∈ q₂.edges, e ∈ τ) ∧
      (∀ e ∈ q₁.edges, e ∉ (higherDfs G root A missing σ).revealed) ∧
      (∀ e ∈ q₂.edges, e ∉ (higherDfs G root A missing σ).revealed) ∧
      (∀ w ∈ q₁.support, w ∈ (higherDfs G root A missing σ).visited → w = v₁) ∧
      (∀ w ∈ q₂.support, w ∈ (higherDfs G root A missing σ).visited → w = v₂) ∧
      (∀ e ∈ H.left.edgeSet, e ∈ σ ∧ e ∈ (higherDfs G root A missing σ).revealed) ∧
      (∀ e ∈ H.right.edgeSet,
        e ∈ σ ∧ e ∈ (higherDfs G root A missing σ).revealed) := by
  classical
  have hinit : ¬retainedFound A missing (initial G root ∅) := by
    intro hf
    obtain ⟨x, hx⟩ := hnonroot
    have hxA : x ∈ A.erase missing := Finset.mem_of_mem_erase hx
    have hxroot : x ≠ root := (Finset.mem_erase.mp hx).1
    have hxf := hf hxA
    have hxeq : x = root := by simpa [initial] using hxf
    exact hxroot hxeq
  obtain ⟨_, _, _, _, v₁, q₁, v₂, q₂, hv₁, hv₂, hq₁σ, hq₁, hu₁,
    hq₂τ, hq₂, hu₂⟩ := exists_snapshot_tree_and_unique_connectors
      hσ hτ hroute hrootA hAσ hAτ hagree
  obtain ⟨H, L, R, hv₂H, hL0, hR0, hsubL, hsubR, hcover, hleftE, hrightE⟩ :=
    exists_host_sharedTreeSplit_higherDfs_certificate hrootA hinit hroute hv₁ hv₂
  exact ⟨v₁, v₂, q₁, q₂, H, L, R, hv₂H, hsubL, hsubR, hL0, hR0, hcover,
    hq₁σ, hq₂τ, hq₁, hq₂, hu₁, hu₂, hleftE, hrightE⟩

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS



set_option linter.hashCommand false

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

#print axioms exists_sharedTreeSplit_of_isTree_path
#print axioms isAcyclic_spanningCoe
#print axioms isAcyclic_toSubgraph_spanningCoe
#print axioms exists_snapshot_tree_containing_path
#print axioms exists_host_sharedTreeSplit_of_tree_path
#print axioms exists_retained_getLast_higherRun
#print axioms exists_host_sharedTreeSplit_higherDfs
#print axioms exists_host_sharedTreeSplit_higherDfs_certificate
#print axioms exists_higherDfs_host_geometry

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS
