module
public import PercLib.CriticalLRP.Analysis.BurtonKeane.ForestInduction.Basic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Centre attachments preserving deleted-component reachability

This file supplies the original-graph forest reduction for a finite family of
centre branches.  First choose a maximal forest in `G.deleteIncidenceSet x`;
its reachability relation is exactly that of the deleted graph.  Then add one
original `G`-edge from `x` to a selected vertex of each relevant deleted
component.  Different deleted components make the resulting graph acyclic.
Every selected edge whose deleted component meets `N` is an adjacency-aware
`BranchMeets` branch of the resulting forest.
-/

open SimpleGraph
set_option autoImplicit false

@[expose] public section

namespace BKCount

variable {V : Type*}

/-- A walk avoiding `x` in a graph whose only other edges are `F₀`-edges and
`x`-attachments is already an `F₀`-reachable connection. -/
theorem reachable_of_not_mem_support_of_attachments
    {F₀ F : SimpleGraph V} {x : V} {A : Finset V}
    (hF : ∀ {u v : V}, F.Adj u v →
      F₀.Adj u v ∨ ∃ a ∈ A, (SimpleGraph.edge x a).Adj u v)
    {u v : V} (p : F.Walk u v) (hx : x ∉ p.support) : F₀.Reachable u v := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v w huv p ih =>
      have hxt : x ∉ p.support := by
        intro hmem
        exact hx (by simp [hmem])
      have huv0 : F₀.Adj u v := by
        rcases hF huv with huv0 | ⟨a, _ha, hax⟩
        · exact huv0
        · exfalso
          rw [SimpleGraph.edge_adj] at hax
          rcases hax.1 with hcase | hcase
          · exact hx (by simp [hcase.1.symm])
          · apply hx
            simp only [Walk.support_cons, List.mem_cons]
            exact Or.inr (hcase.2 ▸ Walk.start_mem_support p)
      exact huv0.reachable.trans (ih hxt)

/-- In a forest with an isolated centre in `F₀`, a further attachment cannot
be reached from the centre if it is `F₀`-separated from every old attachment. -/
theorem not_reachable_centre_of_attachments
    {F₀ F : SimpleGraph V} {x : V} {A : Finset V}
    (hxF₀ : ∀ b : V, ¬ F₀.Adj x b)
    (hF : ∀ {u v : V}, F.Adj u v →
      F₀.Adj u v ∨ ∃ a ∈ A, (SimpleGraph.edge x a).Adj u v)
    {a : V} (hax : a ≠ x)
    (ha : ∀ b ∈ A, ¬ F₀.Reachable b a) : ¬ F.Reachable x a := by
  intro hxa
  obtain ⟨p, hp⟩ := hxa.exists_isPath
  cases p with
  | nil => exact hax rfl
  | @cons x b a hxb p =>
      have hxp : x ∉ p.support := (Walk.cons_isPath_iff hxb p).mp hp |>.2
      have hba : F₀.Reachable b a :=
        reachable_of_not_mem_support_of_attachments hF p hxp
      have hbA : b ∈ A := by
        rcases hF hxb with hxb0 | ⟨c, hcA, hxc⟩
        · exact (hxF₀ b hxb0).elim
        · rw [SimpleGraph.edge_adj] at hxc
          rcases hxc.1 with hcase | hcase
          · simpa [hcase.2] using hcA
          · exact (hxc.2 hcase.2.symm).elim
      exact ha b hbA hba

/-- Adding centre edges in distinct `F₀`-components preserves acyclicity.
The fifth conjunct records that every new edge is an original centre edge;
this prevents the component-erasing identification made by naïve counters. -/
theorem exists_attachmentForest
    {G F₀ : SimpleGraph V} {x : V}
    (hF₀ : F₀ ≤ G.deleteIncidenceSet x) (hF₀acyc : F₀.IsAcyclic)
    (A : Finset V) (hAG : ∀ a ∈ A, G.Adj x a)
    (hpair : ∀ {a b : V}, a ∈ A → b ∈ A → F₀.Reachable a b → a = b) :
    ∃ F : SimpleGraph V, F₀ ≤ F ∧ F ≤ G ∧ F.IsAcyclic ∧
      (∀ a ∈ A, F.Adj x a) ∧
      (∀ {u v : V}, F.Adj u v →
        F₀.Adj u v ∨ ∃ a ∈ A, (SimpleGraph.edge x a).Adj u v) := by
  classical
  have hxF₀ : ∀ b : V, ¬ F₀.Adj x b := by
    intro b hxb
    exact (SimpleGraph.deleteIncidenceSet_adj.mp (hF₀ hxb)).2.1 rfl
  induction A using Finset.induction_on with
  | empty =>
      refine ⟨F₀, le_rfl, hF₀.trans (G.deleteIncidenceSet_le x), hF₀acyc, ?_, ?_⟩
      · intro a ha
        simp at ha
      · intro u v huv
        exact Or.inl huv
  | @insert a A ha ih =>
      have hAG' : ∀ b ∈ A, G.Adj x b := by
        intro b hb
        exact hAG b (Finset.mem_insert_of_mem hb)
      have hpair' : ∀ {b c : V}, b ∈ A → c ∈ A → F₀.Reachable b c → b = c := by
        intro b c hb hc hbc
        exact hpair (Finset.mem_insert_of_mem hb) (Finset.mem_insert_of_mem hc) hbc
      obtain ⟨F, hF₀F, hFG, hFacyc, hFA, hFdesc⟩ := ih hAG' hpair'
      have haG : G.Adj x a := hAG a (Finset.mem_insert_self a A)
      have hxa : ¬ F.Reachable x a := by
        apply not_reachable_centre_of_attachments hxF₀ hFdesc haG.ne'
        intro b hb hba
        have hbaeq : b = a := hpair (Finset.mem_insert_of_mem hb)
          (Finset.mem_insert_self a A) hba
        exact ha (hbaeq ▸ hb)
      let F' := F ⊔ SimpleGraph.edge x a
      have hF'G : F' ≤ G := by
        apply sup_le hFG
        exact (SimpleGraph.edge_le_iff G).mpr (Or.inr haG)
      have hF'acyc : F'.IsAcyclic := hFacyc.sup_edge_of_not_reachable hxa
      refine ⟨F', hF₀F.trans le_sup_left, hF'G, hF'acyc, ?_, ?_⟩
      · intro b hb
        rw [Finset.mem_insert] at hb
        rcases hb with rfl | hb
        · exact (show SimpleGraph.edge x b ≤ F ⊔ SimpleGraph.edge x b from le_sup_right)
            (by simpa [SimpleGraph.edge_adj] using haG.ne)
        · exact (show F ≤ F ⊔ SimpleGraph.edge x a from le_sup_left) (hFA b hb)
      · intro u v huv
        rw [SimpleGraph.sup_adj] at huv
        rcases huv with huv | huv
        · rcases hFdesc huv with huv0 | ⟨b, hb, hbuv⟩
          · exact Or.inl huv0
          · exact Or.inr ⟨b, Finset.mem_insert_of_mem hb, hbuv⟩
        · exact Or.inr ⟨a, Finset.mem_insert_self a A, huv⟩

/-- Paths in the graph with all edges incident to `x` deleted never pass
through `x` when their starting vertex is different from `x`. -/
theorem not_mem_support_deleteIncidenceSet
    {G : SimpleGraph V} {x u v : V}
    (p : (G.deleteIncidenceSet x).Walk u v) (hu : u ≠ x) : x ∉ p.support := by
  induction p with
  | nil => simpa using hu.symm
  | @cons u v w huv p ih =>
      have hv : v ≠ x := by
        intro hv
        subst v
        exact (SimpleGraph.deleteIncidenceSet_adj.mp huv).2.2 rfl
      simp only [Walk.support_cons, List.mem_cons]
      push Not
      exact ⟨hu.symm, ih hv⟩

/-- **Original-graph deleted-component forest reduction.**  Start with the
actual graph `G`, not an abstract replacement.  The forest `F₀` has exactly
the reachability relation of `G.deleteIncidenceSet x`.  If `A` selects at most
one original neighbour of `x` from each deleted component and every selected
component reaches `N`, then the centre-augmented forest has every selected
branch in the adjacency-aware `BranchMeets` predicate. -/
theorem exists_deletedComponent_forest
    {G : SimpleGraph V} {x : V} (A N : Finset V)
    (hAG : ∀ a ∈ A, G.Adj x a)
    (hpair : ∀ {a b : V}, a ∈ A → b ∈ A →
      (G.deleteIncidenceSet x).Reachable a b → a = b)
    (hAN : ∀ a ∈ A, ∃ n ∈ N, (G.deleteIncidenceSet x).Reachable a n) :
    ∃ F₀ F : SimpleGraph V,
      F₀ ≤ G.deleteIncidenceSet x ∧ F₀.IsAcyclic ∧
      F₀.Reachable = (G.deleteIncidenceSet x).Reachable ∧
      F₀ ≤ F ∧ F ≤ G ∧ F.IsAcyclic ∧
      ∀ a ∈ A, F.Adj x a ∧ BranchMeets F N x a := by
  classical
  obtain ⟨F₀, hF₀, hF₀acyc, hF₀reach⟩ :=
    (G.deleteIncidenceSet x).exists_isAcyclic_reachable_eq_le
  have hpair₀ : ∀ {a b : V}, a ∈ A → b ∈ A → F₀.Reachable a b → a = b := by
    intro a b ha hb hab
    apply hpair ha hb
    rw [← hF₀reach]
    exact hab
  obtain ⟨F, hF₀F, hFG, hFacyc, hFA, hFdesc⟩ :=
    exists_attachmentForest hF₀ hF₀acyc A hAG hpair₀
  refine ⟨F₀, F, hF₀, hF₀acyc, hF₀reach, hF₀F, hFG, hFacyc, ?_⟩
  intro a ha
  refine ⟨hFA a ha, ?_⟩
  obtain ⟨n, hnN, han⟩ := hAN a ha
  have han₀ : F₀.Reachable a n := by
    rw [hF₀reach]
    exact han
  obtain ⟨p, hp⟩ := han₀.exists_isPath
  have hxp : x ∉ p.support := by
    have h := not_mem_support_deleteIncidenceSet (p.mapLe hF₀) (hAG a ha).ne'
    rwa [Walk.support_mapLe_eq_support] at h
  have hnx : n ≠ x := by
    intro hnx
    subst n
    exact hxp (Walk.end_mem_support p)
  refine ⟨n, hnN, hnx, p.mapLe hF₀F, hp.mapLe hF₀F, ?_⟩
  rwa [Walk.support_mapLe_eq_support]

open Classical in
/-- Finite-cardinality form: all selected deleted components are distinct
neighbour branches in a genuine forest of the original graph. -/
theorem exists_deletedComponent_forest_card [Fintype V]
    {G : SimpleGraph V} {x : V} (A N : Finset V)
    (hAG : ∀ a ∈ A, G.Adj x a)
    (hpair : ∀ {a b : V}, a ∈ A → b ∈ A →
      (G.deleteIncidenceSet x).Reachable a b → a = b)
    (hAN : ∀ a ∈ A, ∃ n ∈ N, (G.deleteIncidenceSet x).Reachable a n) :
    ∃ F : SimpleGraph V, F ≤ G ∧ F.IsAcyclic ∧ A.card ≤ branchCount F N x := by
  classical
  obtain ⟨F₀, F, _hF₀, _hF₀acyc, _hF₀reach, _hF₀F, hFG, hFacyc, hbranches⟩ :=
    exists_deletedComponent_forest A N hAG hpair hAN
  refine ⟨F, hFG, hFacyc, ?_⟩
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter]
  exact ⟨(mem_neighborFinset F x a).mpr (hbranches a ha).1, (hbranches a ha).2⟩

/-- The deleted graph has exactly the centre-avoiding original-graph path
semantics (away from the deleted centre). -/
theorem reachable_deleteIncidenceSet_iff
    {G : SimpleGraph V} {x u v : V} (hu : u ≠ x) :
    (G.deleteIncidenceSet x).Reachable u v ↔
      ∃ p : G.Walk u v, x ∉ p.support := by
  constructor
  · intro huv
    obtain ⟨p⟩ := huv
    exact ⟨p.mapLe (G.deleteIncidenceSet_le x), by
      simpa only [Walk.support_mapLe_eq_support] using
        not_mem_support_deleteIncidenceSet p hu⟩
  · rintro ⟨p, hxp⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u v w huv p ih =>
        have hux : u ≠ x := by
          intro hux
          subst u
          exact hxp (by simp)
        have hvx : v ≠ x := by
          intro hvx
          subst v
          apply hxp
          simp [Walk.start_mem_support p]
        have hxt : x ∉ p.support := by
          intro hmem
          exact hxp (by simp [hmem])
        have huv' : (G.deleteIncidenceSet x).Adj u v :=
          SimpleGraph.deleteIncidenceSet_adj.mpr ⟨huv, hux, hvx⟩
        exact huv'.reachable.trans (ih hvx hxt)

open Classical in
/-- A three-branch deleted-component encounter produces a finite original-
graph forest to which the completed general pruning theorem applies.  The
final inequality is the actual `forest_branchCount` bound, not a component
count inferred from the centre alone. -/
theorem exists_deletedComponent_trifurcation [Fintype V]
    {G : SimpleGraph V} {x : V} (A N : Finset V)
    (hAG : ∀ a ∈ A, G.Adj x a)
    (hpair : ∀ {a b : V}, a ∈ A → b ∈ A →
      (G.deleteIncidenceSet x).Reachable a b → a = b)
    (hAN : ∀ a ∈ A, ∃ n ∈ N, (G.deleteIncidenceSet x).Reachable a n)
    (hA : 3 ≤ A.card) :
    ∃ F : SimpleGraph V, F ≤ G ∧ F.IsAcyclic ∧ 3 ≤ branchCount F N x ∧
      (Finset.univ.filter (fun z => 3 ≤ branchCount F N z)).card ≤ N.card := by
  classical
  obtain ⟨F, hFG, hFacyc, hcard⟩ :=
    exists_deletedComponent_forest_card A N hAG hpair hAN
  exact ⟨F, hFG, hFacyc, hA.trans hcard, forest_branchCount F N hFacyc⟩

end BKCount

end
