module
public import PercLib.CriticalLRP.Analysis.BurtonKeane.BKCount

/-!
# General finite tree/forest pruning for adjacency-aware Burton–Keane counting

This packet removes the terminal-leaf restriction using the established
centre-aware `branchCount_induce_compl`. It does not construct the original-
graph deletion decomposition needed for the infinite-cluster argument.
-/

open SimpleGraph
set_option autoImplicit false

@[expose] public section

namespace BKCount

variable {V : Type*}

open Classical in
/-- Paths witnessing a branch persist in every supergraph on the same vertices. -/
theorem branchMeets_mono_graph {F T : SimpleGraph V} (hFT : F ≤ T)
    {N : Finset V} {x y : V} (h : BranchMeets F N x y) : BranchMeets T N x y := by
  obtain ⟨n, hn, hnx, p, hp, hxp⟩ := h
  refine ⟨n, hn, hnx, p.mapLe hFT, (Walk.isPath_mapLe hFT).mpr hp, ?_⟩
  rwa [Walk.support_mapLe_eq_support]

open Classical in
/-- The adjacency-aware branch count is monotone under adding edges on the same vertex
set.  In particular, no identification of neighbouring vertices is involved. -/
theorem branchCount_mono_graph [Fintype V] {F T : SimpleGraph V} (hFT : F ≤ T)
    (N : Finset V) (x : V) : branchCount F N x ≤ branchCount T N x := by
  classical
  apply Finset.card_le_card
  intro y hy
  simp only [Finset.mem_filter] at hy ⊢
  exact ⟨(mem_neighborFinset _ _ _).mpr (hFT ((mem_neighborFinset _ _ _).mp hy.1)),
    branchMeets_mono_graph hFT hy.2⟩

open Classical in
/-- Auxiliary form of the tree pruning induction, parameterized by the vertex
cardinality so that the induction hypothesis can be applied to the complementary vertex
subtype. -/
theorem tree_branchCount_general_aux (n : ℕ) {V : Type*} [Fintype V]
    (T : SimpleGraph V) (N : Finset V) (hT : T.IsTree) (hcard : Fintype.card V = n) :
    (Finset.univ.filter (fun x => 3 ≤ branchCount T N x)).card ≤ N.card := by
  classical
  induction n generalizing V with
  | zero =>
      let _ : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
      simp
  | succ n ih =>
      cases subsingleton_or_nontrivial V with
      | inl hV =>
          let _ := hV
          have hbot : T = ⊥ := Subsingleton.elim _ _
          subst T
          simp [branchCount]
      | inr hV =>
          let _ := hV
          by_cases hN : ∀ v : V, T.degree v = 1 → v ∈ N
          · exact tree_branchCount T N hT hN
          · push Not at hN
            obtain ⟨v, hdeg, hvN⟩ := hN
            let W := ↥({v}ᶜ : Set V)
            let T' := T.induce ({v}ᶜ : Set V)
            let S := Finset.univ.filter (fun x => 3 ≤ branchCount T N x)
            let U := Finset.univ.filter
              (fun x : W => 3 ≤ branchCount T' (restrictN N v) x)
            have hT' : T'.IsTree :=
              ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg,
                hT.isAcyclic.induce _⟩
            have hWcard : Fintype.card W = n := by
              change Fintype.card {x : V // ¬x = v} = n
              rw [Fintype.card_subtype_compl]
              simp [hcard]
            have hrec := ih T' (restrictN N v) hT' hWcard
            rw [card_restrictN N hvN] at hrec
            have hxv (x : V) (hx : x ∈ S) : x ≠ v := by
              intro hxv
              subst x
              have hb := branchCount_le_degree T N v
              rw [hdeg] at hb
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
              omega
            have hSU : S.card ≤ U.card := by
              have h := Finset.card_le_card_of_injOn (s := S.attach) (t := U)
                (fun x : ↥S => (⟨x.1, by simpa using hxv x.1 x.2⟩ : W)) ?_ ?_
              · rwa [Finset.card_attach] at h
              · intro x _hx
                simp only [Finset.mem_coe, U, Finset.mem_filter, Finset.mem_univ, true_and]
                rw [show T' = T.induce ({v}ᶜ : Set V) from rfl,
                  branchCount_induce_compl hvN (le_of_eq hdeg) (hxv x.1 x.2)]
                exact (Finset.mem_filter.mp x.2).2
              · intro a _ha b _hb hab
                exact Subtype.ext (congrArg (fun z : W => z.val) hab)
            exact hSU.trans hrec

open Classical in
/-- The full tree pruning induction, with no terminal-leaf hypothesis on `N`.

A vertex with three branches cannot itself be a leaf.  If some leaf is outside `N`, delete
it and use `branchCount_induce_compl`; otherwise invoke the existing terminal degree
count. -/
theorem tree_branchCount_general [Fintype V] (T : SimpleGraph V) (N : Finset V)
    (hT : T.IsTree) :
    (Finset.univ.filter (fun x => 3 ≤ branchCount T N x)).card ≤ N.card :=
  tree_branchCount_general_aux (Fintype.card V) T N hT rfl

open Classical in
/-- The adjacency-aware Burton--Keane count for an arbitrary finite forest.  A finite
forest is contained in a tree on the same vertices, and adding those connecting edges can
only increase every branch count. -/
theorem forest_branchCount [Fintype V] (F : SimpleGraph V) (N : Finset V)
    (hF : F.IsAcyclic) :
    (Finset.univ.filter (fun x => 3 ≤ branchCount F N x)).card ≤ N.card := by
  classical
  cases isEmpty_or_nonempty V with
  | inl hV =>
      let _ := hV
      simp
  | inr hV =>
      let _ := hV
      obtain ⟨T, hFT, _hTtop, hT⟩ :=
        SimpleGraph.connected_top.exists_isTree_le_of_le_of_isAcyclic
          (G := (⊤ : SimpleGraph V)) (H := F) le_top hF
      refine (Finset.card_le_card ?_).trans (tree_branchCount_general T N hT)
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.trans (branchCount_mono_graph hFT N x)

end BKCount

end
