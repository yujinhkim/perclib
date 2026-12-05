module
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

open SimpleGraph
set_option autoImplicit false

@[expose] public section

namespace BKCount

variable {V : Type*}

def BranchMeets (F : SimpleGraph V) (N : Finset V) (x y : V) : Prop :=
  ∃ n ∈ N, n ≠ x ∧ ∃ p : F.Walk y n, p.IsPath ∧ x ∉ p.support

open Classical in
noncomputable def branchCount [Fintype V] (F : SimpleGraph V) (N : Finset V) (x : V) : ℕ :=
  ((F.neighborFinset x).filter (fun y => BranchMeets F N x y)).card

open Classical in
open Classical in
/-- Empty graphs have no branch of any vertex. -/
theorem branchCount_bot [Fintype V] (N : Finset V) (x : V) :
    branchCount (⊥ : SimpleGraph V) N x = 0 := by
  classical
  unfold branchCount
  rw [SimpleGraph.neighborFinset_bot]
  simp


open Classical in
/-- Adjoining more boundary vertices cannot decrease a branch count. -/
theorem branchCount_mono [Fintype V] (F : SimpleGraph V) {N N' : Finset V}
    (h : N ⊆ N') (x : V) : branchCount F N x ≤ branchCount F N' x := by
  refine Finset.card_le_card ?_
  intro y hy
  simp only [Finset.mem_filter] at hy ⊢
  refine ⟨hy.1, ?_⟩
  obtain ⟨n, hn, hnx, p, hp, hpx⟩ := hy.2
  exact ⟨n, h hn, hnx, p, hp, hpx⟩



open Classical in
theorem branchCount_le_degree [Fintype V] (F : SimpleGraph V) (N : Finset V) (x : V) :
    branchCount F N x ≤ F.degree x :=
  Finset.card_filter_le _ _

open Classical in
/-- A simple path that visits a vertex `v` which is not an endpoint forces degree at least
two at `v`. -/
theorem two_le_degree_of_mem_support [Fintype V] {F : SimpleGraph V} {v a b : V}
    {p : F.Walk a b} (hp : p.IsPath) (hmem : v ∈ p.support) (hva : v ≠ a) (hvb : v ≠ b) :
    2 ≤ F.degree v := by
  classical
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
  have hgetv : p.getVert i = v :=
    (Walk.support_getElem_eq_getVert p hi).symm.trans hget
  have hlen : i ≤ p.length := by
    have := p.length_support
    omega
  have hi0 : 0 < i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · rw [h, Walk.getVert_zero] at hgetv
      exact absurd hgetv.symm hva
    · exact h
  have hilen : i < p.length := by
    rcases lt_or_eq_of_le hlen with h | h
    · exact h
    · rw [h, Walk.getVert_length] at hgetv
      exact absurd hgetv.symm hvb
  have h1 : F.Adj (p.getVert (i - 1)) (p.getVert i) := by
    have := p.adj_getVert_succ (i := i - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)] at this
  have h2 : F.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ hilen
  have hne : p.getVert (i - 1) ≠ p.getVert (i + 1) := by
    intro heq
    have := hp.getVert_injOn (by omega : i - 1 ≤ p.length)
      (by omega : i + 1 ≤ p.length) heq
    omega
  have hsub : ({p.getVert (i - 1), p.getVert (i + 1)} : Finset V) ⊆
      F.neighborFinset (p.getVert i) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [mem_neighborFinset]
    rcases hw with rfl | rfl
    · exact h1.symm
    · exact h2
  have hcard : ({p.getVert (i - 1), p.getVert (i + 1)} : Finset V).card = 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]
    simp only [Finset.mem_singleton]
    exact hne
  have := Finset.card_le_card hsub
  rw [hcard] at this
  rwa [hgetv] at this

open Classical in
/-- **A simple path can visit a vertex of degree at most one only at an endpoint.** -/
theorem eq_left_or_eq_right_of_mem_support [Fintype V] {F : SimpleGraph V} {v a b : V}
    {p : F.Walk a b} (hp : p.IsPath) (hmem : v ∈ p.support) (hdeg : F.degree v ≤ 1) :
    v = a ∨ v = b := by
  classical
  by_contra h
  push Not at h
  have := two_le_degree_of_mem_support hp hmem h.1 h.2
  omega

open Classical in
/-- The degree of a vertex inside a connected component agrees with its degree in the whole
graph. -/
theorem degree_eq_toSimpleGraph_degree [Fintype V] {F : SimpleGraph V}
    (C : F.ConnectedComponent) (u : C) :
    F.degree u.val = C.toSimpleGraph.degree u := by
  classical
  have huC : u.val ∈ C.supp := u.2
  have himg : F.neighborFinset u.val =
      (C.toSimpleGraph.neighborFinset u).image (fun z : C => z.val) := by
    ext y
    rw [Finset.mem_image]
    simp only [mem_neighborFinset]
    constructor
    · intro hy
      have hyC : y ∈ C.supp := by
        rw [ConnectedComponent.mem_supp_iff] at huC ⊢
        exact (ConnectedComponent.sound hy.reachable).symm.trans huC
      exact ⟨⟨y, hyC⟩, (ConnectedComponent.toSimpleGraph_adj C huC hyC).mpr hy, rfl⟩
    · rintro ⟨y', hy', rfl⟩
      exact (ConnectedComponent.toSimpleGraph_adj C huC y'.2).mp hy'
  rw [SimpleGraph.degree, himg, Finset.card_image_of_injective _ (fun a b h => Subtype.ext h)]
  rfl

open Classical in
/-- **Every forest with an edge has a vertex of degree one.** -/
theorem exists_degree_le_one_of_isAcyclic [Fintype V] {F : SimpleGraph V} (hF : F.IsAcyclic)
    {a b : V} (hab : F.Adj a b) : ∃ v, F.degree v ≤ 1 := by
  classical
  let C := F.connectedComponentMk a
  have ha : a ∈ C.supp := by rw [ConnectedComponent.mem_supp_iff]
  have hb : b ∈ C.supp := by
    rw [ConnectedComponent.mem_supp_iff]
    rw [ConnectedComponent.mem_supp_iff] at ha
    exact (ConnectedComponent.sound hab.reachable).symm.trans ha
  have hnt : Nontrivial C.supp := ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hab.ne (congrArg Subtype.val h)⟩
  have hT : C.toSimpleGraph.IsTree := hF.isTree_connectedComponent C
  obtain ⟨u, hu⟩ := hT.exists_vert_degree_one_of_nontrivial
  exact ⟨u.val, by rw [degree_eq_toSimpleGraph_degree C u, hu]⟩

open Classical in
/-- The boundary set restricted to the complement of a deleted vertex. -/
noncomputable def restrictN (N : Finset V) (v : V) : Finset ↥({v}ᶜ : Set V) :=
  Finset.subtype (fun z => z ∈ ({v}ᶜ : Set V)) N

open Classical in
theorem card_restrictN (N : Finset V) {v : V} (hv : v ∉ N) :
    (restrictN N v).card = N.card := by
  classical
  rw [restrictN, Finset.card_subtype, Finset.filter_true_of_mem (fun z hz => by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    rintro rfl
    exact hv hz)]

theorem support_map_val {F : SimpleGraph V} {s : Set V} {u v : ↥s}
    (p : (F.induce s).Walk u v) :
    (p.map (SimpleGraph.Embedding.induce s).toHom).support = p.support.map Subtype.val :=
  Walk.support_map _ p

theorem not_mem_support_map_subtype {F : SimpleGraph V} {s : Set V} {u v : ↥s}
    (p : (F.induce s).Walk u v) {x : ↥s} (hx : x ∉ p.support) :
    x.val ∉ (p.map (SimpleGraph.Embedding.induce s).toHom).support := by
  induction p with
  | nil =>
    intro hmem
    simp only [Walk.map_nil, Walk.support_nil, List.mem_singleton] at hmem
    exact hx (by simp [Subtype.ext hmem])
  | cons h p ih =>
    intro hmem
    simp only [Walk.map_cons, Walk.support_cons, List.mem_cons] at hmem
    rcases hmem with hmem | hmem
    · exact hx (by simp [Subtype.ext hmem])
    · exact ih (fun hp => hx (by simp [hp])) hmem

open Classical in
/-- A branch-meets witness inside an induced subgraph is one in the ambient graph. -/
theorem branchMeets_of_induce {F : SimpleGraph V} (N : Finset V) {s : Set V} {N' : Finset ↥s}
    (hN' : ∀ z, z ∈ N' → z.val ∈ N) {u v : ↥s}
    (h : BranchMeets (F.induce s) N' u v) : BranchMeets F N u.val v.val := by
  classical
  obtain ⟨n, hn, hne, p, hp, hxp⟩ := h
  refine ⟨n.val, hN' n hn, ?_, p.map (SimpleGraph.Embedding.induce s).toHom, ?_, ?_⟩
  · intro h'; exact hne (Subtype.ext h')
  · exact hp.map (fun a b h => Subtype.ext h)
  · exact not_mem_support_map_subtype p hxp

open Classical in
/-- **Pruning invariance.**  Deleting a vertex `v` of degree at most one that does not belong
to `N` leaves every branch-meets question of `F - x` untouched, for `x`, `y ≠ v`. -/
theorem branchMeets_restrict [Fintype V] {F : SimpleGraph V} {N : Finset V} {v x y : V}
    (hvN : v ∉ N) (hdeg : F.degree v ≤ 1) (hxv : x ≠ v) (hyv : y ≠ v) :
    BranchMeets (F.induce ({v}ᶜ : Set V)) (restrictN N v)
        ⟨x, by simpa using hxv⟩ ⟨y, by simpa using hyv⟩ ↔ BranchMeets F N x y := by
  classical
  constructor
  · intro h
    exact branchMeets_of_induce N (fun z hz => by
      rw [restrictN, Finset.mem_subtype] at hz
      exact hz) h
  · rintro ⟨n, hn, hnx, p, hp, hxp⟩
    have hnv : n ≠ v := fun h => hvN (h ▸ hn)
    have hvp : v ∉ p.support := by
      intro hvmem
      rcases eq_left_or_eq_right_of_mem_support hp hvmem hdeg with h | h
      · exact hyv h.symm
      · exact hnv h.symm
    have hmem : ∀ z ∈ p.support, z ∈ ({v}ᶜ : Set V) := by
      intro z hz
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact fun h => hvp (h ▸ hz)
    refine ⟨⟨n, hmem n (Walk.end_mem_support p)⟩, ?_, ?_, p.induce _ hmem, ?_, ?_⟩
    · rw [restrictN, Finset.mem_subtype]; exact hn
    · intro h; exact hnx (congrArg Subtype.val h)
    · rw [Walk.isPath_def] at hp ⊢
      rw [Walk.support_induce, ← List.nodup_map_iff (f := Subtype.val) Subtype.val_injective,
        List.map_attachWith]
      simpa using hp
    · rw [Walk.support_induce, List.mem_attachWith]
      exact hxp

open Classical in
theorem eq_of_adj_of_degree_le_one [Fintype V] {F : SimpleGraph V} {v a b : V}
    (hdeg : F.degree v ≤ 1) (ha : F.Adj v a) (hb : F.Adj v b) : a = b := by
  classical
  by_contra hne
  have hsub : ({a, b} : Finset V) ⊆ F.neighborFinset v := by
    intro z hz
    rw [mem_neighborFinset]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ha
    · rw [Finset.mem_singleton] at hz
      subst hz
      exact hb
  have h2 : ({a, b} : Finset V).card = 2 := Finset.card_pair hne
  have := Finset.card_le_card hsub
  rw [h2] at this
  have hdeg' : F.degree v = (F.neighborFinset v).card := rfl
  omega

open Classical in
/-- With `v` of degree at most one and `x` its neighbour, no branch of `x` can reach `N`
through `v`: any path leaving `v` must start at `x`. -/
theorem not_branchMeets_of_adj [Fintype V] {F : SimpleGraph V} {N : Finset V} {v x : V}
    (hvN : v ∉ N) (hdeg : F.degree v ≤ 1) (_hxv : x ≠ v) (hxv' : F.Adj x v) :
    ¬ BranchMeets F N x v := by
  classical
  rintro ⟨n, hn, hnx, p, hp, hxp⟩
  have hnv : n ≠ v := fun h => hvN (h ▸ hn)
  cases p with
  | nil => exact hnv rfl
  | cons h p' =>
    have hxw : x = _ := eq_of_adj_of_degree_le_one hdeg hxv'.symm h
    refine hxp ?_
    rw [hxw]
    simp only [Walk.support_cons, List.mem_cons]
    exact Or.inr (Walk.start_mem_support p')

open Classical in
/-- **Pruning does not change any branch count at another vertex.** -/
theorem branchCount_induce_compl [Fintype V] {F : SimpleGraph V} {N : Finset V} {v x : V}
    (hvN : v ∉ N) (hdeg : F.degree v ≤ 1) (hxv : x ≠ v) :
    branchCount (F.induce ({v}ᶜ : Set V)) (restrictN N v) ⟨x, by simpa using hxv⟩ =
      branchCount F N x := by
  classical
  have hR : (F.neighborFinset x).filter (fun y => y ≠ v ∧ BranchMeets F N x y) =
      (F.neighborFinset x).filter (fun y => BranchMeets F N x y) := by
    refine Finset.filter_congr ?_
    intro y hy
    rw [mem_neighborFinset] at hy
    constructor
    · exact fun h => h.2
    · intro hbm
      exact ⟨fun h => not_branchMeets_of_adj hvN hdeg hxv (h ▸ hy) (h ▸ hbm), hbm⟩
  let S : Finset ↥({v}ᶜ : Set V) :=
    ((F.induce ({v}ᶜ : Set V)).neighborFinset ⟨x, by simpa using hxv⟩).filter
      (fun y => BranchMeets (F.induce ({v}ᶜ : Set V)) (restrictN N v)
        ⟨x, by simpa using hxv⟩ y)
  let T : Finset V := (F.neighborFinset x).filter (fun y => y ≠ v ∧ BranchMeets F N x y)
  have hST : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun z : ↥({v}ᶜ : Set V) => z.val) ?_ ?_
    · intro z hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
      rw [Finset.mem_coe, Finset.mem_filter]
      rw [mem_neighborFinset] at hz1 ⊢
      exact ⟨(induce_adj).mp hz1, z.2, (branchMeets_restrict hvN hdeg hxv z.2).mp hz2⟩
    · intro a _ b _ hab
      exact Subtype.ext hab
  have hTS : T.card ≤ S.card := by
    have h := Finset.card_le_card_of_injOn (s := T.attach) (t := S)
      (fun z : ↥T => (⟨z.1, by
        have hz := (Finset.mem_filter.mp z.2).2.1
        simpa using hz⟩ : ↥({v}ᶜ : Set V))) ?_ ?_
    · rwa [Finset.card_attach] at h
    · intro z _
      obtain ⟨hz1, hz2, hz3⟩ := Finset.mem_filter.mp z.2
      exact Finset.mem_filter.mpr
        ⟨(mem_neighborFinset _ _ _).mpr ((induce_adj).mpr ((mem_neighborFinset _ _ _).mp hz1)),
          (branchMeets_restrict hvN hdeg hxv hz2).mpr hz3⟩
    · intro a _ b _ hab
      exact Subtype.ext (congrArg (fun w : ↥({v}ᶜ : Set V) => w.val) hab)
  have hkey : S.card = T.card := le_antisymm hST hTS
  have hL : branchCount (F.induce ({v}ᶜ : Set V)) (restrictN N v)
      ⟨x, by simpa using hxv⟩ = S.card := rfl
  have hR2 : branchCount F N x = T.card := by
    rw [branchCount]
    exact congrArg Finset.card hR.symm
  rw [hL, hR2, hkey]

open Classical in
/-- **Degree-sum core.**  In a tree with at least two vertices, the number of vertices of
degree at least three is at most the number of leaves.  Both sides are computed from the
identity `∑_v (deg v - 2) = -2`, split according to `deg v ⋚ 2`. -/
theorem card_degree_three_le_card_degree_one [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (h2 : 2 ≤ Fintype.card V) :
    (Finset.univ.filter (fun v => 3 ≤ T.degree v)).card ≤
      (Finset.univ.filter (fun v => T.degree v = 1)).card := by
  classical
  have hdeg : ∀ v : V, T.degree v ≠ 0 := by
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h2
    have hpos : 0 < T.minDegree :=
      @SimpleGraph.Preconnected.minDegree_pos_of_nontrivial V hnt _ _ _ hT.connected.preconnected
    intro v hv
    have := T.minDegree_le_degree v
    omega
  have hsum : ∑ v : V, ((T.degree v : ℤ)) = 2 * (T.edgeFinset.card : ℤ) := by
    have h := T.sum_degrees_eq_twice_card_edges
    rw [← Nat.cast_sum, h]
    push_cast
    ring
  have hcard : (T.edgeFinset.card : ℤ) + 1 = (Fintype.card V : ℤ) := by
    have h := hT.card_edgeFinset
    exact_mod_cast h
  have hkey : ∑ v : V, ((T.degree v : ℤ) - 2) = -2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum]
    linarith
  have hsplit : ∑ v : V, ((T.degree v : ℤ) - 2) =
      ∑ v : V, max 0 ((T.degree v : ℤ) - 2) - ∑ v : V, max 0 (2 - (T.degree v : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by omega
  have hpos : ((Finset.univ.filter (fun v => 3 ≤ T.degree v)).card : ℤ) ≤
      ∑ v : V, max 0 ((T.degree v : ℤ) - 2) := by
    have h2' : ∑ v ∈ Finset.univ.filter (fun v => 3 ≤ T.degree v), (1 : ℤ) ≤
        ∑ v ∈ Finset.univ.filter (fun v => 3 ≤ T.degree v),
          max 0 ((T.degree v : ℤ) - 2) := by
      refine Finset.sum_le_sum fun v hv => ?_
      have h3 : 3 ≤ T.degree v := (Finset.mem_filter.mp hv).2
      have h3' : (3 : ℤ) ≤ (T.degree v : ℤ) := by exact_mod_cast h3
      rw [max_eq_right (by omega : (0 : ℤ) ≤ (T.degree v : ℤ) - 2)]
      omega
    calc ((Finset.univ.filter (fun v => 3 ≤ T.degree v)).card : ℤ)
        = ∑ v ∈ Finset.univ.filter (fun v => 3 ≤ T.degree v), (1 : ℤ) := by simp
      _ ≤ _ := h2'
      _ ≤ ∑ v : V, max 0 ((T.degree v : ℤ) - 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun v _ _ => le_max_left 0 _)
  have hneg : ∑ v : V, max 0 (2 - (T.degree v : ℤ)) ≤
      ((Finset.univ.filter (fun v => T.degree v = 1)).card : ℤ) := by
    have hone : ∀ v : V, max 0 (2 - (T.degree v : ℤ)) = if T.degree v = 1 then (1 : ℤ) else 0 := by
      intro v
      have hv := hdeg v
      split_ifs with h1
      · rw [h1]; norm_num
      · rw [max_eq_left]
        have h2' : 2 ≤ T.degree v := by omega
        have h2'' : (2 : ℤ) ≤ (T.degree v : ℤ) := by exact_mod_cast h2'
        omega
    have hcalc : ∑ v : V, max 0 (2 - (T.degree v : ℤ)) =
        ((Finset.univ.filter (fun v => T.degree v = 1)).card : ℤ) := by
      rw [Finset.sum_congr rfl fun v _ => hone v, ← Finset.sum_filter]
      simp
    linarith [hcalc]
  have hfin : ((Finset.univ.filter (fun v => 3 ≤ T.degree v)).card : ℤ) ≤
      ((Finset.univ.filter (fun v => T.degree v = 1)).card : ℤ) := by
    linarith
  exact_mod_cast hfin

open Classical in
/-- **Terminal case of the Burton–Keane counting lemma.**  Let `T` be a tree on a finite
vertex set with at least two vertices and `N` a boundary set containing every vertex of
degree one.  Then at most `|N|` vertices have three or more branches meeting `N`.

The hypothesis "every leaf lies in `N`" is exactly the terminal state of the pruning
induction of `PROOF.md` §3; the pruning step itself (deleting a leaf that lies outside `N`
changes no branch count at any other vertex) is proved in `PROOF.md` §3 and is not
formalised here, so this is not the full counting lemma. -/
theorem tree_branchCount [Fintype V] [Nontrivial V] (T : SimpleGraph V) (N : Finset V)
    (hT : T.IsTree)
    (hN : ∀ v : V, T.degree v = 1 → v ∈ N) :
    (Finset.univ.filter (fun x => 3 ≤ branchCount T N x)).card ≤ N.card := by
  classical
  have h2 : 2 ≤ Fintype.card V := by have := Fintype.one_lt_card (α := V); omega
  refine le_trans (Finset.card_le_card ?_)
    (le_trans (card_degree_three_le_card_degree_one T hT h2) (Finset.card_le_card ?_))
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact le_trans hx (branchCount_le_degree T N x)
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact hN v hv


end BKCount
