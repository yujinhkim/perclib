/-
Accepted and independently rebuilt from Ultramath `smx54j170`, member `m7`.
Production review base `deb0ac22d0d6f02ea59b04ca385bde26cf2a619c`;
reviewed scratch source `.ultramath/smx54j170/m7/staging/` in
`PercLib/CriticalLRP/Correlation/Gladkov/FiniteDFS/HigherRouteGeometry/Basic.lean`.
-/

module

public import PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.RouteGeometry.Basic

/-!
# Directed four-point route geometry

Theorem II.3.1 of arXiv:2508.18808v1 (the deferred proof cited by Hutchcroft's
Lemma I.5.10) splits a shared exploration tree and two continuation paths into
forcing certificates for a three-point/two-point pair of events. This file
proves that certificate step when the shared tree is represented by a simple
path from `a` to `b`, with `y` the other retained terminal and `z` the terminal
found by the two continuation paths.

The two theorems `ordered_fourPoint_prefix_certificates` and
`ordered_fourPoint_suffix_certificates` cover respectively the cases in which
`y` is on the prefix through the second attachment and on the suffix from that
attachment. Their union in `fourPoint_certificates_of_order` covers every
position of `y` on the shared path. The certificates have the source's literal
`I ∩ J ⊆ Sᶜ` form; closed coordinates are not discarded.

This is a directed vdBK geometry component, not the full four-point square
inequality. Constructing the higher-depth-first-search routes, proving their
continuation/HK estimate, and summing all terminal/set partitions remain outside
this file. The simple-path scope is explicit; no claim is made for an arbitrary
shared tree.
-/

set_option autoImplicit false

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set

noncomputable section

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- An open walk supplies a forcing certificate on any set containing its edges. -/
theorem forcesOn_conn_of_walk_subset {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    {ω : Config V} {F : Set (Sym2 V)} (hp : ∀ e ∈ p.edges, e ∈ ω)
    (hsub : ∀ e ∈ p.edges, e ∈ F) : ForcesOn (conn u v) ω F := by
  intro η hη
  apply PercLib.Percolation.Bond.mem_conn_of_walk_edges p
  intro e he
  exact (hη e (hsub e he)).2 (hp e he)

/-- Two events forced by the same certificate are jointly forced by it. -/
theorem forcesOn_inter_of_same_certificate {ι : Type*} {A B : Set (Set ι)}
    {ω F : Set ι} (hA : ForcesOn A ω F) (hB : ForcesOn B ω F) :
    ForcesOn (A ∩ B) ω F := by
  intro η hη
  exact ⟨hA η hη, hB η hη⟩

/-- **Prefix four-point certificate.** The shared simple path is `a → b`, the
connectors are `z → v₁` in `σ` and `z → v₂` in `τ`, and `v₁` occurs before `v₂`.
If `y` occurs on the prefix through `v₂`, one certificate forces `{a,y,z}` to be
connected and the other forces `b ↔ z`. Their intersection avoids the revealed
set `S`. -/
theorem ordered_fourPoint_prefix_certificates {G : SimpleGraph V}
    {σ τ : Config V} {S : Finset (Sym2 V)} {a b y z v₁ v₂ : V}
    (p : G.Walk a b) (hp : p.IsPath)
    (hpσ : ∀ e ∈ p.edges, e ∈ σ) (hpτ : ∀ e ∈ p.edges, e ∈ τ)
    (q₁ : G.Walk z v₁) (q₂ : G.Walk z v₂)
    (h₁ : v₁ ∈ p.support) (h₂ : v₂ ∈ p.support) (hy : y ∈ p.support)
    (horder : v₁ ∈ (p.takeUntil v₂ h₂).support)
    (hyorder : y ∈ (p.takeUntil v₂ h₂).support)
    (hqσ : ∀ e ∈ q₁.edges, e ∈ σ) (hqτ : ∀ e ∈ q₂.edges, e ∈ τ)
    (hq₁ : ∀ e ∈ q₁.edges, e ∉ S) (hq₂ : ∀ e ∈ q₂.edges, e ∉ S) :
    ∃ I J : Set (Sym2 V),
      ForcesOn (conn a y ∩ conn a z) σ I ∧ ForcesOn (conn b z) τ J ∧
      I ∩ J ⊆ (S : Set (Sym2 V))ᶜ := by
  let pre := p.takeUntil v₁ h₁
  let py := p.takeUntil y hy
  let post := p.dropUntil v₂ h₂
  let w₁ := pre.append q₁.reverse
  let w₂ := post.reverse.append q₂.reverse
  let I : Set (Sym2 V) := (w₁.edges.toFinset : Set (Sym2 V)) ∪
    (py.edges.toFinset : Set (Sym2 V))
  let J : Set (Sym2 V) := (w₂.edges.toFinset : Set (Sym2 V))
  have hwσ : ∀ e ∈ w₁.edges, e ∈ σ := by
    intro e he
    simp only [w₁, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse,
      List.mem_append, List.mem_reverse] at he
    rcases he with he | he
    · exact hpσ e (p.edges_takeUntil_subset_edges h₁ he)
    · exact hqσ e he
  have hpyσ : ∀ e ∈ py.edges, e ∈ σ := by
    intro e he
    exact hpσ e (p.edges_takeUntil_subset_edges hy he)
  have hwτ : ∀ e ∈ w₂.edges, e ∈ τ := by
    intro e he
    simp only [w₂, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse,
      List.mem_append, List.mem_reverse] at he
    rcases he with he | he
    · exact hpτ e (p.edges_dropUntil_subset_edges h₂ he)
    · exact hqτ e he
  have hd := disjoint_edges_takeUntil_dropUntil_of_mem hp h₁ h₂ horder
  have hdY := disjoint_edges_takeUntil_dropUntil_of_mem hp hy h₂ hyorder
  have hY : ForcesOn (conn a y) σ I :=
    forcesOn_conn_of_walk_subset py hpyσ (fun e he => Set.mem_union_right _ (by simpa using he))
  have hZ : ForcesOn (conn a z) σ I :=
    forcesOn_conn_of_walk_subset w₁ hwσ (fun e he => Set.mem_union_left _ (by simpa using he))
  have hB : ForcesOn (conn b z) τ J :=
    forcesOn_conn_of_walk_subset w₂ hwτ (fun e he => by simpa [J] using he)
  refine ⟨I, J, forcesOn_inter_of_same_certificate hY hZ, hB, ?_⟩
  intro e he
  have heI : e ∈ w₁.edges ∨ e ∈ py.edges := by simpa [I] using he.1
  have heJ : e ∈ w₂.edges := by simpa [J] using he.2
  simp only [w₂, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse,
    List.mem_append, List.mem_reverse] at heJ
  change e ∉ S
  rcases heI with he₁ | heY
  · simp only [w₁, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse,
      List.mem_append, List.mem_reverse] at he₁
    rcases he₁ with he₁ | he₁
    · rcases heJ with heJ | heJ
      · exact (List.disjoint_left.1 hd he₁ heJ).elim
      · exact hq₂ e heJ
    · exact hq₁ e he₁
  · rcases heJ with heJ | heJ
    · exact (List.disjoint_left.1 hdY heY heJ).elim
    · exact hq₂ e heJ

/-- **Suffix four-point certificate.** Under the same ordered attachment
hypotheses, if `y` is on the suffix from `v₂`, the first certificate forces
`a ↔ z` and the second forces `{b,y,z}` to be connected. -/
theorem ordered_fourPoint_suffix_certificates {G : SimpleGraph V}
    {σ τ : Config V} {S : Finset (Sym2 V)} {a b y z v₁ v₂ : V}
    (p : G.Walk a b) (hp : p.IsPath)
    (hpσ : ∀ e ∈ p.edges, e ∈ σ) (hpτ : ∀ e ∈ p.edges, e ∈ τ)
    (q₁ : G.Walk z v₁) (q₂ : G.Walk z v₂)
    (h₁ : v₁ ∈ p.support) (h₂ : v₂ ∈ p.support)
    (horder : v₁ ∈ (p.takeUntil v₂ h₂).support)
    (hyorder : y ∈ (p.dropUntil v₂ h₂).support)
    (hqσ : ∀ e ∈ q₁.edges, e ∈ σ) (hqτ : ∀ e ∈ q₂.edges, e ∈ τ)
    (hq₁ : ∀ e ∈ q₁.edges, e ∉ S) (hq₂ : ∀ e ∈ q₂.edges, e ∉ S) :
    ∃ I J : Set (Sym2 V),
      ForcesOn (conn a z) σ I ∧ ForcesOn (conn b y ∩ conn b z) τ J ∧
      I ∩ J ⊆ (S : Set (Sym2 V))ᶜ := by
  let pre := p.takeUntil v₁ h₁
  let post := p.dropUntil v₂ h₂
  let w₁ := pre.append q₁.reverse
  let w₂ := post.reverse.append q₂.reverse
  have hwσ : ∀ e ∈ w₁.edges, e ∈ σ := by
    intro e he
    simp only [w₁, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse,
      List.mem_append, List.mem_reverse] at he
    rcases he with he | he
    · exact hpσ e (p.edges_takeUntil_subset_edges h₁ he)
    · exact hqσ e he
  have hwτ : ∀ e ∈ w₂.edges, e ∈ τ := by
    intro e he
    simp only [w₂, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse,
      List.mem_append, List.mem_reverse] at he
    rcases he with he | he
    · exact hpτ e (p.edges_dropUntil_subset_edges h₂ he)
    · exact hqτ e he
  have hyw : y ∈ w₂.support := by
    simp only [w₂, SimpleGraph.Walk.mem_support_append_iff,
      SimpleGraph.Walk.support_reverse, List.mem_reverse]
    exact Or.inl hyorder
  have hd := disjoint_edges_takeUntil_dropUntil_of_mem hp h₁ h₂ horder
  refine ⟨(w₁.edges.toFinset : Set (Sym2 V)), (w₂.edges.toFinset : Set (Sym2 V)),
    forcesOn_conn_of_walk w₁ hwσ, ?_, ?_⟩
  · apply forcesOn_inter_of_same_certificate
      (forcesOn_conn_of_walk_subset (w₂.takeUntil y hyw)
        (fun e he => hwτ e (w₂.edges_takeUntil_subset_edges hyw he))
        (fun e he => by simpa using w₂.edges_takeUntil_subset_edges hyw he))
    exact forcesOn_conn_of_walk w₂ hwτ
  · intro e he
    have he₁ : e ∈ w₁.edges := by simpa using he.1
    have he₂ : e ∈ w₂.edges := by simpa using he.2
    simp only [w₁, w₂, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse,
      List.mem_append, List.mem_reverse] at he₁ he₂
    change e ∉ S
    rcases he₁ with he₁ | he₁
    · rcases he₂ with he₂ | he₂
      · exact (List.disjoint_left.1 hd he₁ he₂).elim
      · exact hq₂ e he₂
    · exact hq₁ e he₁

/-- **Complete ordered path split.** For any retained terminal `y` on the
shared simple path, the two preceding theorems give a nontrivial four-point
certificate pair. The left alternative corresponds to `S₀ = {b}` in the source's
`τ(S₀ ∪ {z}) τ(A \ S₀)` summand after exchanging the two copies; the right
alternative corresponds to `S₀ = {a}`. The naming `S` here remains the revealed
edge set and is unrelated to that terminal partition. -/
theorem fourPoint_certificates_of_order {G : SimpleGraph V}
    {σ τ : Config V} {S : Finset (Sym2 V)} {a b y z v₁ v₂ : V}
    (p : G.Walk a b) (hp : p.IsPath)
    (hpσ : ∀ e ∈ p.edges, e ∈ σ) (hpτ : ∀ e ∈ p.edges, e ∈ τ)
    (q₁ : G.Walk z v₁) (q₂ : G.Walk z v₂)
    (h₁ : v₁ ∈ p.support) (h₂ : v₂ ∈ p.support) (hy : y ∈ p.support)
    (horder : v₁ ∈ (p.takeUntil v₂ h₂).support)
    (hqσ : ∀ e ∈ q₁.edges, e ∈ σ) (hqτ : ∀ e ∈ q₂.edges, e ∈ τ)
    (hq₁ : ∀ e ∈ q₁.edges, e ∉ S) (hq₂ : ∀ e ∈ q₂.edges, e ∉ S) :
    (∃ I J : Set (Sym2 V),
      ForcesOn (conn a y ∩ conn a z) σ I ∧ ForcesOn (conn b z) τ J ∧
      I ∩ J ⊆ (S : Set (Sym2 V))ᶜ) ∨
    (∃ I J : Set (Sym2 V),
      ForcesOn (conn a z) σ I ∧ ForcesOn (conn b y ∩ conn b z) τ J ∧
      I ∩ J ⊆ (S : Set (Sym2 V))ᶜ) := by
  have hy' : y ∈ ((p.takeUntil v₂ h₂).append (p.dropUntil v₂ h₂)).support := by
    rw [p.take_spec]
    exact hy
  rw [SimpleGraph.Walk.mem_support_append_iff] at hy'
  rcases hy' with hy' | hy'
  · exact Or.inl (ordered_fourPoint_prefix_certificates p hp hpσ hpτ q₁ q₂
      h₁ h₂ hy horder hy' hqσ hqτ hq₁ hq₂)
  · exact Or.inr (ordered_fourPoint_suffix_certificates p hp hpσ hpτ q₁ q₂
      h₁ h₂ horder hy' hqσ hqτ hq₁ hq₂)

omit [DecidableEq V] in
/-- **Order-free four-point path split.**  No attachment order is assumed.
Reversing the attachment order exchanges the two configurations and gives the
last two alternatives.  This is the four-occurrence union consumed by the
finite-tree vdBK inequality, with each occurrence retaining the exact joint
connection events and the literal complement-`S` condition. -/
theorem fourPoint_certificates {G : SimpleGraph V}
    {σ τ : Config V} {S : Finset (Sym2 V)} {a b y z v₁ v₂ : V}
    (p : G.Walk a b) (hp : p.IsPath)
    (hpσ : ∀ e ∈ p.edges, e ∈ σ) (hpτ : ∀ e ∈ p.edges, e ∈ τ)
    (q₁ : G.Walk z v₁) (q₂ : G.Walk z v₂)
    (h₁ : v₁ ∈ p.support) (h₂ : v₂ ∈ p.support) (hy : y ∈ p.support)
    (hqσ : ∀ e ∈ q₁.edges, e ∈ σ) (hqτ : ∀ e ∈ q₂.edges, e ∈ τ)
    (hq₁ : ∀ e ∈ q₁.edges, e ∉ S) (hq₂ : ∀ e ∈ q₂.edges, e ∉ S) :
    (∃ I J : Set (Sym2 V),
      ForcesOn (conn a y ∩ conn a z) σ I ∧ ForcesOn (conn b z) τ J ∧
      I ∩ J ⊆ (S : Set (Sym2 V))ᶜ) ∨
    (∃ I J : Set (Sym2 V),
      ForcesOn (conn a z) σ I ∧ ForcesOn (conn b y ∩ conn b z) τ J ∧
      I ∩ J ⊆ (S : Set (Sym2 V))ᶜ) ∨
    (∃ I J : Set (Sym2 V),
      ForcesOn (conn b z) σ I ∧ ForcesOn (conn a y ∩ conn a z) τ J ∧
      I ∩ J ⊆ (S : Set (Sym2 V))ᶜ) ∨
    (∃ I J : Set (Sym2 V),
      ForcesOn (conn b y ∩ conn b z) σ I ∧ ForcesOn (conn a z) τ J ∧
      I ∩ J ⊆ (S : Set (Sym2 V))ᶜ) := by
  classical
  rcases mem_takeUntil_or_mem_takeUntil_rev p h₁ h₂ with horder | horder
  · rcases fourPoint_certificates_of_order p hp hpσ hpτ q₁ q₂ h₁ h₂ hy horder
      hqσ hqτ hq₁ hq₂ with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases fourPoint_certificates_of_order p hp hpτ hpσ q₂ q₁ h₂ h₁ hy horder
      hqτ hqσ hq₂ hq₁ with h | h
    · obtain ⟨I, J, hI, hJ, hIJ⟩ := h
      refine Or.inr (Or.inr (Or.inl ⟨J, I, hJ, hI, ?_⟩))
      exact fun e he => hIJ ⟨he.2, he.1⟩
    · obtain ⟨I, J, hI, hJ, hIJ⟩ := h
      refine Or.inr (Or.inr (Or.inr ⟨J, I, hJ, hI, ?_⟩))
      exact fun e he => hIJ ⟨he.2, he.1⟩

omit [DecidableEq V] in
/-- The four literal decision-tree vdBK occurrences arising from attachment
order and terminal position on a simple shared path. -/
def fourPointPathVdbk (T : PercLib.GladkovAmalgam.FiniteTree (Sym2 V))
    (a b y z : V) : Set (Set (Sym2 V × Bool)) :=
  PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T (conn a y ∩ conn a z) (conn b z) ∪
  PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T (conn a z) (conn b y ∩ conn b z) ∪
  PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T (conn b z) (conn a y ∩ conn a z) ∪
  PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T (conn b y ∩ conn b z) (conn a z)

omit [DecidableEq V] in
/-- Actual shared-path/connector data give membership in the literal adaptive
vdBK union.  Here `S` is instantiated by the built set of the decision tree;
there is no replacement of `evalFirst` by an independent copy. -/
theorem mem_fourPointPathVdbk_of_connectors [Finite V]
    {G : SimpleGraph V} (T : PercLib.GladkovAmalgam.FiniteTree (Sym2 V))
    {ν : Set (Sym2 V × Bool)} {a b y z v₁ v₂ : V}
    (p : G.Walk a b) (hp : p.IsPath)
    (hpσ : ∀ e ∈ p.edges, e ∈ PercLib.GladkovAmalgam.copy false ν)
    (hpτ : ∀ e ∈ p.edges, e ∈ PercLib.GladkovAmalgam.FiniteTree.evalFirst T ν)
    (q₁ : G.Walk z v₁) (q₂ : G.Walk z v₂)
    (h₁ : v₁ ∈ p.support) (h₂ : v₂ ∈ p.support) (hy : y ∈ p.support)
    (hqσ : ∀ e ∈ q₁.edges, e ∈ PercLib.GladkovAmalgam.copy false ν)
    (hqτ : ∀ e ∈ q₂.edges, e ∈ PercLib.GladkovAmalgam.FiniteTree.evalFirst T ν)
    (hq₁ : ∀ e ∈ q₁.edges, e ∉ PercLib.GladkovAmalgam.FiniteTree.evalSet T ν)
    (hq₂ : ∀ e ∈ q₂.edges, e ∉ PercLib.GladkovAmalgam.FiniteTree.evalSet T ν) :
    ν ∈ fourPointPathVdbk T a b y z := by
  classical
  let _ := Fintype.ofFinite V
  let S : Finset (Sym2 V) :=
    (PercLib.GladkovAmalgam.FiniteTree.evalSet T ν).toFinset
  have hq₁S : ∀ e ∈ q₁.edges, e ∉ S := by simpa [S] using hq₁
  have hq₂S : ∀ e ∈ q₂.edges, e ∉ S := by simpa [S] using hq₂
  rcases fourPoint_certificates (S := S) p hp hpσ hpτ q₁ q₂ h₁ h₂ hy
    hqσ hqτ hq₁S hq₂S with h | h | h | h
  · obtain ⟨I, J, hI, hJ, hIJ⟩ := h
    refine Or.inl (Or.inl (Or.inl ⟨I, J, hI, hJ, ?_⟩))
    simpa [S] using hIJ
  · obtain ⟨I, J, hI, hJ, hIJ⟩ := h
    refine Or.inl (Or.inl (Or.inr ⟨I, J, hI, hJ, ?_⟩))
    simpa [S] using hIJ
  · obtain ⟨I, J, hI, hJ, hIJ⟩ := h
    refine Or.inl (Or.inr ⟨I, J, hI, hJ, ?_⟩)
    simpa [S] using hIJ
  · obtain ⟨I, J, hI, hJ, hIJ⟩ := h
    refine Or.inr ⟨I, J, hI, hJ, ?_⟩
    simpa [S] using hIJ

omit [DecidableEq V] in
/-- The finite-tree vdBK inequality bounds the entire four-occurrence path union
by twice the sum of its two distinct partition products.  This is the exact
probability estimate associated with the path geometry, not a four-point square
inequality by itself. -/
theorem fourPointPathVdbk_le [Finite (Sym2 V)]
    (T : PercLib.GladkovAmalgam.FiniteTree (Sym2 V))
    (hT : PercLib.GladkovAmalgam.FiniteTree.WellFormed T)
    (q : Sym2 V → unitInterval) (a b y z : V) :
    prodBernoulli (PercLib.GladkovAmalgam.twoProfile q) (fourPointPathVdbk T a b y z) ≤
      2 * (prodBernoulli q (conn a y ∩ conn a z) * prodBernoulli q (conn b z) +
        prodBernoulli q (conn a z) * prodBernoulli q (conn b y ∩ conn b z)) := by
  let μ := prodBernoulli (PercLib.GladkovAmalgam.twoProfile q)
  let A := prodBernoulli q (conn a y ∩ conn a z)
  let B := prodBernoulli q (conn b z)
  let C := prodBernoulli q (conn a z)
  let D := prodBernoulli q (conn b y ∩ conn b z)
  let O₁ := PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T (conn a y ∩ conn a z) (conn b z)
  let O₂ := PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T (conn a z) (conn b y ∩ conn b z)
  let O₃ := PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T (conn b z) (conn a y ∩ conn a z)
  let O₄ := PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T (conn b y ∩ conn b z) (conn a z)
  have h₁ : μ O₁ ≤ A * B := by
    exact PercLib.GladkovAmalgam.FiniteTree.prodBernoulli_finiteTree_vdbk T hT q
      ((isUpperSet_conn a y).inter (isUpperSet_conn a z)) (isUpperSet_conn b z)
  have h₂ : μ O₂ ≤ C * D := by
    exact PercLib.GladkovAmalgam.FiniteTree.prodBernoulli_finiteTree_vdbk T hT q
      (isUpperSet_conn a z) ((isUpperSet_conn b y).inter (isUpperSet_conn b z))
  have h₃ : μ O₃ ≤ A * B := by
    calc
      μ O₃ ≤ B * A :=
        PercLib.GladkovAmalgam.FiniteTree.prodBernoulli_finiteTree_vdbk T hT q
          (isUpperSet_conn b z) ((isUpperSet_conn a y).inter (isUpperSet_conn a z))
      _ = A * B := mul_comm _ _
  have h₄ : μ O₄ ≤ C * D := by
    calc
      μ O₄ ≤ D * C :=
        PercLib.GladkovAmalgam.FiniteTree.prodBernoulli_finiteTree_vdbk T hT q
          ((isUpperSet_conn b y).inter (isUpperSet_conn b z)) (isUpperSet_conn a z)
      _ = C * D := mul_comm _ _
  change μ (O₁ ∪ O₂ ∪ O₃ ∪ O₄) ≤ 2 * (A * B + C * D)
  calc
    μ (O₁ ∪ O₂ ∪ O₃ ∪ O₄) ≤ μ (O₁ ∪ O₂ ∪ O₃) + μ O₄ := measure_union_le _ _
    _ ≤ (μ (O₁ ∪ O₂) + μ O₃) + μ O₄ := add_le_add (measure_union_le _ _) (le_refl _)
    _ ≤ ((μ O₁ + μ O₂) + μ O₃) + μ O₄ :=
      add_le_add (add_le_add (measure_union_le _ _) (le_refl _)) (le_refl _)
    _ ≤ ((A * B + C * D) + A * B) + C * D :=
      add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄
    _ = 2 * (A * B + C * D) := by ring

/-- A concrete non-vacuity check: the shared path is `0-1-2-3` on the ray,
both missing-terminal connectors are empty at `1`, and the retained terminal is
`2`.  Empty continuation arms are retained explicitly, as in the source. -/
example : True := by
  have h01 : (SimpleGraph.hasse ℕ).Adj 0 1 := by simp
  have h12 : (SimpleGraph.hasse ℕ).Adj 1 2 := by simp
  have h23 : (SimpleGraph.hasse ℕ).Adj 2 3 := by simp
  let p : (SimpleGraph.hasse ℕ).Walk 0 3 := .cons h01 (.cons h12 (.cons h23 .nil))
  have hp : p.IsPath := by
    simp [p, SimpleGraph.Walk.isPath_def]
  have h := fourPoint_certificates
    (σ := (Set.univ : Config ℕ)) (τ := (Set.univ : Config ℕ))
    (S := p.edges.toFinset) (a := 0) (b := 3) (y := 2) (z := 1)
    (v₁ := 1) (v₂ := 1) (q₁ := .nil) (q₂ := .nil) p hp
    (fun _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _)
    (by simp [p]) (by simp [p]) (by simp [p])
    (by simp) (by simp) (by simp) (by simp)
  rcases h with _ | _ | _ | _ <;> trivial

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.forcesOn_conn_of_walk_subset
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.forcesOn_inter_of_same_certificate
#print axioms
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.ordered_fourPoint_prefix_certificates
#print axioms
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.ordered_fourPoint_suffix_certificates
#print axioms
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.fourPoint_certificates_of_order
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.fourPoint_certificates
#print axioms
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.mem_fourPointPathVdbk_of_connectors
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.fourPointPathVdbk_le
