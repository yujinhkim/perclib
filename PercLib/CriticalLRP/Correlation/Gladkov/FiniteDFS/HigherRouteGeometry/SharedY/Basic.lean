/-
Accepted and independently rebuilt from Ultramath `smx55p1yd`, member `m5`.
Production review base `deb0ac22d0d6f02ea59b04ca385bde26cf2a619c`;
current integration base `d815821c3bab8ba642a7df757c35b6f3bf54bcc9`.
Reviewed scratch sources in `.ultramath/smx55p1yd/m5/`.
-/

module

public import PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.HigherRouteGeometry.Basic

/-!
# A shared-Y four-point route certificate

This module treats one non-path case of the deterministic geometry in the proof of
Theorem II.3.1 of arXiv:2508.18808v1, cited by Lemma I.5.10 of
arXiv:2508.18807v1.  A `SimpleSharedY` consists of a simple spine `a → b` and a
simple arm `c → y` whose vertex sets have only their attachment `c` in common.
The first continuation from `z` attaches to the spine and the second attaches to
the arm.

Under these hypotheses we construct a certificate for `a ↔ b` and `a ↔ z` in the
first configuration and a certificate for `y ↔ z` in the adaptive configuration.
Their intersection is contained in the complement of the revealed set.  This is
the terminal partition with `S₀ = {y}` in display (II.3.5), a case not included in
the accepted simple-shared-path union.

## Provenance and scope

The source text was checked against the versioned paper-II HTML, Theorem II.3.1
and its proof through (II.3.5), and the supplied paper-I `paper-tex.txt` at Lemma
I.5.10.  The implementation is original to `smx55p1yd/m5` and uses only the
accepted production definitions and vdBK theorem.  It is a geometric and
valuation component, not a higher-DFS construction, a continuation/HK estimate,
a proof for arbitrary shared trees, or the four-point square inequality.
-/

set_option autoImplicit false

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set

noncomputable section

variable {V : Type*} [DecidableEq V]

/-- A genuinely branching shared exploration tree, presented as a simple spine
and a simple arm.  The arm starts at a vertex of the spine, and no other vertex
is common to their supports.  In particular, their union is a Y-shaped tree,
with degenerate spine or arm permitted in the general definition. -/
structure SimpleSharedY (G : SimpleGraph V) (a b c y : V) where
  /-- The path containing the two terminals in the three-point event. -/
  spine : G.Walk a b
  /-- Simplicity of the spine. -/
  spine_isPath : spine.IsPath
  /-- The path from the branch point to the remaining retained terminal. -/
  arm : G.Walk c y
  /-- Simplicity of the arm. -/
  arm_isPath : arm.IsPath
  /-- The arm is attached to the spine. -/
  attach : c ∈ spine.support
  /-- The spine and arm have no other common vertex. -/
  common_eq : ∀ w, w ∈ spine.support → w ∈ arm.support → w = c

omit [DecidableEq V] in
/-- If two walks have only `c` as a possible common support vertex, then their
edge lists are disjoint: a common edge would make both endpoints common support
vertices and hence would be a loop. -/
theorem disjoint_edges_of_common_support_eq {G : SimpleGraph V} {a b c y : V}
    {p : G.Walk a b} {r : G.Walk c y}
    (h : ∀ w, w ∈ p.support → w ∈ r.support → w = c) :
    p.edges.Disjoint r.edges := by
  rw [List.disjoint_left]
  intro e hep her
  induction e using Sym2.inductionOn with
  | _ u v =>
      have hu : u = c := h u (p.fst_mem_support_of_mem_edges hep)
        (r.fst_mem_support_of_mem_edges her)
      have hv : v = c := h v (p.snd_mem_support_of_mem_edges hep)
        (r.snd_mem_support_of_mem_edges her)
      subst u
      subst v
      exact (p.adj_of_mem_edges hep).ne rfl

omit [DecidableEq V] in
/-- The spine and arm of a simple shared Y are edge-disjoint. -/
theorem SimpleSharedY.edges_disjoint {G : SimpleGraph V} {a b c y : V}
    (H : SimpleSharedY G a b c y) : H.spine.edges.Disjoint H.arm.edges :=
  disjoint_edges_of_common_support_eq H.common_eq

omit [DecidableEq V] in
/-- **Ordered shared-Y certificate.**  The first off-`S` continuation `q₁`
connects `z` to the spine, and the second continuation `q₂` connects `z` to the
arm.  The displayed certificates force the joint three-point event in `σ` and
the remaining two-point event in `τ`.  Their intersection avoids the revealed
set `S`, including when the two connectors share an edge. -/
theorem sharedY_spine_arm_certificates {G : SimpleGraph V}
    {σ τ : Config V} {S : Set (Sym2 V)} {a b c y z v₁ v₂ : V}
    (H : SimpleSharedY G a b c y)
    (hpσ : ∀ e ∈ H.spine.edges, e ∈ σ) (hrτ : ∀ e ∈ H.arm.edges, e ∈ τ)
    (q₁ : G.Walk z v₁) (q₂ : G.Walk z v₂)
    (h₁ : v₁ ∈ H.spine.support) (h₂ : v₂ ∈ H.arm.support)
    (hqσ : ∀ e ∈ q₁.edges, e ∈ σ) (hqτ : ∀ e ∈ q₂.edges, e ∈ τ)
    (hq₁ : ∀ e ∈ q₁.edges, e ∉ S) (hq₂ : ∀ e ∈ q₂.edges, e ∉ S) :
    ∃ I J : Set (Sym2 V),
      ForcesOn (conn a b ∩ conn a z) σ I ∧ ForcesOn (conn y z) τ J ∧
      I ∩ J ⊆ Sᶜ := by
  classical
  let w₁ := (H.spine.takeUntil v₁ h₁).append q₁.reverse
  let w₂ := (H.arm.dropUntil v₂ h₂).reverse.append q₂.reverse
  let I : Set (Sym2 V) := (H.spine.edges.toFinset : Set (Sym2 V)) ∪
    (q₁.edges.toFinset : Set (Sym2 V))
  let J : Set (Sym2 V) := (w₂.edges.toFinset : Set (Sym2 V))
  have hwσ : ∀ e ∈ w₁.edges, e ∈ σ := by
    intro e he
    simp only [w₁, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse,
      List.mem_append, List.mem_reverse] at he
    rcases he with he | he
    · exact hpσ e (H.spine.edges_takeUntil_subset_edges h₁ he)
    · exact hqσ e he
  have hwτ : ∀ e ∈ w₂.edges, e ∈ τ := by
    intro e he
    simp only [w₂, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse,
      List.mem_append, List.mem_reverse] at he
    rcases he with he | he
    · exact hrτ e (H.arm.edges_dropUntil_subset_edges h₂ he)
    · exact hqτ e he
  have hAB : ForcesOn (conn a b) σ I :=
    forcesOn_conn_of_walk_subset H.spine hpσ
      (fun e he => Set.mem_union_left _ (by simpa using he))
  have hAZ : ForcesOn (conn a z) σ I := by
    apply forcesOn_conn_of_walk_subset w₁ hwσ
    intro e he
    simp only [w₁, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse,
      List.mem_append, List.mem_reverse] at he
    rcases he with he | he
    · exact Set.mem_union_left _
        (by simpa using H.spine.edges_takeUntil_subset_edges h₁ he)
    · exact Set.mem_union_right _ (by simpa using he)
  have hYZ : ForcesOn (conn y z) τ J :=
    forcesOn_conn_of_walk_subset w₂ hwτ (fun e he => by simpa [J] using he)
  refine ⟨I, J, forcesOn_inter_of_same_certificate hAB hAZ, hYZ, ?_⟩
  intro e he
  have heI : e ∈ H.spine.edges ∨ e ∈ q₁.edges := by simpa [I] using he.1
  have heJ : e ∈ w₂.edges := by simpa [J] using he.2
  simp only [w₂, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse,
    List.mem_append, List.mem_reverse] at heJ
  change e ∉ S
  rcases heI with heP | heQ₁
  · rcases heJ with heR | heQ₂
    · exact (List.disjoint_left.1 H.edges_disjoint heP
        (H.arm.edges_dropUntil_subset_edges h₂ heR)).elim
    · exact hq₂ e heQ₂
  · exact hq₁ e heQ₁

omit [DecidableEq V] in
/-- Actual shared-Y and connector data give membership in the literal adaptive
vdBK event for the `S₀ = {y}` terminal partition.  Both continuation paths are
present, the second certificate is evaluated in `evalFirst T ν`, and the exact
complement-`evalSet T ν` condition is retained. -/
theorem mem_sharedY_vdbk_of_connectors {G : SimpleGraph V}
    (T : PercLib.GladkovAmalgam.FiniteTree (Sym2 V))
    {ν : Set (Sym2 V × Bool)} {a b c y z v₁ v₂ : V}
    (H : SimpleSharedY G a b c y)
    (hpσ : ∀ e ∈ H.spine.edges, e ∈ PercLib.GladkovAmalgam.copy false ν)
    (hrτ : ∀ e ∈ H.arm.edges,
      e ∈ PercLib.GladkovAmalgam.FiniteTree.evalFirst T ν)
    (q₁ : G.Walk z v₁) (q₂ : G.Walk z v₂)
    (h₁ : v₁ ∈ H.spine.support) (h₂ : v₂ ∈ H.arm.support)
    (hqσ : ∀ e ∈ q₁.edges, e ∈ PercLib.GladkovAmalgam.copy false ν)
    (hqτ : ∀ e ∈ q₂.edges,
      e ∈ PercLib.GladkovAmalgam.FiniteTree.evalFirst T ν)
    (hq₁ : ∀ e ∈ q₁.edges,
      e ∉ PercLib.GladkovAmalgam.FiniteTree.evalSet T ν)
    (hq₂ : ∀ e ∈ q₂.edges,
      e ∉ PercLib.GladkovAmalgam.FiniteTree.evalSet T ν) :
    ν ∈ PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T
      (conn a b ∩ conn a z) (conn y z) := by
  exact sharedY_spine_arm_certificates H hpσ hrτ q₁ q₂ h₁ h₂
    hqσ hqτ hq₁ hq₂

omit [DecidableEq V] in
/-- The exact probability valuation of the ordered shared-Y occurrence.  The
first factor is the probability of the joint event `a ↔ b` and `a ↔ z`; no
illegitimate factorization of that three-point event is performed. -/
theorem sharedY_vdbk_le [Finite (Sym2 V)]
    (T : PercLib.GladkovAmalgam.FiniteTree (Sym2 V))
    (hT : PercLib.GladkovAmalgam.FiniteTree.WellFormed T)
    (q : Sym2 V → unitInterval) (a b y z : V) :
    prodBernoulli (PercLib.GladkovAmalgam.twoProfile q)
        (PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T
          (conn a b ∩ conn a z) (conn y z)) ≤
      prodBernoulli q (conn a b ∩ conn a z) * prodBernoulli q (conn y z) :=
  PercLib.GladkovAmalgam.FiniteTree.prodBernoulli_finiteTree_vdbk T hT q
    ((isUpperSet_conn a b).inter (isUpperSet_conn a z)) (isUpperSet_conn y z)

/-- A concrete non-vacuity check on the complete graph with five vertices.  The
shared tree has spine `0-1-2` and nonempty arm `1-3`.  Both continuations from
`4` are also nonempty, and the revealed set contains all shared-tree edges. -/
example : True := by
  let G := SimpleGraph.completeGraph (Fin 5)
  let p : G.Walk 0 2 := .cons (show G.Adj 0 1 by simp [G])
    (.cons (show G.Adj 1 2 by simp [G]) .nil)
  let r : G.Walk 1 3 := .cons (show G.Adj 1 3 by simp [G]) .nil
  let q₁ : G.Walk 4 1 := .cons (show G.Adj 4 1 by simp [G]) .nil
  let q₂ : G.Walk 4 3 := .cons (show G.Adj 4 3 by simp [G]) .nil
  let H : SimpleSharedY G 0 2 1 3 :=
    { spine := p
      spine_isPath := by simp [p, SimpleGraph.Walk.isPath_def]
      arm := r
      arm_isPath := by simp [r, SimpleGraph.Walk.isPath_def]
      attach := by simp [p]
      common_eq := by
        intro w hwp hwr
        have hwp' : w = 0 ∨ w = 1 ∨ w = 2 := by simpa [p] using hwp
        have hwr' : w = 1 ∨ w = 3 := by simpa [r] using hwr
        rcases hwp' with rfl | rfl | rfl
        · simp at hwr'
        · rfl
        · simp at hwr' }
  let S : Set (Sym2 (Fin 5)) := (p.edges.toFinset : Set (Sym2 (Fin 5))) ∪
    (r.edges.toFinset : Set (Sym2 (Fin 5)))
  have hq₁ : ∀ e ∈ q₁.edges, e ∉ S := by
    intro e he
    simp [q₁] at he
    subst e
    simp [S, p, r]
  have hq₂ : ∀ e ∈ q₂.edges, e ∉ S := by
    intro e he
    simp [q₂] at he
    subst e
    simp [S, p, r]
  have h := sharedY_spine_arm_certificates
    (σ := (Set.univ : Config (Fin 5))) (τ := (Set.univ : Config (Fin 5)))
    (S := S) H (fun _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _) q₁ q₂
    (by simp [H, p]) (by simp [H, r]) (by simp) (by simp) hq₁ hq₂
  rcases h with ⟨I, J, hI, hJ, hIJ⟩
  trivial

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.disjoint_edges_of_common_support_eq
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.SimpleSharedY.edges_disjoint
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.sharedY_spine_arm_certificates
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.mem_sharedY_vdbk_of_connectors
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.sharedY_vdbk_le
