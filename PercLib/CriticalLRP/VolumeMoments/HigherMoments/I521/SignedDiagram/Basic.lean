/-
Integrated from member packet `smx9hs04l/m8` after coordinator source review
and independent strict compilation. Detailed source mappings are retained in
the batch documentation. This is PARTIAL support, not a FULL promotion.
-/
module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I521.SignedDiagram.Defs

/-!
# Exact signed non-plane and root-cut identities

Two finite identities are proved without integrability hypotheses.  First,
ordered and non-plane presentations differ by exactly `2^(n-1)`, with no change
of sign and no infinity/extended-real coercion.  Second, the root-cutting
bijection for fully labelled plane trees lifts to the signed continuum
integrals.  The latter is a reindexing theorem only: identifying a cut term
with a product of two lower-order source coefficients still requires the
appropriate change of product measure and real integrability.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory Finset
open scoped BigOperators

namespace PercLib.CriticalLRP.I521.SignedDiagram

open PercLib.CriticalLRP.TreeExpansion

variable {E : Type*} [MeasurableSpace E]
variable (μ : Measure E) (G : E → E → ℝ)

/-- Child swaps preserve a signed subtree weight.  This uses only commutativity
of real multiplication; no positivity or integrability premise is introduced. -/
theorem subtreeWeight_eq_of_mem_swapFiber {α : Type*} [DecidableEq α]
    (φ : α → E → ℝ) (t : RTree α) : ∀ {t' : RTree α}, t' ∈ RTree.swapFiber t →
      ∀ (x : α → E) (v : E), subtreeWeight μ G φ t' x v =
        subtreeWeight μ G φ t x v := by
  classical
  induction t with
  | leaf a =>
      intro t' h x v
      rw [RTree.swapFiber_leaf, Finset.mem_singleton] at h
      subst t'
      rfl
  | node l r ihl ihr =>
      intro t' h x v
      rw [RTree.swapFiber_node] at h
      rcases Finset.mem_union.mp h with h | h
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨hl, hr⟩ := Finset.mem_product.mp hp
        simp only [subtreeWeight_node]
        exact integral_congr_ae (Filter.Eventually.of_forall fun w => by
          dsimp only
          rw [ihl hl x w, ihr hr x w])
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
        simp only [subtreeWeight_node]
        exact integral_congr_ae (Filter.Eventually.of_forall fun w => by
          dsimp only
          rw [ihl h1 x w, ihr h2 x w]
          ring)

section Rooted

variable {n : ℕ} [Zero E]

/-- A signed source diagram depends only on its non-plane child-swap class. -/
theorem treeDiagram_eq_of_mem_swapFiber (φ : Fin n → E → ℝ)
    {t t' : RTree (Fin n)} (h : t' ∈ RTree.swapFiber t) :
    treeDiagram μ G φ t' = treeDiagram μ G φ t := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x =>
    subtreeWeight_eq_of_mem_swapFiber μ G φ t h x 0

/-- Exact ordered/non-plane reconciliation for signed real source diagrams.
The index set on the right is literally `RTree.swapOrbits (Fin n)`, not a
positive-coefficient replacement. -/
theorem planeLabelledDiagramSum_eq (φ : Fin n → E → ℝ) :
    planeLabelledDiagramSum μ G φ =
      (2 : ℝ) ^ (n - 1) * sourceClassDiagramSum μ G φ := by
  classical
  have h := RTree.sum_LT_eq_two_pow_mul_sum_transversal
    (α := Fin n) (fun t => treeDiagram μ G φ t)
    (fun t t' ht => treeDiagram_eq_of_mem_swapFiber μ G φ ht)
  rw [RTree.sum_transversal_eq_sum_orbits] at h
  simpa only [planeLabelledDiagramSum, sourceClassDiagramSum,
    Fintype.card_fin] using h

/-- The same identity with the chosen transversal as the non-plane index. -/
theorem planeLabelledDiagramSum_eq_transversal (φ : Fin n → E → ℝ) :
    planeLabelledDiagramSum μ G φ =
      (2 : ℝ) ^ (n - 1) *
        ∑ t ∈ RTree.transversal (Fin n), treeDiagram μ G φ t := by
  rw [planeLabelledDiagramSum_eq, sourceClassDiagramSum,
    RTree.sum_transversal_eq_sum_orbits]

end Rooted

section RootCut

variable {α : Type*} [Fintype α] [DecidableEq α] [Zero E] {n : ℕ}

/-- The full signed plane sum on a finite label set `Z` is the sum over all
ordered root cuts `(A, Z \ A)`.  The witness is production's actual `RootCut`
bijection, evaluated on the new real continuum diagrams. -/
theorem sum_rootCutTerm_powerset (φ : α → E → ℝ) (Z : Finset α)
    (hZ : 2 ≤ Z.card) :
    (∑ A ∈ Z.powerset, ∑ p : LTon α A × LTon α (Z \ A),
        rootCutTerm μ G φ Z A p) =
      ∑ t : LTon α Z, positionIntegral μ G φ t.1 := by
  classical
  calc
    (∑ A ∈ Z.powerset, ∑ p : LTon α A × LTon α (Z \ A),
        rootCutTerm μ G φ Z A p) =
        ∑ A : {A : Finset α // A ∈ Z.powerset},
          ∑ p : LTon α A.1 × LTon α (Z \ A.1),
            rootCutTerm μ G φ Z A.1 p :=
      Finset.sum_subtype (p := fun A : Finset α => A ∈ Z.powerset) Z.powerset
        (fun A => Iff.rfl)
        (fun A => ∑ p : LTon α A × LTon α (Z \ A), rootCutTerm μ G φ Z A p)
    _ = ∑ x : RootCut (α := α) Z,
        positionIntegral μ G φ (.node x.2.1.1 x.2.2.1) := by
      simpa only [rootCutTerm] using
        (Fintype.sum_sigma (fun x : RootCut (α := α) Z =>
          positionIntegral μ G φ (.node x.2.1.1 x.2.2.1))).symm
    _ = ∑ t : LTon α Z, positionIntegral μ G φ t.1 :=
      Fintype.sum_bijective
        (fun p : RootCut (α := α) Z =>
          mkNode (Finset.mem_powerset.mp p.1.2) p.2.1 p.2.2)
        ⟨RootCut_injective, RootCut_surjective hZ⟩
        (fun p => positionIntegral μ G φ (.node p.2.1.1 p.2.2.1))
        (fun t => positionIntegral μ G φ t.1) (fun p => rfl)

/-- Non-plane form of the root-cut identity on `n` labelled leaves.  This is an
exact identity between signed real numbers.  In particular it remains valid when
the non-plane coefficient is zero or negative. -/
theorem two_pow_mul_sourceClassDiagramSum_eq_rootCuts (φ : Fin n → E → ℝ)
    (hn : 2 ≤ n) :
    (2 : ℝ) ^ (n - 1) * sourceClassDiagramSum μ G φ =
      ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset,
        ∑ p : LTon (Fin n) A × LTon (Fin n) (Finset.univ \ A),
          rootCutTerm μ G φ Finset.univ A p := by
  rw [← planeLabelledDiagramSum_eq, sum_rootCutTerm_powerset μ G φ _ (by simpa)]
  unfold planeLabelledDiagramSum treeDiagram
  have h := Fintype.sum_equiv (Real.ltonUnivEquivLT (Fin n))
    (fun t : LTon (Fin n) Finset.univ => positionIntegral μ G φ t.1)
    (fun t : RTree.LT (Fin n) => positionIntegral μ G φ t.1) (fun _ => rfl)
  exact h.symm

end RootCut

end PercLib.CriticalLRP.I521.SignedDiagram
