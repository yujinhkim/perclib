/-
Integrated from member packet `smx9hs04l/m8` after coordinator source review
and independent strict compilation. Detailed source mappings are retained in
the batch documentation. This is PARTIAL support, not a FULL promotion.
-/
module

public import Mathlib
public import PercLib.CriticalLRP.TreeExpansion.AtlasRealization.OrbitCount.Transversal
public import PercLib.CriticalLRP.TreeExpansion.TreeSumRecursionFull

/-!
# Signed non-plane continuum source-tree diagrams for Theorem I.5.21

The source trees of Theorem I.5.21 are non-plane labelled trees. A plane
presentation is an `RTree (Fin n)` after deleting the root leaf `0` and
suppressing its degree-two neighbour. This file keeps the same
`RTree.swapOrbits` index as `I111.sourceClassDiagramSum`, but gives the leaf
weights and the Green kernel their actual real (hence signed) values.

No excursion measure `N` and no percolation moment identity is constructed here.
The root-cut decomposition in `I521.Basic` is purely combinatorial and exact;
analytic factorization of its real integrals is a separate input.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace PercLib.CriticalLRP.I521.SignedDiagram

open PercLib.CriticalLRP.TreeExpansion

variable {E : Type*} [MeasurableSpace E]
variable (μ : Measure E) (G : E → E → ℝ)

/-- Real-valued weight of a rooted subtree, including the edge from its root to
the supplied parent position. Only labelled leaves carry a test function;
internal vertices carry weight one, as required by Theorem I.5.21. -/
def subtreeWeight (μ : Measure E) (G : E → E → ℝ)
    {α : Type*} (φ : α → E → ℝ) :
    RTree α → (α → E) → E → ℝ
  | .leaf a, x, v => G v (x a) * φ a (x a)
  | .node l r, x, v => ∫ w, G v w * subtreeWeight μ G φ l x w *
      subtreeWeight μ G φ r x w ∂μ

@[simp] theorem subtreeWeight_leaf {α : Type*} (φ : α → E → ℝ)
    (a : α) (x : α → E) (v : E) :
    subtreeWeight μ G φ (.leaf a) x v = G v (x a) * φ a (x a) := rfl

@[simp] theorem subtreeWeight_node {α : Type*} (φ : α → E → ℝ)
    (l r : RTree α) (x : α → E) (v : E) :
    subtreeWeight μ G φ (.node l r) x v =
      ∫ w, G v w * subtreeWeight μ G φ l x w *
        subtreeWeight μ G φ r x w ∂μ := rfl

section Rooted

variable {n : ℕ} [Zero E]

/-- Integral of one signed tree weight over its labelled position space. -/
def positionIntegral (μ : Measure E) (G : E → E → ℝ)
    {α : Type*} [Fintype α] (φ : α → E → ℝ) (t : RTree α) : ℝ :=
  ∫ x, subtreeWeight μ G φ t x 0 ∂Measure.pi (fun _ : α => μ)

/-- One plane presentation of a signed source diagram. The deleted root leaf is
pinned at zero and the other labelled leaf positions are integrated with product
measure. -/
def treeDiagram (μ : Measure E) (G : E → E → ℝ)
    (φ : Fin n → E → ℝ) (t : RTree (Fin n)) : ℝ :=
  positionIntegral μ G φ t

/-- The signed sum over plane labelled source trees. -/
def planeLabelledDiagramSum (μ : Measure E) (G : E → E → ℝ)
    (φ : Fin n → E → ℝ) : ℝ :=
  ∑ t : RTree.LT (Fin n), treeDiagram μ G φ t.1

/-- The signed sum over the same non-plane child-swap classes used by
`I111.sourceClassDiagramSum`. No nonnegative or positive-coefficient surrogate
class is introduced. -/
def sourceClassDiagramSum (μ : Measure E) (G : E → E → ℝ)
    (φ : Fin n → E → ℝ) : ℝ :=
  ∑ S ∈ (RTree.swapOrbits (Fin n)).attach,
    treeDiagram μ G φ (RTree.orbitRep (Fin n) S)

/-- A root-cut term on a prescribed finite leaf set. The test and integration
space remain the global ones, so joining the two subtrees does not silently
change any leaf coordinate. -/
def rootCutTerm (μ : Measure E) (G : E → E → ℝ)
    {α : Type*} [Fintype α] [DecidableEq α]
    (φ : α → E → ℝ) (Z A : Finset α)
    (p : LTon α A × LTon α (Z \ A)) : ℝ :=
  positionIntegral μ G φ (.node p.1.1 p.2.1)

end Rooted

end PercLib.CriticalLRP.I521.SignedDiagram
