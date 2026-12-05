/-
Source-exact arbitrary-tree vertex coordinates for Hutchcroft, Lemma I.5.36.
-/
module
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I521.SignedDiagram.Defs
public import PercLib.CriticalLRP.LevyAnalysis.I536.LeafWeighted

/-!
# Recursive vertex charts for signed canonical diagrams

Every vertex of a rooted binary source tree carries one edge increment. The chart sends
an assignment of positions to those increments; the supplied parent position is used at
the root (or at the unique vertex of a leaf). Leaf tests are evaluated at leaf positions
and no weight or support condition is inserted at an internal vertex.
-/

@[expose] public section

namespace PercLib.CriticalLRP.I536.VertexChart

open MeasureTheory
open scoped BigOperators
open PercLib.CriticalLRP.TreeExpansion

set_option autoImplicit false

/-- Embed a leaf position among all vertex positions of a rooted binary tree. -/
def leafVertex {α : Type*} : (t : RTree α) → RTree.LeafPos t → RTree.Pos t
  | .leaf _, _ => PUnit.unit
  | .node _ _, Sum.inl q => Sum.inl (leafVertex _ q)
  | .node _ _, Sum.inr q => Sum.inr (Sum.inl (leafVertex _ q))

@[simp] theorem leafVertex_node_inl {α : Type*} {l r : RTree α}
    (q : RTree.LeafPos l) :
    leafVertex (.node l r) (Sum.inl q) = Sum.inl (leafVertex l q) := rfl

@[simp] theorem leafVertex_node_inr {α : Type*} {l r : RTree α}
    (q : RTree.LeafPos r) :
    leafVertex (.node l r) (Sum.inr q) = Sum.inr (Sum.inl (leafVertex r q)) := rfl

/-- The root internal vertex of a nontrivial rooted binary tree. -/
def rootVertex {α : Type*} (l r : RTree α) : RTree.Pos (.node l r) :=
  Sum.inr (Sum.inr PUnit.unit)

/-- Positions-to-edge-increments chart on the intrinsic vertex type. At a node the
new root increment is supplied last, while the two child charts use the new root
position as their parent position. -/
def vertexChart {α E : Type*} [Sub E] : (t : RTree α) →
    E → (RTree.Pos t → E) → RTree.Pos t → E
  | .leaf _, v, x, _ => v - x PUnit.unit
  | .node _ _, _, x, Sum.inl q =>
      vertexChart _ (x (rootVertex _ _)) (fun a => x (Sum.inl a)) q
  | .node _ _, _, x, Sum.inr (Sum.inl q) =>
      vertexChart _ (x (rootVertex _ _)) (fun a => x (Sum.inr (Sum.inl a))) q
  | .node _ _, v, x, Sum.inr (Sum.inr _) => v - x (rootVertex _ _)

@[simp] theorem vertexChart_leaf {α E : Type*} [Sub E] (a : α) (v : E)
    (x : RTree.Pos (.leaf a) → E) (q : RTree.Pos (.leaf a)) :
    vertexChart (.leaf a) v x q = v - x PUnit.unit := rfl

@[simp] theorem vertexChart_node_inl {α E : Type*} [Sub E] {l r : RTree α}
    (_v : E) (x : RTree.Pos (.node l r) → E) (q : RTree.Pos l) :
    vertexChart (.node l r) _v x (Sum.inl q) =
      vertexChart l (x (rootVertex l r)) (fun a => x (Sum.inl a)) q := rfl

@[simp] theorem vertexChart_node_inr_inl {α E : Type*} [Sub E] {l r : RTree α}
    (_v : E) (x : RTree.Pos (.node l r) → E) (q : RTree.Pos r) :
    vertexChart (.node l r) _v x (Sum.inr (Sum.inl q)) =
      vertexChart r (x (rootVertex l r)) (fun a => x (Sum.inr (Sum.inl a))) q := rfl

@[simp] theorem vertexChart_node_root {α E : Type*} [Sub E] {l r : RTree α}
    (v : E) (x : RTree.Pos (.node l r) → E) (q : PUnit) :
    vertexChart (.node l r) v x (Sum.inr (Sum.inr q)) = v - x (rootVertex l r) := rfl

/-- Put the three pieces of a node assignment in root, left, right order. Every
entry is a standard measurable product or product-$\pi$ equivalence. -/
noncomputable def nodeCoord {α E : Type*} [MeasurableSpace E] (l r : RTree α) :
    (RTree.Pos (.node l r) → E) ≃ᵐ E × (RTree.Pos l → E) × (RTree.Pos r → E) :=
  (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : RTree.Pos l ⊕ (RTree.Pos r ⊕ PUnit) => E)).trans
    ((MeasurableEquiv.refl (RTree.Pos l → E)).prodCongr
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : RTree.Pos r ⊕ PUnit => E))) |>.trans
    (MeasurableEquiv.prodAssoc).symm |>.trans
    (MeasurableEquiv.prodComm) |>.trans
    ((MeasurableEquiv.piUnique (fun _ : PUnit => E)).prodCongr
      (MeasurableEquiv.refl ((RTree.Pos l → E) × (RTree.Pos r → E))))

@[simp] theorem nodeCoord_apply {α E : Type*} [MeasurableSpace E]
    (l r : RTree α) (x : RTree.Pos (.node l r) → E) :
    nodeCoord l r x = (x (rootVertex l r),
      ((fun a => x (Sum.inl a)), (fun a => x (Sum.inr (Sum.inl a))))) := by
  rfl

/-- Product of the translation-invariant kernel over all source-tree edges. -/
noncomputable def vertexKernel {α E M : Type*} [Sub E] [CommMonoid M]
    (K : E → M) (t : RTree α) (v : E) (x : RTree.Pos t → E) : M :=
  ∏ p, K (vertexChart t v x p)

/-- The literal signed source-test product at labelled leaves. Internal vertices do
not occur in this product and consequently receive no artificial test or cutoff. -/
noncomputable def vertexLeafWeight {α E M : Type*} [CommMonoid M]
    (φ : α → E → M) (t : RTree α) (x : RTree.Pos t → E) : M :=
  ∏ q, φ (RTree.leafOfPos t q) (x (leafVertex t q))

/-- The full charted source integrand: one kernel factor per edge and signed tests at
exactly the labelled leaves. -/
noncomputable def vertexWeight {α E M : Type*} [Sub E] [CommMonoid M]
    (K : E → M) (φ : α → E → M) (t : RTree α) (v : E)
    (x : RTree.Pos t → E) : M :=
  vertexKernel K t v x * vertexLeafWeight φ t x

/-- The integral whose local-`L¹` limit is the outer limit in I.5.36. -/
noncomputable def vertexDiagram {α E : Type*} [Sub E] [MeasurableSpace E]
    (μ : Measure E) (K : E → ℝ) (φ : α → E → ℝ) (t : RTree α) (v : E) : ℝ :=
  ∫ x, vertexWeight K φ t v x ∂Measure.pi (fun _ : RTree.Pos t => μ)

/-- The signed non-plane source-family functional of (I.1.11), including its exact
`2^(2n-2)` prefactor. This is a diagram functional, not a constructed excursion measure. -/
noncomputable def canonicalVertexMoment {d n : ℕ}
    (K : UltraM6.Ec d → ℝ) (φ : Fin n → UltraM6.Ec d → ℝ) (v : UltraM6.Ec d) : ℝ :=
  (2 : ℝ) ^ (2 * n - 2) * ∑ S ∈ (RTree.swapOrbits (Fin n)).attach,
    vertexDiagram volume K φ (RTree.orbitRep (Fin n) S) v

end PercLib.CriticalLRP.I536.VertexChart
