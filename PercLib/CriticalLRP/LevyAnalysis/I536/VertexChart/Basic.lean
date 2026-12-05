/-
Exact arbitrary-tree product decompositions for the I.5.36 vertex chart.
-/
module
public import PercLib.CriticalLRP.LevyAnalysis.I536.VertexChart.Defs

/-! Exact arbitrary-tree product decompositions for the I.5.36 vertex chart. -/

@[expose] public section

namespace PercLib.CriticalLRP.I536.VertexChart

open MeasureTheory
open scoped BigOperators
open PercLib.CriticalLRP.TreeExpansion

set_option autoImplicit false

/-- At a node the edge product is the new root-to-parent edge followed by the two
literal child edge products. No edge is duplicated or omitted. -/
theorem vertexKernel_node {α E M : Type*} [Sub E] [CommMonoid M]
    (K : E → M) (l r : RTree α) (v : E) (x : RTree.Pos (.node l r) → E) :
    vertexKernel K (.node l r) v x =
      K (v - x (rootVertex l r)) *
        (vertexKernel K l (x (rootVertex l r)) (fun a => x (Sum.inl a)) *
          vertexKernel K r (x (rootVertex l r)) (fun a => x (Sum.inr (Sum.inl a)))) := by
  classical
  unfold vertexKernel
  conv_lhs =>
    change (∏ p : RTree.Pos l ⊕ RTree.Pos r ⊕ PUnit,
      K (vertexChart (.node l r) v x p))
  rw [Fintype.prod_sum_type (fun p : RTree.Pos l ⊕ RTree.Pos r ⊕ PUnit =>
    K (vertexChart (.node l r) v x p))]
  rw [Fintype.prod_sum_type (fun q : RTree.Pos r ⊕ PUnit =>
    K (vertexChart (.node l r) v x (Sum.inr q)))]
  simp only [vertexChart_node_inl, vertexChart_node_inr_inl,
    vertexChart_node_root, Fintype.prod_unique]
  ac_rfl

/-- The signed leaf-test product splits with no sign change and no internal-vertex
factor across the two children of a node. -/
theorem vertexLeafWeight_node {α E M : Type*} [CommMonoid M]
    (φ : α → E → M) (l r : RTree α) (x : RTree.Pos (.node l r) → E) :
    vertexLeafWeight φ (.node l r) x =
      vertexLeafWeight φ l (fun a => x (Sum.inl a)) *
        vertexLeafWeight φ r (fun a => x (Sum.inr (Sum.inl a))) := by
  classical
  unfold vertexLeafWeight
  conv_lhs =>
    change (∏ q : RTree.LeafPos l ⊕ RTree.LeafPos r,
      φ (RTree.leafOfPos (.node l r) q) (x (leafVertex (.node l r) q)))
  rw [Fintype.prod_sum_type (fun q : RTree.LeafPos l ⊕ RTree.LeafPos r =>
    φ (RTree.leafOfPos (.node l r) q) (x (leafVertex (.node l r) q)))]
  rfl

/-- Exact pointwise source-integrand factorization at an arbitrary internal vertex. -/
theorem vertexWeight_node {α E M : Type*} [Sub E] [CommMonoid M]
    (K : E → M) (φ : α → E → M) (l r : RTree α) (v : E)
    (x : RTree.Pos (.node l r) → E) :
    vertexWeight K φ (.node l r) v x =
      (K (v - x (rootVertex l r)) *
        (vertexKernel K l (x (rootVertex l r)) (fun a => x (Sum.inl a)) *
          vertexKernel K r (x (rootVertex l r)) (fun a => x (Sum.inr (Sum.inl a))))) *
        (vertexLeafWeight φ l (fun a => x (Sum.inl a)) *
          vertexLeafWeight φ r (fun a => x (Sum.inr (Sum.inl a)))) := by
  rw [vertexWeight, vertexKernel_node, vertexLeafWeight_node]

/-- Absolute values preserve the literal leaf product, including every sign choice. -/
theorem abs_vertexLeafWeight {α E : Type*} (φ : α → E → ℝ)
    (t : RTree α) (x : RTree.Pos t → E) :
    |vertexLeafWeight φ t x| = vertexLeafWeight (fun a z => |φ a z|) t x := by
  classical
  exact Finset.abs_prod _ _

/-- The dominating all-vertex diagram uses the same leaf coding and the absolute
signed tests, never an internal-vertex test surrogate. -/
theorem abs_vertexWeight {α E : Type*} [Sub E] (K : E → ℝ) (φ : α → E → ℝ)
    (t : RTree α) (v : E) (x : RTree.Pos t → E) :
    |vertexWeight K φ t v x| =
      vertexWeight (fun z => |K z|) (fun a z => |φ a z|) t v x := by
  rw [vertexWeight, vertexWeight, abs_mul, abs_vertexLeafWeight]
  congr 1
  classical
  exact Finset.abs_prod _ _

end PercLib.CriticalLRP.I536.VertexChart
