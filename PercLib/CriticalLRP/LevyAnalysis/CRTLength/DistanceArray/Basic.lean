/-
Conditional joint distance-array assembly for Theorem I.5.24.
Production is read-only; this source lives in swarm smx9q905o/m4.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.CRTLength.MassBias.Main
public import PercLib.CriticalLRP.TreeExpansion.AtlasRealization.ExactCount.Exact
public import PercLib.CriticalLRP.TreeExpansion.Atlas.Edges
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Labelled reduced trees and their joint distance arrays

`Option (Fin n)` indexes the root leaf `0` (`none`) and the other `n`
labelled leaves. Every shape has `2*n-1` atlas edges when `n>0`. The
probabilistic definitions in this file separate the (external) CRT
disintegration and the Gamma--Dirichlet coupling from the scalar mass-bias
identity already proved in production.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PercLib.CriticalLRP.CRTLength

open PercLib.CriticalLRP.TreeExpansion

/-- A source shape is a child-swap orbit of fully leaf-labelled rooted binary
plane trees. The orbit itself, not just a plane representative, is retained. -/
abbrev SourceShape (n : ℕ) := {S // S ∈ RTree.swapOrbits (Fin n)}

/-- The chosen plane representative of a non-plane labelled source shape. -/
noncomputable def shapeTree {n : ℕ} (s : SourceShape n) : RTree (Fin n) :=
  RTree.orbitRep (Fin n) s

/-- The atlas edges of a source shape. -/
abbrev TreeEdge {n : ℕ} (s : SourceShape n) := RTree.AtlasEdge (shapeTree s)

/-- The root-to-leaf address of a label, when that label occurs. -/
def leafPath {α : Type*} [DecidableEq α] : (t : RTree α) → α → Option (List Bool)
  | RTree.leaf b, a => if a = b then some [] else none
  | RTree.node l r, a =>
      match leafPath l a with
      | some s => some (false :: s)
      | none => (leafPath r a).map (fun s => true :: s)

/-- Addresses of atlas leaves. `none` is the added root leaf `0`. The
fallback for an absent label is irrelevant for the fully labelled source
shapes and makes the map total for arbitrary plane trees as well. -/
def atlasAddress {α : Type*} [DecidableEq α] (t : RTree α) :
    Option α → Option (List Bool)
  | none => none
  | some a =>
      match leafPath t a with
      | some s => some s
      | none => some []

/-- Whether an atlas edge occurs on the path from the added root leaf to the
specified atlas leaf. The exceptional `Sum.inr` edge is the root-leaf edge;
a down edge occurs exactly when its lower endpoint address is a prefix. -/
def edgeOnLeafPath {α : Type*} {t : RTree α} :
    RTree.AtlasEdge t → Option (List Bool) → Bool
  | _, none => false
  | Sum.inr _, some _ => true
  | Sum.inl (p, b), some s => decide (p.1 ++ [b] <+: s)

/-- Total length of all atlas edges. -/
noncomputable def totalEdgeLength {α : Type*} {t : RTree α}
    (w : RTree.AtlasEdge t → ℝ) : ℝ := ∑ e, w e

/-- Length of the unique path between two atlas leaves, computed as the sum
over the symmetric difference of their root-to-leaf edge sets. -/
noncomputable def weightedLeafDistance {α : Type*} [DecidableEq α] (t : RTree α)
    (w : RTree.AtlasEdge t → ℝ) (a b : Option α) : ℝ :=
  ∑ e : RTree.AtlasEdge t,
    if edgeOnLeafPath e (atlasAddress t a) = edgeOnLeafPath e (atlasAddress t b)
    then 0 else w e

/-- The full array of distances between the root and all `n` sampled leaves. -/
noncomputable def weightedDistanceArray {n : ℕ} (t : RTree (Fin n))
    (w : RTree.AtlasEdge t → ℝ) : Option (Fin n) → Option (Fin n) → ℝ :=
  fun a b => weightedLeafDistance t w a b

/-- Pointwise scalar multiplication of an edge-length vector. -/
noncomputable def scaleEdges {α : Type*} {t : RTree α} (x : ℝ)
    (w : RTree.AtlasEdge t → ℝ) : RTree.AtlasEdge t → ℝ :=
  fun e => x * w e

/-- Pointwise scalar multiplication of an entire distance array. -/
noncomputable def scaleDistanceArray {n : ℕ} (c : ℝ)
    (A : Option (Fin n) → Option (Fin n) → ℝ) :
    Option (Fin n) → Option (Fin n) → ℝ :=
  fun i j => c * A i j

/-- The edge law obtained by independently drawing total length and edge
proportions and multiplying them. The Dirichlet law is intentionally a
parameter: its construction and the Gamma--Dirichlet identity are explicit
conditional inputs to `Main.lean`, not silently invented here. -/
noncomputable def scaledSubdivisionMeasure {n : ℕ} (s : SourceShape n)
    (length : Measure ℝ) (proportions : Measure (TreeEdge s → ℝ)) :
    Measure (TreeEdge s → ℝ) :=
  length.bind (fun x => proportions.map (scaleEdges x))

/-- Uniform finite-shape average of a family of distance-array measures. -/
noncomputable def uniformShapeAverage {n : ℕ}
    (law : SourceShape n → Measure (Option (Fin n) → Option (Fin n) → ℝ)) :
    Measure (Option (Fin n) → Option (Fin n) → ℝ) :=
  (Fintype.card (SourceShape n) : ℝ≥0∞)⁻¹ • ∑ s, law s

/-- The joint distance-array law obtained by disintegrating reduced trees into
total length and independent proportions, for every uniform non-plane shape.
This is a reduced-tree law, not yet the final exponential-edge law. -/
noncomputable def subdividedDistanceArrayLaw {n : ℕ} (length : Measure ℝ)
    (proportions : ∀ s : SourceShape n, Measure (TreeEdge s → ℝ)) :
    Measure (Option (Fin n) → Option (Fin n) → ℝ) :=
  uniformShapeAverage (fun s =>
    (scaledSubdivisionMeasure s length (proportions s)).map
      (weightedDistanceArray (shapeTree s)))

/-- Uniform non-plane labelled shape with independent `Exp(1)` lengths on each
of its atlas edges, pushed forward to the entire distance array. -/
noncomputable def exponentialDistanceArrayLaw (n : ℕ) :
    Measure (Option (Fin n) → Option (Fin n) → ℝ) :=
  uniformShapeAverage (fun s : SourceShape n =>
    (Measure.pi (fun _ : TreeEdge s => expMeasure 1)).map
      (weightedDistanceArray (shapeTree s)))

/-- Independent `Exp(1)` edge lengths followed by the exact one-half
rescaling of every tree distance. -/
noncomputable def exponentialHalfDistanceArrayLaw (n : ℕ) :
    Measure (Option (Fin n) → Option (Fin n) → ℝ) :=
  (exponentialDistanceArrayLaw n).map (scaleDistanceArray (1 / 2))

end PercLib.CriticalLRP.CRTLength
