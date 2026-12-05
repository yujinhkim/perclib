/-
Integrated from member packet `smx9fpg1a/m7` after coordinator source review
and independent strict compilation. The full member-relative source mapping is
retained in this batch's integration documentation. This is PARTIAL support,
not a FULL numbered-row promotion.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.CanonicalMoment.Basic
public import PercLib.CriticalLRP.LevyAnalysis.I534.SourceRoot.Basic

/-!
# Leaf-position diagrams for Lemma I.5.34

Definitions connecting the genuinely labelled non-plane source trees of (I.1.11)
to the source-rooted Riesz diagrams.  A leaf-position tree has disjoint sum-indexed
leaf variables at every binary node, which is the form in which Tonelli's theorem
can be applied without discarding any labels.

No canonical excursion measure or moment formula is assumed.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace PercLib.CriticalLRP.Orchestration.I534Canonical

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.TreeExpansion

/-- Erase the labels of a source tree while preserving its plane shape. -/
def eraseLabels {α : Type*} : RTree α → I534.RTree Unit
  | .leaf _ => .leaf ()
  | .node l r => .node (eraseLabels l) (eraseLabels r)

@[simp] theorem eraseLabels_leaf {α : Type*} (a : α) :
    eraseLabels (.leaf a) = .leaf () := rfl

@[simp] theorem eraseLabels_node {α : Type*} (l r : RTree α) :
    eraseLabels (.node l r) = .node (eraseLabels l) (eraseLabels r) := rfl

@[simp] theorem leafCount_eraseLabels {α : Type*} (t : RTree α) :
    (eraseLabels t).leafCount = t.numLeaves := by
  induction t with
  | leaf a => rfl
  | node l r ihl ihr => simp [RTree.numLeaves_node, ihl, ihr]

@[simp] theorem nodeCount_eraseLabels {α : Type*} (t : RTree α) :
    (eraseLabels t).nodeCount = t.numLeaves - 1 := by
  induction t with
  | leaf a => rfl
  | node l r ihl ihr =>
      have hl := RTree.numLeaves_pos l
      have hr := RTree.numLeaves_pos r
      simp only [eraseLabels, I534.RTree.nodeCount, ihl, ihr, RTree.numLeaves_node]
      omega

/-- The continuum Green/test weight of a tree with independent variables indexed by
its leaf positions.  It includes the Green edge to the supplied parent, exactly as
in source formula (I.1.11). -/
def posSubtreeWeight {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (G : E → E → ℝ≥0∞) (f : E → ℝ≥0∞) {α : Type*} :
    (t : RTree α) → (RTree.LeafPos t → E) → E → ℝ≥0∞
  | .leaf _, y, v => G v (y PUnit.unit) * f (y PUnit.unit)
  | .node l r, y, v => ∫⁻ w, G v w *
      posSubtreeWeight μ G f l (fun q => y (Sum.inl q)) w *
      posSubtreeWeight μ G f r (fun q => y (Sum.inr q)) w ∂μ

/-- Integrate all independent leaf-position variables of a source tree. -/
def posTreeIntegral {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (G : E → E → ℝ≥0∞) (f : E → ℝ≥0∞) {α : Type*}
    (t : RTree α) (v : E) : ℝ≥0∞ :=
  ∫⁻ y, posSubtreeWeight μ G f t y v ∂Measure.pi (fun _ : RTree.LeafPos t => μ)

end PercLib.CriticalLRP.Orchestration.I534Canonical

end
