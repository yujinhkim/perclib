/-
Integrated from member packet `smx9hs04l/m6` after coordinator source review
and independent strict compilation. Detailed source mappings are retained in
the batch documentation. This is PARTIAL support, not a FULL promotion.
-/
/-
Source-leaf and explicit parent-chart definitions for the canonical coding bridge of
Hutchcroft, *Critical long-range percolation I*, Lemma I.5.36.
-/
module
public import PercLib.CriticalLRP.LevyAnalysis.I536.LeafWeighted
public import PercLib.CriticalLRP.LevyAnalysis.CanonicalMoment.Basic
public import PercLib.CriticalLRP.TreeExpansion.ThreePointBridge

/-!
Source-leaf tests and explicit parent charts for the I.5.36 canonical coding bridge.
-/

@[expose] public section

namespace UltraM6

open MeasureTheory Filter
open scoped ENNReal Topology BigOperators
open PercLib.CriticalLRP.TreeExpansion

set_option autoImplicit false
set_option linter.style.longLine false

/-- A product of test functions evaluated at selected non-root vertex coordinates.
Coordinates outside the range of `leaf` carry no test. -/
noncomputable def leafWeight {M : Type*} [CommMonoid M] {E : Type*} {n k : ℕ}
    (leaf : Fin n → Fin k) (φ : Fin n → E → M) (x : Fin k → E) : M :=
  ∏ a, φ a (x (leaf a))

/-- The canonical two-leaf source tree in production's labelled `RTree` coding. -/
def twoLeafRTree : RTree (Fin 2) :=
  .node (.leaf 0) (.leaf 1)

/-- Parent chart for the two-leaf source tree. Non-root coordinate `0` is the untested
internal vertex, while coordinates `1` and `2` are the two labelled leaves. -/
def twoLeafShape : TreeShape 3 where
  par := ![0, 1, 1]
  le_par := by
    intro i
    fin_cases i <;> decide

/-- Non-root indices of the two source-labelled leaves in `twoLeafShape`. -/
def twoLeafLeaf : Fin 2 → Fin 3 := ![1, 2]

end UltraM6
