/-
Independently reviewed I.5.29 Cases-2/3 partial component.
See docs/CRITICAL_LRP_CASES23_HIGH_LOOP.md for exact residual obligations.
-/

/-
Actual cutoff diagrams for Lemma I.5.29, Cases 2 and 3.

Source: supplied tom1.pdf, proof of Lemma I.5.29, Cases 2 and 3,
paper-tex.txt lines 2591--2623.  The weight is the Euclidean norm on
`Fin d → ℤ`, not the source norm and not the supremum norm on `Fin d → ℝ`.
-/

module

public import PercLib.CriticalLRP.Analysis.Polygon.Consumer

/-!
Definitions for the actual cutoff weighted diagrams in the Cases-2/3
high-loop argument, retaining Euclidean spatial weights and repeated indices.
-/

set_option autoImplicit false
set_option linter.style.longLine false

@[expose] public section

open scoped BigOperators ENNReal

namespace PercLib.CriticalLRP.I529Cases23

open PercLib.CriticalLRP
open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.I418C

/-- The integer lattice embedded in genuine Euclidean space. -/
noncomputable def latticeEuclidean {d : ℕ} (x : Fin d → ℤ) :
    EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (toVec x)

/-- The source's Euclidean spatial weight `‖x‖₂ ^ p`. -/
noncomputable def euclideanWeight {d : ℕ} (p : ℕ) (x : Fin d → ℤ) : ℝ :=
  ‖latticeEuclidean x‖ ^ p

/-- The weighted connectivity edge `‖a-b‖₂ ^ p T_r(a,b)`. -/
noncomputable def weightedCutEdge (M : SourceModelData) (r : ℝ) (p : ℕ)
    (a b : M.V) : ℝ :=
  euclideanWeight p (a - b) * M.cutTwoPoint r a b

/-- `E_r ∑_{x∈K} ‖x‖₂^p`, written as a weighted connectivity sum. -/
noncomputable def cutSpatialMoment (M : SourceModelData) (r : ℝ) (p : ℕ) : ℝ :=
  ∑' x : M.V, euclideanWeight p x * M.cutTwoPoint r 0 x

/-- One side of the weighted square factor in the source Cauchy--Schwarz step. -/
noncomputable def splitSquareFactor (M : SourceModelData) (r : ℝ) (p ℓ : ℕ)
    (x : M.V) : ℝ :=
  ∑' ab : M.V × M.V,
    (polyK (M.cutTwoPoint r) ℓ x ab.1) ^ 2 * weightedCutEdge M r p ab.1 ab.2

/-- The actual path-edge diagram with matrix powers `T^ℓ₁` and `T^ℓ₂`. -/
noncomputable def splitPathDiagram (M : SourceModelData) (r : ℝ) (p ℓ₁ ℓ₂ : ℕ)
    (y : M.V) : ℝ :=
  ∑' ab : M.V × M.V,
    polyK (M.cutTwoPoint r) ℓ₁ 0 ab.1 * weightedCutEdge M r p ab.1 ab.2 *
      polyK (M.cutTwoPoint r) ℓ₂ ab.2 y

end PercLib.CriticalLRP.I529Cases23
