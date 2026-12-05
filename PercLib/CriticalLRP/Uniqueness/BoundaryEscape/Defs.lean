module
public import PercLib.CriticalLRP.Analysis.SourceKernelBounds
public import PercLib.CriticalLRP.Uniqueness.ModelFacts
public import Mathlib.MeasureTheory.Group.FoelnerFilter
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Measure.Count

/-! # Definitions for weighted ordered boundary escape -/

open MeasureTheory Set Filter PercLib.Probability
open scoped ENNReal NNReal Topology Pointwise symmDiff

set_option autoImplicit false

@[expose] public section

namespace BKCount

variable {V : Type*} [AddCommGroup V]

open Classical in
/-- Real ordered displacement mass leaving a finite window. -/
noncomputable def displacementEscapeMass (w : V → ℝ) (Λ : Finset V) : ℝ :=
  ∑' g : V, ((Λ.filter (fun x => x + g ∉ Λ)).card : ℝ) * w g

end BKCount

namespace PercLib.CriticalLRP.Orchestration

open PercLib.CriticalLRP
open PercLib.Percolation.Bond

/-- The actual critical displacement weight, with the source convention that
the diagonal has zero kernel.  Off zero its modulus is exactly normalized
`K`, whose derivative asymptotic is `r^{-d-α-1}` up to `1 + o(1)`. -/
noncomputable def sourceDisplacementWeight (M : SourceModelData) : M.V → ℝ :=
  fun y => if y = 0 then 0 else (M.betaCrit : ℝ) * M.K (M.S.ρ (toVec y))

end PercLib.CriticalLRP.Orchestration

end
