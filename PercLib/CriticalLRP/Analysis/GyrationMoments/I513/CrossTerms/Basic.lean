/-
# Lemma I.5.13: genuine five-arm majorants for the two signed cross terms

All new definitions for this packet are in this file.  The signed cross terms
are the existing `I58Covariance.crossT3` and `crossT4`; the definitions below
are nonnegative five-arm majorants at the actual loop-safe cutoff law.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I513.ExpectationGaps.Main
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I513.SecondFiveArm.Main
public import PercLib.CriticalLRP.I58Covariance.Main
public import PercLib.CriticalLRP.Analysis.GyrationMoments.DirectionalCovariance.Radial

/-! Definitions and proofs for the genuine I.5.13 cross-term estimates. -/

set_option autoImplicit false
set_option linter.style.longLine false

@[expose] public section

noncomputable section

open MeasureTheory Measure Finset Filter
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.Orchestration.I513.CrossTerms

open PercLib.CriticalLRP Orchestration
open PercLib.CriticalLRP.I58FluxTransport
open PercLib.CriticalLRP.I58Covariance
open PercLib.CriticalLRP.Orchestration.I513.ExpectationGaps

namespace SourceModelData

variable (M : SourceModelData)

/-- The five-arm diagram weighted by `q(z-y)`.  This is kept separate from the
`q(x)` diagram until an exact H-graph reflection/reindexing identifies their
source-ball sums. -/
noncomputable def fiveArmRelativeWeighted (r : ℝ) (q : M.V → ℝ) (y : M.V) : ℝ≥0∞ :=
  ∑' x, ∑' z, ExpectationGaps.SourceModelData.fiveArmCore M r x y z *
    ENNReal.ofReal (q (z - y))

/-- Source-ball sum of the relative-arm five-arm diagram. -/
noncomputable def relativeFiveArmGap (r : ℝ) (u : Fin M.d → ℝ) : ℝ≥0∞ :=
  ∑' y, ballWeight M.S.ρ r y *
    fiveArmRelativeWeighted M r (fun x => dotR u x ^ 2) y

/-- Raw five-arm majorant for the absolute T3 covariance sum. -/
noncomputable def crossT3FiveArmGap (r : ℝ) (u : Fin M.d → ℝ) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) *
    (ExpectationGaps.SourceModelData.secondFiveArmGap M r u + relativeFiveArmGap M r u)

/-- Raw five-arm majorant for the absolute T4 covariance sum. -/
noncomputable def crossT4FiveArmGap (r : ℝ) (u : Fin M.d → ℝ) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) *
    (ExpectationGaps.SourceModelData.secondFiveArmGap M r u +
      ExpectationGaps.SourceModelData.firstFiveArmGap M r u)

end SourceModelData
end PercLib.CriticalLRP.Orchestration.I513.CrossTerms

end
