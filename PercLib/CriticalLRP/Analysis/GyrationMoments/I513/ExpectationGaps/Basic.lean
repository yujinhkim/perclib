/-
# Lemma I.5.13: separated-product gaps with the genuine five-arm diagram

Definitions for the first two expectation comparisons in the proof of Lemma
I.5.13.  These use the arbitrary normalized `SourceModelData` and its actual
loop-safe infinite-volume cutoff law.  All definitions in this development are
in this file.
-/
module

public import PercLib.CriticalLRP.I58Factoring.Main
public import PercLib.CriticalLRP.Correlation.I411.ApartGap
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I513.FirstFiveArm.Basic

/-! Extended-nonnegative five-arm diagrams for the two expectation gaps. -/

set_option autoImplicit false
set_option linter.style.longLine false

@[expose] public section

noncomputable section

open MeasureTheory Measure Finset Filter
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.Orchestration.I513.ExpectationGaps

open PercLib.CriticalLRP Orchestration
open PercLib.CriticalLRP.I58FluxTransport
open PercLib.CriticalLRP.I58Covariance
open PercLib.CriticalLRP.I58Factoring
open PercLib.CriticalLRP.I58Factoring.SourceModelData

namespace SourceModelData

variable (M : SourceModelData)

/-- The five-arm diagram supplied by Lemma I.4.12 for one `(x,y,z)` triple.
The fourth leg uses the lemma's `τ(y,b)` orientation; symmetry gives the
source's displayed `τ(b,y)` orientation. -/
noncomputable def fiveArmCore (r : ℝ) (x y z : M.V) : ℝ≥0∞ :=
  ∑' a, ∑' b, M.cutTwoPointE r 0 a * M.cutTwoPointE r a x *
    M.cutTwoPointE r a b * M.cutTwoPointE r y b * M.cutTwoPointE r b z

/-- The `q(x)`-weighted five-arm diagram, with its two free arms summed. -/
noncomputable def fiveArmWeighted (r : ℝ) (q : M.V → ℝ) (y : M.V) : ℝ≥0∞ :=
  ∑' x, ∑' z, fiveArmCore M r x y z * ENNReal.ofReal (q x)

/-- The genuine first I.5.13 expectation-gap majorant: the five-arm diagram is
weighted by `⟨y,u⟩²` and restricted to `y ∈ B_r`. -/
noncomputable def firstFiveArmGap (r : ℝ) (u : Fin M.d → ℝ) : ℝ≥0∞ :=
  ∑' y, ballWeight M.S.ρ r y * qWeight u y *
    fiveArmWeighted M r (fun _ => 1) y

/-- The genuine second I.5.13 expectation-gap majorant: the five-arm diagram is
weighted by `⟨x,u⟩²` and summed over `y ∈ B_r`. -/
noncomputable def secondFiveArmGap (r : ℝ) (u : Fin M.d → ℝ) : ℝ≥0∞ :=
  ∑' y, ballWeight M.S.ρ r y *
    fiveArmWeighted M r (fun x => dotR u x ^ 2) y

end SourceModelData
end PercLib.CriticalLRP.Orchestration.I513.ExpectationGaps

end
