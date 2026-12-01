/-
Accepted and independently rebuilt from Ultramath `smx51hdph`, member `m7`.
Production review base `7cb7e74ecf271737aeb21510df6ae318d6428f53`;
reviewed scratch source `.ultramath/smx51hdph/m7/Basic.lean`.

Case 3 of Lemma I.5.12: definitions for a cutoff `z - x` near/far
window.  Source: arXiv:2508.18807v1, p. 65.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.Basic
public import PercLib.CriticalLRP.Analysis.OpenTriangle.Case3SrcNorm.Main

/-!
# Case-3 weighted-triangle near/far definitions

The window is `1 + ‖z-x‖ ≤ R`.  This is the window for which the squared
weight and the power part of `Wt 2 2` cancel exactly.  Comparison with the
paper's displayed `‖x‖ ≤ R` near sum is deliberately not part of these
definitions.
-/

set_option autoImplicit false
set_option linter.style.longLine false

@[expose] public section

open scoped ENNReal BigOperators

namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv

/-- The explicit constant in the Case-3 first convolution bound. -/
noncomputable def case3TwoConst (C : ℝ) : ℝ :=
  HD.Case3.case3ShellConst 6 C * HD.Case3.case3ShellConst 6 C *
    CriticalLRPConv.convConst 6 2 2 1 1

/-- The constant obtained after using the squared Euclidean weight near the window. -/
noncomputable def case3NearConst (M : SourceModelData) (C : ℝ) : ℝ :=
  (M.d : ℝ) * HD.Case3.case3ShellConst 6 C * case3TwoConst C

/-- The Case-3 near kernel with the exact `z-x` finite-window indicator.
The two profiles are respectively `Wt 2 1` and `Wt 2 2` at dimension six. -/
noncomputable def case3Near (M : SourceModelData) (z : M.V) (R : ℝ) : ℝ≥0∞ :=
  ∑' x : M.V, if 1 + ‖z - x‖ ≤ R then
    ENNReal.ofReal (Wt 2 1 ‖x‖ * Wt 2 2 ‖z - x‖) else 0

/-- The far coefficient multiplying the exact cutoff first moment.  Its last
factor is `(log (1+R))⁻²`; no finite-first-moment assumption is built in. -/
noncomputable def case3FarConst (M : SourceModelData) (C q R : ℝ) : ℝ :=
  (M.d : ℝ) * case3TwoConst C * (1 + q) ^ 2 * (Real.log (1 + R)) ^ (-2 : ℝ)

end PercLib.CriticalLRP.Orchestration.I512
