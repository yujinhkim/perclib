/-
Accepted and independently rebuilt from Ultramath `smx54j170`, member `m8`.
Production review base `deb0ac22d0d6f02ea59b04ca385bde26cf2a619c`;
reviewed scratch sources under `.ultramath/smx54j170/m8/packet/`,
with unchanged production-relative paths.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.Case3.Radius.Defs

/-!
# Constants for the unified Case-3 source-window estimate

The source-window comparison has two near contributions: one at the enlarged
radius `1 + ‖z‖ + R`, and one at `R` for the retained annulus.  The constant
below makes the cost of dominating both by the `z-x` estimate at radius `R`
explicit.
-/

set_option autoImplicit false
set_option linter.style.longLine false

@[expose] public section

open scoped ENNReal BigOperators

namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv

/-- Explicit near multiplier after retaining both the literal source window
and the separate annulus.  The squared factor pays for enlarging
`1 + ‖z‖ + R` to `(q + 2) * R`, where `q = 1 / (2 * srcLowerUnit M.S)`. -/
noncomputable def case3SourceWindowNearConst (M : SourceModelData) (C : ℝ) : ℝ :=
  (1 + (1 / (2 * srcLowerUnit M.S) + 2) ^ 2) * case3OptimizedNearConst M C

end PercLib.CriticalLRP.Orchestration.I512
