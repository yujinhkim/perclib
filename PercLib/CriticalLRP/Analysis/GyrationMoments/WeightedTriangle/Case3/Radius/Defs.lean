/-
Accepted and independently rebuilt from Ultramath `smx52mqyn`, member `m2`.
Production review base `2aa944bc412e387592af74a505c0c93eb3896598`;
reviewed scratch source `.ultramath/smx52mqyn/m2/packet/.../Case3/Radius/Defs.lean`.

-/

module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.Case3.Near

/-!
# Constants for the Case-3 weighted-triangle radius optimization

The radius is the literal large-radius choice `r * sqrt (log r)`.  The two
constants only collect factors already present in the proved near/far bound;
in particular, neither constant contains a cutoff-moment hypothesis.
-/

set_option autoImplicit false
set_option linter.style.longLine false

@[expose] public section

open scoped ENNReal BigOperators

namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv

/-- The source's Case-3 radius at `α = 2`.  Its use in the finite near/far
bound requires `2*r ≤ R`; this is proved only on the honest range `exp 4 ≤ r`. -/
noncomputable def case3OptimizedRadius (r : ℝ) : ℝ :=
  r * Real.sqrt (Real.log r)

/-- The complete real constant multiplying `R² * LamR R ^ (-3)` after the
source-ball near estimate and its model-dependent prefactor are combined. -/
noncomputable def case3OptimizedNearConst (M : SourceModelData) (C : ℝ) : ℝ :=
  case3NearConst M C *
    (2 * (1 + CriticalLRPConv.ballShellConst 6 2 2 *
      CriticalLRPConv.ballShellConst 6 2 4) *
        (1 / (2 * srcLowerUnit M.S) + 2))

/-- A uniformly admissible fixed-constant modification for `2 ≤ r`.
It is deliberately not identified with the literal optimized radius: its near
estimate costs an explicit factor `9`, but it works also below `exp 4`. -/
noncomputable def case3CompatibleRadius (r : ℝ) : ℝ :=
  3 * case3OptimizedRadius r

/-- The part of `case3FarConst` independent of the logarithmic radius factor,
at the actual source-ball relative scale `q = 1 / (2 * srcLowerUnit M.S)`. -/
noncomputable def case3OptimizedFarConst (M : SourceModelData) (C : ℝ) : ℝ :=
  (M.d : ℝ) * case3TwoConst C * (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2

end PercLib.CriticalLRP.Orchestration.I512
