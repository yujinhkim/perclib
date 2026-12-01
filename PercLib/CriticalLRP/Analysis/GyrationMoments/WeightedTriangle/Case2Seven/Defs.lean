/-
Accepted and independently rebuilt from Ultramath `smx55p1yd`, member `m6`.
Production review base `deb0ac22d0d6f02ea59b04ca385bde26cf2a619c`;
current integration base `d815821c3bab8ba642a7df757c35b6f3bf54bcc9`.
Reviewed scratch sources in `.ultramath/smx55p1yd/m6/`.
-/

module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.Basic

/-!
# Source inputs and constants for the dimension-seven Case-2 triangle

Provenance: new work in Ultramath `smx55p1yd/m6` on production base
`deb0ac22d0d6f02ea59b04ca385bde26cf2a619c`.  Source: Definition I.5.1
(`paper-tex.txt` line 1520) and Lemma I.5.12 (line 1928), arXiv:2508.18807v1.

`Case2HD` is the second disjunct of `(HD)` in Definition I.5.1 of Hutchcroft,
*Critical long-range percolation I* (arXiv:2508.18807v1): dimension greater
than six and a power-law upper bound on the critical two-point function.  It
is not the distinct critical-dimension hypothesis `d = 3α` used in earlier
propositions.  The optimized constant retains every production norm and
first-moment factor explicitly.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false

@[expose] public section

open scoped ENNReal BigOperators Topology

namespace PercLib.CriticalLRP.Orchestration.SourceModelData

open PercLib.CriticalLRP Orchestration

variable (M : SourceModelData)

/-- The literal second disjunct of `(HD)` in Definition I.5.1. -/
def Case2HD : Prop :=
  6 < M.d ∧ ∃ C : ℝ, 0 < C ∧ ∀ x y : M.V, x ≠ y →
    M.twoPoint M.betaCrit x y ≤
      C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2)

end PercLib.CriticalLRP.Orchestration.SourceModelData

namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv

/-- The exact multiplier in the accepted optimized dimension-seven bound,
with the cutoff first-moment comparison constant left explicit. -/
noncomputable def case2SevenOptimizedConst (M : SourceModelData) (C C₁ : ℝ) : ℝ :=
  2 * case2NearConst M C * CriticalLRPConv.ballShellConst 7 1 0 *
      (5 / 4 + 1 / (2 * srcLowerUnit M.S)) +
    7 * case2TwoConst M C * (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 * C₁ *
      2 ^ (-1 : ℝ)

end PercLib.CriticalLRP.Orchestration.I512
