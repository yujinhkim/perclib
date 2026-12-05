/-
Integration source:
`.ultramath/smx9xhkmx/m1/src/PercLib/CriticalLRP/Tightness/I213Final/Defs.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Remaining source/maths inputs stay explicit at their conditional scope.
-/

/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Final-stage predecessor interface for Hutchcroft's hierarchical proof of I.2.13.
-/
module

public import PercLib.CriticalLRP.Tightness.I213I214.Basic

/-!
# I.2.13: final-stage hierarchical block input

The predicate below isolates the two displayed finite-block inequalities in the
last proof in arXiv:2202.07634v2, after its full-space BK recursion and
excellent-block estimate.  It is deliberately not a subcritical spatial-average
hypothesis.  The remaining scale, critical-limit, and source-norm arguments are
proved in the companion modules.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I213Final

open PercLib.CriticalLRP Orchestration
open PercLib.CriticalLRP.FiniteVolume

/-- The source-faithful final finite-block predecessor for Theorem I.2.13.

For `L ≥ 3`, at each positive subcritical intensity and each `n`, an excellent
`L`-adic block at scale `n+1` supplies:
* the lower bound obtained from the `(L-2)^d L^(dn)` interior translated
  copies of the radius-`L^n` box; and
* the upper bound for its full pair mass, with the source's exact
  `L^((d+α)(n+1))` growth and `A/β` coefficient.

The hierarchical decomposition, ancestral-goodness selection, restricted
percolation configurations, sharpness, renormalization, and BK proof producing
these inequalities are the named external predecessor.  No bound on an averaged
box sum is assumed here. -/
def HierarchicalFinalBlockInput (M : SourceModelData) (L : ℕ) (A : ℝ) : Prop :=
  3 ≤ L ∧ 0 < A ∧ ∀ β : ℝ≥0, 0 < β → β < M.betaCrit → ∀ n : ℕ,
    ∃ B : Finset M.V,
      (((L - 2) ^ M.d * L ^ (M.d * n) : ℕ) : ℝ) *
          ∑ a ∈ box M.d (L ^ n), M.twoPoint β 0 a ≤
        ∑ x ∈ B, ∑ y ∈ B, M.twoPoint β x y ∧
      ∑ x ∈ B, ∑ y ∈ B, M.twoPoint β x y ≤
        A / (β : ℝ) * (L : ℝ) ^
          (((M.d : ℝ) + M.α) * ((n : ℝ) + 1))

end PercLib.CriticalLRP.I213Final
