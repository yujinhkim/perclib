/-
Focused conditional capstone for corrected Corollary I.5.4 under the explicit
conditional-assembly policy.  The two retained hypotheses are the genuine
predecessor I.2.13 spatial average and, only on the hydrodynamic boundary,
the existing basis pairwise-distinct second-window limits.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I54.Assembly

/-!
# Corrected Corollary I.5.4: complete conditional source assembly

The printed `r^(-2)` normalization is false and is not used here.  Its separate
counterexample remains `I54.not_literal_squaredSourceBallAverage_upper`.
The proof supports the `r^(-d)` normalization instead.

This file assembles all four `HD+` alternatives at `α < 2`.  The upper side
retains exactly the named Theorem-I.2.13 interface.  The lower side uses the
completed strict Case-1 package outside the boundary and the actual basis
`DistinctSecondWindowLimit` hypotheses on the boundary.  A common pair of
constants controls both the corrected normalized average and the unnormalised
source-ball mass.  The second public theorem gives the equivalent spatially
averaged `η = 2 - α` forms.

No claim is made that either retained predecessor gap holds for a canonical
model.  In particular this is conditional FULL source coverage of the corrected
corollary, not an unconditional model-instantiation theorem.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology Set
open scoped ENNReal NNReal BigOperators

namespace PercLib.CriticalLRP.I54

open PercLib.CriticalLRP Orchestration
open PercLib.CriticalLRP.Orchestration.M2
open PercLib.CriticalLRP.I54Assembly
open PercLib.CriticalLRP.I54Boundary

/-- **Corrected Corollary I.5.4 at its explicit conditional scope.**

Assume `HD+`, the two standard critical-phase inputs, and `α < 2`.  The upper
comparison consumes exactly Theorem I.2.13's `SpatialTwoPointAverage`.  In the
sole non-strict source regime `d = 3α < 6` with `Hydro`, the lower comparison
consumes exactly the coordinate-basis all-pairwise-distinct second-window
limits; that implication is vacuous in the other three regimes.

For one common pair of positive constants, the conclusion gives both
proof-consistent two-sided comparisons

`c*r^(-d+α) ≤ r^(-d) * ∑_{x∈B_r} τ(0,x) ≤ C*r^(-d+α)`

and `c*r^α ≤ ∑_{x∈B_r} τ(0,x) ≤ C*r^α`, for every `r ≥ 1`.  These are
`Θ`-comparisons, not ratio-one asymptotics.  The refuted printed `r^(-2)`
normalization is neither asserted nor silently substituted as a hypothesis. -/
theorem corrected_corollary_I_5_4_of_spatialTwoPointAverage_and_basisDistinctSecondWindowLimit
    (M : SourceModelData) (hHD : HDplus M) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) (hα2 : M.α < 2)
    (hupper : M2I215.SpatialTwoPointAverage M)
    (hBoundaryDistinct : (M.d : ℝ) = 3 * M.α → (M.d : ℝ) < 6 → Hydro M →
      ∀ i : Fin M.d, DistinctSecondWindowLimit M (Pi.single i (1 : ℝ))) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
      (c * r ^ (-(M.d : ℝ) + M.α) ≤ normalizedSourceBallAverage M r ∧
        normalizedSourceBallAverage M r ≤ C * r ^ (-(M.d : ℝ) + M.α)) ∧
      (c * r ^ M.α ≤ sourceBallMass M r ∧
        sourceBallMass M r ≤ C * r ^ M.α) := by
  obtain ⟨c, C, hc, hC, hcomparison⟩ :=
    exists_hdplus_normalizedSourceBallAverage_comparison_of_spatialTwoPointAverage
      M hHD hsub htop hα2 hupper hBoundaryDistinct
  refine ⟨c, C, hc, hC, fun r hr => ?_⟩
  obtain ⟨hlower, hupper'⟩ := hcomparison r hr
  have hr0 : 0 < r := by linarith
  have hrd : 0 < r ^ (M.d : ℝ) := Real.rpow_pos_of_pos hr0 _
  have hscale : r ^ (M.d : ℝ) * normalizedSourceBallAverage M r =
      sourceBallMass M r := by
    simp only [normalizedSourceBallAverage, ← mul_assoc,
      mul_inv_cancel₀ hrd.ne', one_mul]
  have hpower (a : ℝ) : r ^ (M.d : ℝ) * (a * r ^ (-(M.d : ℝ) + M.α)) =
      a * r ^ M.α := by
    calc
      r ^ (M.d : ℝ) * (a * r ^ (-(M.d : ℝ) + M.α)) =
          a * (r ^ (M.d : ℝ) * r ^ (-(M.d : ℝ) + M.α)) := by ring
      _ = a * r ^ ((M.d : ℝ) + (-(M.d : ℝ) + M.α)) := by
        rw [← Real.rpow_add hr0]
      _ = a * r ^ M.α := by ring_nf
  have hmassLower : c * r ^ M.α ≤ sourceBallMass M r := by
    calc
      c * r ^ M.α = r ^ (M.d : ℝ) * (c * r ^ (-(M.d : ℝ) + M.α)) :=
        (hpower c).symm
      _ ≤ r ^ (M.d : ℝ) * normalizedSourceBallAverage M r :=
        mul_le_mul_of_nonneg_left hlower hrd.le
      _ = sourceBallMass M r := hscale
  have hmassUpper : sourceBallMass M r ≤ C * r ^ M.α := by
    calc
      sourceBallMass M r = r ^ (M.d : ℝ) * normalizedSourceBallAverage M r :=
        hscale.symm
      _ ≤ r ^ (M.d : ℝ) * (C * r ^ (-(M.d : ℝ) + M.α)) :=
        mul_le_mul_of_nonneg_left hupper' hrd.le
      _ = C * r ^ M.α := hpower C
  exact ⟨⟨hlower, hupper'⟩, ⟨hmassLower, hmassUpper⟩⟩

/-- Spatially averaged exponent form of corrected Corollary I.5.4.

With the usual spatially averaged definition of `η`, the corrected comparison
says `r^(-d) * ∑_{B_r} τ Θ r^(-d+2-η)` with `η = 2 - α`.  Equivalently the
unnormalised mass is `Θ(r^(2-η)) = Θ(r^α)`.  This theorem uses precisely the
same two named predecessor gaps as the main capstone. -/
theorem corrected_spatiallyAveragedEta_I_5_4_of_spatialTwoPointAverage_and_basisDistinctSecondWindowLimit
    (M : SourceModelData) (hHD : HDplus M) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) (hα2 : M.α < 2)
    (hupper : M2I215.SpatialTwoPointAverage M)
    (hBoundaryDistinct : (M.d : ℝ) = 3 * M.α → (M.d : ℝ) < 6 → Hydro M →
      ∀ i : Fin M.d, DistinctSecondWindowLimit M (Pi.single i (1 : ℝ))) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
      (c * r ^ (-(M.d : ℝ) + 2 - (2 - M.α)) ≤ normalizedSourceBallAverage M r ∧
        normalizedSourceBallAverage M r ≤ C * r ^ (-(M.d : ℝ) + 2 - (2 - M.α))) ∧
      (c * r ^ (2 - (2 - M.α)) ≤ sourceBallMass M r ∧
        sourceBallMass M r ≤ C * r ^ (2 - (2 - M.α))) := by
  simpa only [
    show -(M.d : ℝ) + 2 - (2 - M.α) = -(M.d : ℝ) + M.α by ring,
    show 2 - (2 - M.α) = M.α by ring] using
    corrected_corollary_I_5_4_of_spatialTwoPointAverage_and_basisDistinctSecondWindowLimit
      M hHD hsub htop hα2 hupper hBoundaryDistinct

end PercLib.CriticalLRP.I54

set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.I54.corrected_corollary_I_5_4_of_spatialTwoPointAverage_and_basisDistinctSecondWindowLimit
#print axioms PercLib.CriticalLRP.I54.corrected_spatiallyAveragedEta_I_5_4_of_spatialTwoPointAverage_and_basisDistinctSecondWindowLimit
#print axioms PercLib.CriticalLRP.I54.not_literal_squaredSourceBallAverage_upper
