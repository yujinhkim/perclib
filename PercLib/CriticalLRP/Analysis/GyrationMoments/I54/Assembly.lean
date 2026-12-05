/-
Integrated from `.ultramath/smx9k2mqq/m4` after coordinator source review
and strict compilation. This is a PARTIAL source-regime assembly; the exact
boundary distinct-window input remains, and the literal r^-2 display stays false.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I54.BoundaryLower

/-!
# Corrected Corollary I.5.4: source-regime assembly

The proof of Corollary I.5.4 supports normalization by `r^d`, not the
printed `r^2`.  This module assembles the already proved strict lower bound,
the named Theorem-I.2.13 upper interface, and the hydrodynamic-boundary lower
reduction.  In the source hypothesis list, alternatives two and three add no
new `α < 2` regime: alternative two implies `3α < d`, while alternative three
forces `α = 2`.

The theorem for `HD M` is therefore unconditional except for the usual
sharpness inputs and, on the upper side, the genuine I.2.13 predecessor.  The
last theorem covers `HDplus M` only under the precisely identified remaining
basis pairwise-distinct second-window input.  It is **not** a FULL I.5.4
claim.  The false literal `r^(-2)` statement remains refuted separately by
`I54.not_literal_squaredSourceBallAverage_upper`.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology Set
open scoped ENNReal NNReal BigOperators

namespace PercLib.CriticalLRP.I54Assembly

open PercLib.CriticalLRP Orchestration
open PercLib.CriticalLRP.Orchestration.M2
open PercLib.CriticalLRP.I54
open PercLib.CriticalLRP.I54Boundary

/-- Under `α < 2`, each of the three `HD` alternatives lies in strict Case 1.
The second alternative has `d > 6 > 3α`; the third is incompatible with
`α < 2`. -/
theorem threeAlpha_lt_of_hd_of_alpha_lt (M : SourceModelData)
    (hHD : HD M) (hα2 : M.α < 2) : 3 * M.α < (M.d : ℝ) := by
  rcases hHD with h1 | h2 | h3
  · exact h1
  · have hd6 : (6 : ℝ) < (M.d : ℝ) := by exact_mod_cast h2.1
    linarith
  · exfalso
    exact (ne_of_lt hα2) h3.2.1

/-- The only non-strict source regime left at `α < 2` is the fourth HD+
alternative, namely `d = 3α < 6` together with Hydro. -/
theorem strict_or_boundary_of_hdplus_of_alpha_lt (M : SourceModelData)
    (hHD : HDplus M) (hα2 : M.α < 2) :
    3 * M.α < (M.d : ℝ) ∨
      ((M.d : ℝ) = 3 * M.α ∧ (M.d : ℝ) < 6 ∧ Hydro M) := by
  rcases hHD with hHD | hboundary
  · exact Or.inl (threeAlpha_lt_of_hd_of_alpha_lt M hHD hα2)
  · exact Or.inr hboundary

/-- Corrected lower comparison for every source `HD` alternative at `α < 2`.
No boundary-window or pointwise two-point hypothesis is introduced. -/
theorem exists_hd_normalizedSourceBallAverage_lower (M : SourceModelData)
    (hHD : HD M) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) (hα2 : M.α < 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 1 ≤ r →
      c * r ^ (-(M.d : ℝ) + M.α) ≤ normalizedSourceBallAverage M r := by
  exact exists_caseOne_normalizedSourceBallAverage_lower M
    (threeAlpha_lt_of_hd_of_alpha_lt M hHD hα2) hsub htop hα2

/-- Corrected two-sided comparison on the complete `HD` source domain.  The
upper side consumes exactly the named Theorem-I.2.13 spatial-average input. -/
theorem exists_hd_normalizedSourceBallAverage_comparison_of_spatialTwoPointAverage
    (M : SourceModelData) (hHD : HD M) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) (hα2 : M.α < 2)
    (hupper : M2I215.SpatialTwoPointAverage M) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
      c * r ^ (-(M.d : ℝ) + M.α) ≤ normalizedSourceBallAverage M r ∧
        normalizedSourceBallAverage M r ≤ C * r ^ (-(M.d : ℝ) + M.α) := by
  exact exists_caseOne_normalizedSourceBallAverage_comparison_of_spatialTwoPointAverage
    M (threeAlpha_lt_of_hd_of_alpha_lt M hHD hα2) hsub htop hα2 hupper

/-- The corrected HD comparison identifies `η = 2 - α` in the usual
spatially averaged `Θ`-sense: `-d + 2 - η = -d + α`.  This is an exponent
packaging of the genuine two-sided bound, not an assertion that the ball
average is regularly varying or asymptotic to a constant times a power. -/
theorem exists_hd_spatiallyAveragedEta_two_sub_alpha_of_spatialTwoPointAverage
    (M : SourceModelData) (hHD : HD M) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) (hα2 : M.α < 2)
    (hupper : M2I215.SpatialTwoPointAverage M) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
      c * r ^ (-(M.d : ℝ) + 2 - (2 - M.α)) ≤ normalizedSourceBallAverage M r ∧
        normalizedSourceBallAverage M r ≤ C * r ^ (-(M.d : ℝ) + 2 - (2 - M.α)) := by
  simpa only [show -(M.d : ℝ) + 2 - (2 - M.α) = -(M.d : ℝ) + M.α by ring] using
    exists_hd_normalizedSourceBallAverage_comparison_of_spatialTwoPointAverage
      M hHD hsub htop hα2 hupper

/-- The equivalent exponent statement for the unnormalised source-ball mass:
`sum_{B_r} tau Θ r^(2-η)` with `η = 2 - α`. -/
theorem exists_hd_sourceBallMass_eta_two_sub_alpha_of_spatialTwoPointAverage
    (M : SourceModelData) (hHD : HD M) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) (hα2 : M.α < 2)
    (hupper : M2I215.SpatialTwoPointAverage M) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
      c * r ^ (2 - (2 - M.α)) ≤ sourceBallMass M r ∧
        sourceBallMass M r ≤ C * r ^ (2 - (2 - M.α)) := by
  obtain ⟨C, hC, hupp⟩ := hupper
  obtain ⟨c, hc, hlow⟩ := exists_caseOne_sourceBallMass_lower M
    (threeAlpha_lt_of_hd_of_alpha_lt M hHD hα2) hsub htop hα2
  refine ⟨c, C, hc, hC, fun r hr => ?_⟩
  exact ⟨by simpa only [show 2 - (2 - M.α) = M.α by ring] using hlow r hr,
    by simpa only [show 2 - (2 - M.α) = M.α by ring, sourceBallMass] using hupp r hr⟩

/-- **Conditional HD+ assembly, not a FULL-row claim.**  The lower strict case
is already discharged.  In the boundary case the hypothesis is exactly the
remaining coordinate-basis all-pairwise-distinct four-point limit from the
Hydro reduction; it is not a replacement for it by a scalar or diagonal
condition.  The conclusion uses the proof-consistent `r^(-d)` normalization. -/
theorem exists_hdplus_normalizedSourceBallAverage_comparison_of_spatialTwoPointAverage
    (M : SourceModelData) (hHD : HDplus M) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) (hα2 : M.α < 2)
    (hupper : M2I215.SpatialTwoPointAverage M)
    (hBoundaryDistinct : (M.d : ℝ) = 3 * M.α → (M.d : ℝ) < 6 → Hydro M →
      ∀ i : Fin M.d, DistinctSecondWindowLimit M (Pi.single i (1 : ℝ))) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
      c * r ^ (-(M.d : ℝ) + M.α) ≤ normalizedSourceBallAverage M r ∧
        normalizedSourceBallAverage M r ≤ C * r ^ (-(M.d : ℝ) + M.α) := by
  obtain ⟨C, hC, hupp⟩ :=
    exists_normalizedSourceBallAverage_upper_of_spatialTwoPointAverage M hupper
  rcases strict_or_boundary_of_hdplus_of_alpha_lt M hHD hα2 with hstrict | hboundary
  · obtain ⟨c, hc, hlow⟩ := exists_caseOne_normalizedSourceBallAverage_lower
      M hstrict hsub htop hα2
    exact ⟨c, C, hc, hC, fun r hr => ⟨hlow r hr, hupp r hr⟩⟩
  · obtain ⟨c, hc, hlow⟩ := exists_boundary_normalizedSourceBallAverage_lower_of_distinct
      M hsub htop hboundary.1 (by rw [← hboundary.1]; exact hboundary.2.1)
        hboundary.2.2 hα2
        (hBoundaryDistinct hboundary.1 hboundary.2.1 hboundary.2.2)
    exact ⟨c, C, hc, hC, fun r hr => ⟨hlow r hr, hupp r hr⟩⟩

end PercLib.CriticalLRP.I54Assembly

set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.I54Assembly.threeAlpha_lt_of_hd_of_alpha_lt
#print axioms PercLib.CriticalLRP.I54Assembly.strict_or_boundary_of_hdplus_of_alpha_lt
#print axioms PercLib.CriticalLRP.I54Assembly.exists_hd_normalizedSourceBallAverage_lower
#print axioms PercLib.CriticalLRP.I54Assembly.exists_hd_normalizedSourceBallAverage_comparison_of_spatialTwoPointAverage
#print axioms PercLib.CriticalLRP.I54Assembly.exists_hd_spatiallyAveragedEta_two_sub_alpha_of_spatialTwoPointAverage
#print axioms PercLib.CriticalLRP.I54Assembly.exists_hd_sourceBallMass_eta_two_sub_alpha_of_spatialTwoPointAverage
#print axioms PercLib.CriticalLRP.I54Assembly.exists_hdplus_normalizedSourceBallAverage_comparison_of_spatialTwoPointAverage
