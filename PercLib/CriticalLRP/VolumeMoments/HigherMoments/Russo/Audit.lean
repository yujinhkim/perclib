/- Axiom audit for the higher ordinary-moment integrated Russo development. -/
module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.Russo.Source

/-!
# Higher-moment integrated Russo analysis: Audit.
-/

set_option linter.hashCommand false

open PercLib.CriticalLRP

#print axioms HigherMomentRusso.rhsMass_eq_excludedSum
#print axioms HigherMomentRusso.rhsMass_ne_top
#print axioms HigherMomentRusso.tsum_tsum_unexclPairWeight_le
#print axioms HigherMomentRusso.cutEdgeClosedWeight_mul_pivotalFlux_volPow
#print axioms HigherMomentRusso.tsum_lintegral_unexclEdgeWeight_sdiff_le
#print axioms HigherMomentRusso.integrable_envelope
#print axioms HigherMomentRusso.summable_two_deriv_mul_integral_envelope
#print axioms HigherMomentRusso.tsum_cutEdgeDeriv_mul_pivotalFlux_volPow_eq_rhsScalar
#print axioms HigherMomentRusso.tendsto_windowFlux
#print axioms HigherMomentRusso.measurable_rhsScalar
#print axioms HigherMomentRusso.rhsMass_le_window
#print axioms HigherMomentRusso.windowFlux_le_majorant
#print axioms HigherMomentRusso.integral_rhsScalar_eq_sub_offCorner
#print axioms HigherMomentRusso.integral_rhsScalar_eq_sub
#print axioms HigherMomentRusso.ac_and_ae_cutMomentReal
#print axioms HigherMomentRusso.exists_momOf_regularity_tail
#print axioms HigherMomentRusso.exists_case2_moment_asymptotic_all_of_russo
