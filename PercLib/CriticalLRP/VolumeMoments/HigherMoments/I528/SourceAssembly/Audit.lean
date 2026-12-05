/-
Integrated from `.ultramath/smx9u3mr3/m4/src/I528M4/Audit.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Imported from the reviewed smx9u3mr3 packet; remaining source inputs stay explicit.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I528.SourceAssembly.Assembly
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I528.SourceAssembly.SharedError
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I528.SourceAssembly.Transport

/-! # Central standard-logic audit for the I.5.28/I.5.29 components -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

#print axioms PercLib.CriticalLRP.I528.hasDerivAt_integral_clusterWeightTrunc
#print axioms PercLib.CriticalLRP.I528.flipDiff_clusterWeightTrunc_eq_orientedRestoredIncrement
#print axioms
  PercLib.CriticalLRP.I528.hasDerivAt_integral_clusterProductReal_of_two_sided_window
#print axioms
  PercLib.CriticalLRP.I528.SourceModelData.cutEdgeDeriv_mul_pivotalFlux_clusterWeightTrunc_oriented
#print axioms PercLib.CriticalLRP.I528.multisetEval_smul
#print axioms PercLib.CriticalLRP.I528.bridgeProduct_smul
#print axioms PercLib.CriticalLRP.I528.rate_mul_scaledBall_eq_rate_mul_bridgeCorrection
#print axioms PercLib.CriticalLRP.I528.thirdDegree_zero_of_forall_card_eq_zero
#print axioms
  PercLib.CriticalLRP.I528.SourceModelData.hasDerivAt_integral_clusterProductReal_of_two_sided_window
#print axioms
  PercLib.CriticalLRP.I528.SourceModelData.integral_connects_indicator_shift_real
#print axioms
  PercLib.CriticalLRP.I528.SourceModelData.tsum_tsum_integral_connects_indicator_shift_real
#print axioms PercLib.CriticalLRP.I528.tendsto_orientedRestoredIncrementReal_of_finite
#print axioms PercLib.CriticalLRP.I528.tsum_cutEdgeDeriv_mul_pivotalFlux_eq_sourceClosed
#print axioms
  PercLib.CriticalLRP.I528.SourceModelData.hasDerivAt_sourceMonomial_of_two_sided_window
#print axioms PercLib.CriticalLRP.I528.abs_sum_le_card_mul_of_forall
#print axioms PercLib.CriticalLRP.I528.abs_rate_sum_sub_le_shared
#print axioms PercLib.CriticalLRP.I528.tendsto_normalized_rate_sum_sub
