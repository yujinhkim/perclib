/-
Reviewed conditional normalized leading assembly from smx9ymoo4/m2.
Restored/mixed-cluster and common moment inputs remain explicit.
-/

/-
Standard-logic audit for the actual restored-splitting I.5.29 assembly.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I529.Leading.Assembly

/-! # Substantial exports -/

set_option autoImplicit false
set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.I529.restoredIncrementReal_eq_sum_splitting
#print axioms PercLib.CriticalLRP.I529.closedRestoredIncrementReal_eq_sum_splitting
#print axioms PercLib.CriticalLRP.I529.sourceClosedRestoredIncrementReal_eq_sum_splitting
#print axioms PercLib.CriticalLRP.I529.tsum_sourceClosedRestoredIncrementReal_eq_sum_splittingFlux
#print axioms PercLib.CriticalLRP.I529.finiteWeightSum_oldSplitFactors
#print axioms PercLib.CriticalLRP.I529.finiteWeightSum_newSplitFactors
#print axioms PercLib.CriticalLRP.I529.finiteWeightSum_newTranslatedSplitFactors
#print axioms PercLib.CriticalLRP.I529.restoredSplitTerm_eq_attachment_bridge_new_old
#print axioms PercLib.CriticalLRP.I529.rootedClusterProductReal_oldSplit_eq_of_finite
#print axioms PercLib.CriticalLRP.I529.clusterProductReal_newSplit_eq_of_finite
#print axioms PercLib.CriticalLRP.I529.splittingContribution_eq_residual_add_ball_mul_factor
#print axioms
  PercLib.CriticalLRP.I529.SourceModelData.hasDerivAt_sourceMonomial_eq_sum_splittingContribution
#print axioms PercLib.CriticalLRP.I529.abs_residual_add_ball_sub_scaled_le
#print axioms PercLib.CriticalLRP.I529.tendsto_sourceBridgeBallSum_div_rpow_sub_integral
#print axioms PercLib.CriticalLRP.I529.abs_splittingContribution_sub_scaledLeading_le
#print axioms PercLib.CriticalLRP.I529.abs_splittingContribution_sub_scaledLeading_le_common
#print axioms PercLib.CriticalLRP.I529.tendsto_normalized_actualSplittingRate
