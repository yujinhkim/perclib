/-
Axiom audit for the covariance-factoring packet.
-/
module

public import PercLib.CriticalLRP.I58Covariance.Main

/-! Principal I.5.8 covariance declarations whose axioms are audited. -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

#print axioms PercLib.CriticalLRP.I58Covariance.SourceModelData.cutLaw_twoCluster_gap
#print axioms PercLib.CriticalLRP.I58Covariance.SourceModelData.absCrossT3_le
#print axioms PercLib.CriticalLRP.I58Covariance.SourceModelData.absCrossT4_le
#print axioms PercLib.CriticalLRP.I58Covariance.SourceModelData.connectedZ_eq_connectedX_neg
#print axioms PercLib.CriticalLRP.I58Covariance.SourceModelData.tsum_ballWeight_absCrossT3_le
#print axioms PercLib.CriticalLRP.I58Covariance.SourceModelData.tsum_ballWeight_absCrossT4_le
#print axioms PercLib.CriticalLRP.I58Covariance.SourceModelData.abs_sum_crossT3_le_toReal_mixed
#print axioms PercLib.CriticalLRP.I58Covariance.SourceModelData.abs_sum_crossT4_le_toReal_mixed
#print axioms PercLib.CriticalLRP.I58Covariance.SourceModelData.abs_sum_crossT3_le_cutMoment_five_of_one
#print axioms PercLib.CriticalLRP.I58Covariance.SourceModelData.abs_sum_crossT4_le_cutMoments_of_one
