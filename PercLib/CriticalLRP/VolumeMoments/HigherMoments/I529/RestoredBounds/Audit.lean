/-
Reviewed completed partial package from smx9ymoo4; named inputs remain explicit.
No FULL-row promotion is claimed by this migration comment.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I529.RestoredBounds.Series

/-! # Standard-axiom audit for the restored I.5.29 predecessor packet -/

set_option autoImplicit false
set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.I529.restoredSplitEnvelope_nonneg
#print axioms PercLib.CriticalLRP.I529.restoredIncrementEnvelope_order_zero
#print axioms PercLib.CriticalLRP.I529.abs_restoredSplitTerm_le_envelope
#print axioms PercLib.CriticalLRP.I529.abs_restoredIncrement_le_envelope
#print axioms PercLib.CriticalLRP.I529.restoredSplitEnvelope_mono
#print axioms PercLib.CriticalLRP.I529.restoredIncrementEnvelope_mono
#print axioms PercLib.CriticalLRP.I529.abs_restoredIncrementReal_le_majorant
#print axioms PercLib.CriticalLRP.I529.abs_orientedRestoredIncrement_le_majorant_of_finite
#print axioms PercLib.CriticalLRP.I529.measurable_restoredIncrement_truncatedCluster
#print axioms PercLib.CriticalLRP.I529.tendsto_integral_orientedRestoredIncrement
#print axioms PercLib.CriticalLRP.I529.abs_closedRestoredIncrementReal_le_majorant
#print axioms PercLib.CriticalLRP.I529.tendsto_integral_closedRestoredIncrement_mk
#print axioms PercLib.CriticalLRP.I529.tendsto_integral_sourceClosedRestoredIncrement_mk
#print axioms PercLib.CriticalLRP.I529.tendsto_scaled_integral_sourceClosedRestoredIncrement_mk
#print axioms PercLib.CriticalLRP.I529.abs_sourceClosedRestoredIncrementReal_le_majorant
#print axioms PercLib.CriticalLRP.I529.abs_integral_sourceClosedRestoredIncrementReal_le

#print axioms PercLib.CriticalLRP.I529.tendsto_tsum_integral_sourceClosedRestoredIncrement
#print axioms PercLib.CriticalLRP.I529.tendsto_scaled_tsum_integral_sourceClosedRestoredIncrement
#print axioms PercLib.CriticalLRP.I529.tendsto_tsum_cutEdgeDeriv_mul_pivotalFlux
