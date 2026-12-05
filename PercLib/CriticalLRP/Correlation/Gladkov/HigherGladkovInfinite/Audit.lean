/-
Axiom audit for the native higher-Gladkov finite-to-infinite transport.
-/

module

public import PercLib.CriticalLRP.Correlation.Gladkov.HigherGladkovInfinite.Main

/-!
# Axiom audit

Every substantive public theorem in the transport is printed here.  Long fully
qualified names are intentional in this audit-only module.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

#print axioms PercLib.CriticalLRP.Correlation.Gladkov.Higher.measurableSet_jointConn_finite
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.Higher.law_jointConn_eq_of_offDiagonal
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.Higher.higherGladkov_sq_le_majorant_finite_native
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.Higher.internalJointConn_subset_jointConn
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.Higher.law_internalJointConn_map_eq_restrict
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.Higher.iInter_finset_eq_iUnion_iInter_of_monotone
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.Higher.jointConn_eq_iUnion_internalJointConn
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.Higher.tendsto_internalJointConn_probability
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.Higher.higherGladkovMajorant_restrict_le
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.Higher.higherGladkov_sq_le_majorant_window
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.Higher.higherGladkov_sq_le_majorant_of_finite_exhaustion
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.Higher.higherGladkov_sq_le_majorant_countable_native
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.Higher.higherGladkov_four_sq_le_54_majorant_countable_native
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.Higher.higherGladkov_four_sq_le_54_threePartitionMajorant_countable_native
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.Higher.SourceModelData_higherGladkov_four_sq_le_54_threePartitionMajorant_cutLaw
