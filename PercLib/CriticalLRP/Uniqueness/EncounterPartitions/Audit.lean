module

public import PercLib.CriticalLRP.Uniqueness.EncounterPartitions.Exclusion


/-!
# Axiom audit for compatible partitions and source-model top exclusion
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

#print axioms BKCompatible.card_compatible_partitions_aux
#print axioms BKCompatible.card_compatible_partitions_le
#print axioms BKCompatible.graphTrifurcation_openGraph_iff
#print axioms BKCompatible.armPartition_compatible
#print axioms BKCompatible.card_componentTrifurcation_le
#print axioms BKCompatible.card_trifurcationFilter_le_boundary_finset
#print axioms BKCompatible.trifurcationCount_le_encard_ordered_pairs
#print axioms BKCompatible.trifurcationCount_le_ennreal_ordered_pairs
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.lintegral_trifurcationCount_le_boundary
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.measure_hasInfiniteTrifurcation_eq_zero
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.not_ae_giantCount_eq_top
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.ae_giantCount_ne_top
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.ae_giantCount_le_one
