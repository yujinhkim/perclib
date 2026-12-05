module
public import PercLib.CriticalLRP.Uniqueness.BoundaryEscape.Box.Basic

/-! # Axiom audit for weighted Følner escape and the source box limit. -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

#print axioms BKCount.displacementEscapeMass
#print axioms BKCount.exit_subset_symmDiff
#print axioms BKCount.exit_card_le_toReal_count_symmDiff
#print axioms BKCount.tendsto_exit_card_div_card_of_addFoelner
#print axioms BKCount.tendsto_displacementEscapeMass_div_card_of_addFoelner
#print axioms BKCount.displacementEscapeMass_eq_ordered
#print axioms BKCount.displacementEscapeMass_nonneg

#print axioms PercLib.CriticalLRP.Orchestration.sourceDisplacementWeight
#print axioms PercLib.CriticalLRP.Orchestration.sourceDisplacementWeight_sub
#print axioms PercLib.CriticalLRP.Orchestration.summable_sourceDisplacementWeight
#print axioms PercLib.CriticalLRP.Orchestration.sourceDisplacementWeight_nonneg
#print axioms PercLib.CriticalLRP.Orchestration.lintegral_boundary_le_ofReal_displacementEscapeMass
#print axioms PercLib.CriticalLRP.Orchestration.tendsto_critical_boundary_intensity_of_addFoelner

#print axioms BKCount.exit_box_subset_sdiff
#print axioms BKCount.tendsto_box_card_ratio
#print axioms BKCount.tendsto_box_shell_div_card
#print axioms BKCount.tendsto_exit_box_div_card
#print axioms BKCount.encard_translate_symmDiff_le
#print axioms BKCount.toReal_count_symmDiff_div_le
#print axioms BKCount.isAddFoelner_box
#print axioms PercLib.CriticalLRP.Orchestration.tendsto_critical_boundary_intensity_box

#print axioms PercLib.Percolation.Bond.lintegral_encard_boundary_pairs
