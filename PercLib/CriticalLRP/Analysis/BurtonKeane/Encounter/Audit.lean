module
public import PercLib.CriticalLRP.Analysis.BurtonKeane.Encounter.Basic

/-! # Axiom audit for original-graph deleted-component forest reduction. -/

set_option autoImplicit false
set_option linter.hashCommand false

#print axioms BKCount.reachable_of_not_mem_support_of_attachments
#print axioms BKCount.not_reachable_centre_of_attachments
#print axioms BKCount.exists_attachmentForest
#print axioms BKCount.not_mem_support_deleteIncidenceSet
#print axioms BKCount.exists_deletedComponent_forest
#print axioms BKCount.exists_deletedComponent_forest_card
#print axioms BKCount.reachable_deleteIncidenceSet_iff
#print axioms BKCount.exists_deletedComponent_trifurcation
#print axioms BKCount.forest_branchCount
