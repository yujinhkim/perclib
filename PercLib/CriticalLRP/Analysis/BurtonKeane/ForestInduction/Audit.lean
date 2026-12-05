module
public import PercLib.CriticalLRP.Analysis.BurtonKeane.ForestInduction.Basic

/-!
# Axiom audit for general finite forest counting.
-/

set_option linter.hashCommand false

#print axioms BKCount.branchMeets_mono_graph
#print axioms BKCount.branchCount_mono_graph
#print axioms BKCount.tree_branchCount_general_aux
#print axioms BKCount.tree_branchCount_general
#print axioms BKCount.forest_branchCount
