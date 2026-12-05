module
public import PercLib.CriticalLRP.Analysis.BurtonKeane.BKCount
public import PercLib.CriticalLRP.Analysis.BurtonKeane.NaiveCountFalse
/-! # Joint Burton–Keane axiom audit -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

#print axioms BKCount.branchCount_le_degree
#print axioms BKCount.branchCount_mono
#print axioms BKCount.two_le_degree_of_mem_support
#print axioms BKCount.eq_left_or_eq_right_of_mem_support
#print axioms BKCount.exists_degree_le_one_of_isAcyclic
#print axioms BKCount.branchMeets_restrict
#print axioms BKCount.branchCount_induce_compl
#print axioms BKCount.card_degree_three_le_card_degree_one
#print axioms BKCount.tree_branchCount
#print axioms BKCount.naiveCount_bot
#print axioms BKCount.branchCount_bot
#print axioms BKCount.naiveCount_three
#print axioms BKCount.naive_unbounded
