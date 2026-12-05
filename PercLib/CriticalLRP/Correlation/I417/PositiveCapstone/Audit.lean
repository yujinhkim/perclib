module

public import PercLib.CriticalLRP.Correlation.I417.PositiveCapstone.Basic
public import PercLib.CriticalLRP.Correlation.I417.General.QZeroDiagonal.Main

/-!
# Axiom audit for the positive-index I.4.17 capstone and boundary evidence
-/

set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.I417IndependentAudit.markedGapPoly_eq_source_normal_form
#print axioms PercLib.CriticalLRP.I417IndependentAudit.two_sided_basepoint_of_transitive
#print axioms PercLib.CriticalLRP.I417IndependentAudit.no_natural_coefficient_bound_zero_zero
#print axioms PercLib.CriticalLRP.I417IndependentAudit.rawDiff_self
#print axioms PercLib.CriticalLRP.I417IndependentAudit.no_natural_coefficient_bound_one_zero
#print axioms PercLib.CriticalLRP.I417IndependentAudit.markedGapPoly_zero_zero_upper_false
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.no_perVertex_twoTerm_constants
