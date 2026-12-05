/- Axiom audit for the corrected I.5.10 source assembly and its retained refutation. -/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.HigherGladkovInfinite.SourceAssembly
public import PercLib.CriticalLRP.Analysis.I510SourceCounterexample

/-! # I.5.10 standard-axiom audit -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

#print axioms PercLib.CriticalLRP.Correlation.Gladkov.Higher.law_jointConn_sq_le_self
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.Higher.higherGladkov_sq_le_54_threePartitionMajorant_of_three_le_card_le_four
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.Higher.higherGladkov_sq_le_max_threePartitionMajorant_self_of_card_le_four
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.Higher.SourceModelData_higherGladkov_orderedFour_corrected
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.Higher.SourceModelData_higherGladkov_four_distinct_corrected
#print axioms PercLib.CriticalLRP.I510Cutoff.exists_lattice_cutoff_display_counterexample
