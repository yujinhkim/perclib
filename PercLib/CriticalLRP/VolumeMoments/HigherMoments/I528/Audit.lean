module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I528.Source
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I528.Russo.Monomial

/-! # I.5.28 general monomial partition algebra and finite Russo interface

This module exports the complete proved package. It deliberately does not state
an infinite-volume I.5.28 derivative or an I.5.29 asymptotic identity.
-/

set_option autoImplicit false
set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.I528.split_add_add_add_of_mem_splittingSet
#print axioms PercLib.CriticalLRP.I528.multiplicity_pos_iff
#print axioms PercLib.CriticalLRP.I528.sum_multiplicity
#print axioms PercLib.CriticalLRP.I528.orderedEval_displacement
#print axioms PercLib.CriticalLRP.I528.finiteWeightSum_union_sub_orderedEval
#print axioms PercLib.CriticalLRP.I528.finiteWeightSum_union_sub_sourceMonomial
#print axioms
  PercLib.CriticalLRP.I528.FiniteVolume.clusterWeightMoment_flip_sub_eq_restoredIncrement
#print axioms
  PercLib.CriticalLRP.I528.FiniteVolume.hasDerivAt_expectation_clusterWeightMoment_restoredIncrement
