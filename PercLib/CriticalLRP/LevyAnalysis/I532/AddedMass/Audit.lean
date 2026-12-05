module

public import PercLib.CriticalLRP.LevyAnalysis.I532.AddedMass.Basic

/-!
Coordinator axiom audit of the genuine independent-shift added-mass coupling.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

#print axioms PercLib.CriticalLRP.Orchestration.I532.AddedMass.measurableSet_addedGhostSet
#print axioms PercLib.CriticalLRP.Orchestration.I532.AddedMass.measurableSet_addedBlockSet
#print axioms PercLib.CriticalLRP.Orchestration.I532.AddedMass.source_union_law
#print axioms PercLib.CriticalLRP.Orchestration.I532.AddedMass.source_fst_law
#print axioms PercLib.CriticalLRP.Orchestration.I532.AddedMass.addedBlockSet_measure_le
#print axioms PercLib.CriticalLRP.Orchestration.I532.AddedMass.shapeGhostSet_le_exitBound
#print axioms PercLib.CriticalLRP.Orchestration.I532.AddedMass.lintegral_cappedClusterMass_eq_tsum
#print axioms PercLib.CriticalLRP.Orchestration.I532.AddedMass.coupledMeasure_addedGhostSet_le_lintegral_cappedClusterMass
#print axioms PercLib.CriticalLRP.Orchestration.I532.AddedMass.source_addedGhostSet_le
#print axioms PercLib.CriticalLRP.Orchestration.I532.AddedMass.mul_addedClusterVol_tail_le_addedGhost
#print axioms PercLib.CriticalLRP.Orchestration.I532.AddedMass.source_mul_addedClusterVol_tail_le
#print axioms PercLib.CriticalLRP.Orchestration.I532.AddedMass.source_mul_addedClusterVol_realTail_le
