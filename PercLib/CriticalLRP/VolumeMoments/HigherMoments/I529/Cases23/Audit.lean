/-
Independently reviewed I.5.29 Cases-2/3 partial component.
See docs/CRITICAL_LRP_CASES23_HIGH_LOOP.md for exact residual obligations.
-/

module
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I529.Cases23.Expectation

/-!
Axiom audit for the independently reviewed I.5.29 Cases-2/3 high-loop partial packet.
-/
set_option linter.hashCommand false
#print axioms PercLib.CriticalLRP.I529Cases23.Kpow_comm_of_comm
#print axioms PercLib.CriticalLRP.I529Cases23.cutPolyK_add
#print axioms PercLib.CriticalLRP.I529Cases23.cutPolyK_comm
#print axioms PercLib.CriticalLRP.I529Cases23.cutPolyK_translate
#print axioms PercLib.CriticalLRP.I529Cases23.cutPolyK_summable_row
#print axioms PercLib.CriticalLRP.I529Cases23.cutPolyK_entry_le
#print axioms PercLib.CriticalLRP.I529Cases23.cutPolyK_summable_sq_row
#print axioms PercLib.CriticalLRP.I529Cases23.latticeEuclidean_sub
#print axioms PercLib.CriticalLRP.I529Cases23.euclideanWeight_neg
#print axioms PercLib.CriticalLRP.I529Cases23.euclideanWeight_sub_comm
#print axioms PercLib.CriticalLRP.I529Cases23.weightedCutEdge_nonneg
#print axioms PercLib.CriticalLRP.I529Cases23.weightedCutEdge_comm
#print axioms PercLib.CriticalLRP.I529Cases23.tsum_weightedCutEdge
#print axioms PercLib.CriticalLRP.I529Cases23.summable_weightedCutEdge
#print axioms PercLib.CriticalLRP.I529Cases23.summable_and_tsum_mul_le_sqrt_mul_sqrt
#print axioms PercLib.CriticalLRP.I529Cases23.summable_splitSquareTerm_and_splitSquareFactor_eq
#print axioms PercLib.CriticalLRP.I529Cases23.tsum_sq_cutPolyK
#print axioms PercLib.CriticalLRP.I529Cases23.splitSquareFactor_eq
#print axioms PercLib.CriticalLRP.I529Cases23.splitPathDiagram_le_sqrt_splitSquareFactor
#print axioms PercLib.CriticalLRP.I529Cases23.splitPathDiagram_le_sqrt_diagonal_mul_spatialMoment
#print axioms PercLib.CriticalLRP.I529Cases23.exists_splitPathDiagram_polygon_envelope
#print axioms PercLib.CriticalLRP.I529Cases23.ofReal_cutSpatialMoment
