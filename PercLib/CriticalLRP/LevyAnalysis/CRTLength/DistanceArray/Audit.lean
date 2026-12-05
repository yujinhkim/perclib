module

public import PercLib.CriticalLRP.LevyAnalysis.CRTLength.DistanceArray.Main

/-! Standard-axiom audit for every substantive I.5.24 assembly export. -/

set_option linter.hashCommand false

open PercLib.CriticalLRP.CRTLength

#print axioms shapeTree_numLeaves
#print axioms card_treeEdge
#print axioms sourceShape_nonempty
#print axioms measurable_weightedDistanceArray
#print axioms measurable_scaleDistanceArray
#print axioms measurable_scaleEdges
#print axioms weightedLeafDistance_self
#print axioms weightedLeafDistance_comm
#print axioms weightedLeafDistance_nonneg
#print axioms weightedLeafDistance_triangle
#print axioms weightedDistanceArray_scaleEdges
#print axioms isProbabilityMeasure_distanceArray_map
#print axioms isProbabilityMeasure_uniformShapeAverage
#print axioms isProbabilityMeasure_exponentialDistanceArrayLaw
#print axioms isProbabilityMeasure_exponentialHalfDistanceArrayLaw
#print axioms theorem_I_5_24_conditional
#print axioms theorem_I_5_24_half_conditional
