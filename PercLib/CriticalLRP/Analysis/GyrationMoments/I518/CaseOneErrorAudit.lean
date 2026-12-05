/-
Integrated from `.ultramath/smx9k2mqq/m7` after coordinator source review
and strict compilation. This is PARTIAL support for I.5.18, not FULL.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I518.CaseOneError

/-!
# Axiom audit for strict-Case-1 higher mixed-window estimates
-/

set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.I518.clusterVol_sq_mul_higherSpatialMomentENN_le
#print axioms PercLib.CriticalLRP.I518.higherMixedSpatialRemainder_le_treeGraph
#print axioms PercLib.CriticalLRP.I518.div_le_const_mul_cube_div_of_le
#print axioms PercLib.CriticalLRP.I518.higherMixedSpatialRatio_le_of_one
#print axioms PercLib.CriticalLRP.I518.eventually_higherMixedSpatialRatio_le_of_firstMomentUpper
#print axioms PercLib.CriticalLRP.I518.tendsto_higherMixedSpatialRatio_of_firstMomentUpper
#print axioms PercLib.CriticalLRP.I518.tendsto_higherMixedSpatialRatio_of_caseOne
#print axioms PercLib.CriticalLRP.I518.higherVolumeWindowRatio_le_of_one
#print axioms PercLib.CriticalLRP.I518.tendsto_higherVolumeWindowRatio_of_caseOne
