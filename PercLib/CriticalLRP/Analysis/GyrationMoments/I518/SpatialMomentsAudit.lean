/-
Integrated from `.ultramath/smx9k2mqq/m7` after coordinator source review
and strict compilation. This is PARTIAL support for I.5.18, not FULL.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I518.SpatialMoments

/-!
# Axiom audit for arbitrary-order I.5.18 spatial-moment regularity
-/

set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.I518.directional_pow_le_clusterVol_toReal
#print axioms PercLib.CriticalLRP.I518.higher_spatialMomentENN_le
#print axioms PercLib.CriticalLRP.I518.higher_displacementMoment_le
#print axioms PercLib.CriticalLRP.I518.higher_displacementMoment_ne_top_of_cutMoment
#print axioms PercLib.CriticalLRP.I518.higher_displacementMoment_ne_top_of_one
#print axioms PercLib.CriticalLRP.I518.higher_displacementMoment_ne_top_of_subcritical_first
#print axioms PercLib.CriticalLRP.I518.exists_higherDisplacementMoment_ac_flux_of_subcritical_first
