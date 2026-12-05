/-
Integrated from member packet `smx9gn1vj/m6` after coordinator source review
and independent strict compilation. The full member-relative source mapping is
retained in this batch's integration documentation. This is PARTIAL support,
not a FULL numbered-row promotion.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.I535.SourceTreeScaling.Basic

/-!
# Axiom audit for arbitrary-source stable stopped-kernel tree scaling
-/

set_option autoImplicit false
set_option linter.hashCommand false

open PercLib.CriticalLRP.LevyAnalysis.I535

#print axioms SourceSpace.stableScaledKappaEReal_unit_eq_mul_scaled
#print axioms SourceSpace.spatialIntegral_stableSource_tree_scaling
#print axioms SourceSpace.sourceStableScaledDisplacementReal_unit_eq_mul_scaled
#print axioms SourceSpace.spatialIntegral_sourceStableDisplacement_tree_scaling
#print axioms SourceSpace.stableUnitKappaEReal_eq_sourceDisplacementDensity_ae
