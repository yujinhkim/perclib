module

public import PercLib.CriticalLRP.LevyAnalysis.I530.StableTransport.Basic

/-!
# Axiom audit for Jacobian-exact linear stable-tree transport
-/

set_option autoImplicit false
set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.LevyAnalysis.stable_tree_recurrence_linearTransport
#print axioms PercLib.CriticalLRP.LevyAnalysis.stable_tree_recurrence_linearTransport_normalized
#print axioms PercLib.CriticalLRP.LevyAnalysis.stableTransportedReplacement_apply
#print axioms PercLib.CriticalLRP.LevyAnalysis.volume_stableTransportedUnitBall
#print axioms PercLib.CriticalLRP.LevyAnalysis.map_volume_stableLinearEquiv
#print axioms PercLib.CriticalLRP.LevyAnalysis.withDensity_stableTransportedStoppedKernel
#print axioms PercLib.CriticalLRP.LevyAnalysis.flatNorm_no_linear_inner_product_model
