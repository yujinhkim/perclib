module

public import PercLib.CriticalLRP.LevyAnalysis.I530.StableTreeRecurrence.Basic

/-!
# Axiom audit for canonical stable tree recurrence and polynomial differentiation
-/

set_option autoImplicit false
set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.LevyAnalysis.stable_tree_recurrence
#print axioms PercLib.CriticalLRP.LevyAnalysis.hasDerivAt_parametricIntegral_stable_tree
#print axioms PercLib.CriticalLRP.LevyAnalysis.spatialIntegral_stable_tree_scaling
#print axioms PercLib.CriticalLRP.LevyAnalysis.tendsto_integral_norm_stableIndependentProduct_mul_linearMonomial
#print axioms PercLib.CriticalLRP.LevyAnalysis.tendsto_integral_norm_stableIndependentProduct_mul_exp
