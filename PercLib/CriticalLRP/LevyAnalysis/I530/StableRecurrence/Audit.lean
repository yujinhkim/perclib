module

public import PercLib.CriticalLRP.LevyAnalysis.I530.StableRecurrence.Basic

/-!
# Axiom audit for stable stopped-kernel scaling and Laplace moments
-/

set_option autoImplicit false
set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.LevyAnalysis.hasDerivAt_levyCoshPsi_ray_one
#print axioms PercLib.CriticalLRP.LevyAnalysis.piLamFourierDensity_scaling
#print axioms PercLib.CriticalLRP.LevyAnalysis.piLamStoppedFourierDensity_scaling
#print axioms PercLib.CriticalLRP.LevyAnalysis.integral_exp_mul_stoppedFourierDensity_scaling
#print axioms PercLib.CriticalLRP.LevyAnalysis.hasDerivAt_integral_exp_stoppedFourierDensity
#print axioms PercLib.CriticalLRP.LevyAnalysis.integral_stableReplacement_exp
#print axioms PercLib.CriticalLRP.LevyAnalysis.integral_stableRatio_mul_exp_eq_slope
#print axioms PercLib.CriticalLRP.LevyAnalysis.spatialIntegral_plainStableStoppedFourier_scaling
#print axioms PercLib.CriticalLRP.LevyAnalysis.prod_sub_eq_sum_repl

