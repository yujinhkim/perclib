module

public import PercLib.CriticalLRP.LevyAnalysis.I530.CovarianceRecurrence.Basic

/-!
# Axiom audit for arbitrary positive-definite covariance Brownian recurrence
-/

set_option autoImplicit false
set_option linter.hashCommand false

#print axioms
  PercLib.CriticalLRP.LevyAnalysis.hasDerivAt_integral_euclidean_clockHeat_at
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.hasDerivAt_posDefBrownianClockKernel_at
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.integrable_exp_mul_posDefBrownianResolventDensity_at_rate
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.posDefBrownianGammaTwoDensityAt_le_rateHalf
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.integrable_plainPosDefBrownianRate_spatialIntegrand
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.integrable_plainPosDefBrownianDominant
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.norm_sum_parametricReplacedIntegrand_plainPosDef_le
set_option linter.style.longLine false in
#print axioms
  PercLib.CriticalLRP.TreeRecurrence.spatialIntegral_eq_scaled_parametricIntegral_of_kernel_scaling_homogeneous
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.spatialIntegral_plainPosDefBrownian_scaling
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.hasDerivAt_parametricIntegral_plainPosDefBrownian
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.posDef_brownian_tree_recurrence
