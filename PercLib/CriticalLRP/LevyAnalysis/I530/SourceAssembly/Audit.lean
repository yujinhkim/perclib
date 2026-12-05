/-
Integrated from `.ultramath/smx9u3mr3/m5/I530SourceAssembly/Audit.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Imported from the reviewed smx9u3mr3 packet; remaining source inputs stay explicit.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.I530.SourceAssembly.Replacement

/-!
# Foundational audit for the arbitrary-source Laplace/replacement assembly
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

open PercLib.CriticalLRP.LevyAnalysis.I530.SourceAssembly

#print axioms hasDerivAt_radialCoshExponent_smul
#print axioms levyCoshPsi_sourceModel_eq_radial
#print axioms sourceBallCoshDefect_eq_radial
#print axioms hasDerivAt_levyCoshPsi_sourceModel_ray
#print axioms integral_exp_sourceStableKernel
#print axioms integral_exp_stableScaledKappaEReal
#print axioms integrable_exp_mul_sourceStableKernel
#print axioms hasDerivAt_integral_exp_stableScaledKappaEReal
#print axioms integral_sourceBallIndicator_exp
#print axioms integrable_sourceBallIndicator_mul_exp
#print axioms integral_sourceStableReplacement_exp
#print axioms hasDerivAt_integral_exp_eq_alpha_sourceReplacement
