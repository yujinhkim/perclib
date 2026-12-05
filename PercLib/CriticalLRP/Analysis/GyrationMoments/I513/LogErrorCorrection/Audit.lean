/-
Integrated from `.ultramath/smx9k2mqq/m11` after coordinator source review
and strict compilation. This is a PARTIAL erratum, not a FULL row promotion.
-/
/-
# Axiom audit for the corrected I.5.13 coefficient layer
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I513.LogErrorCorrection.Main

/-! Standard-only axiom reports for every principal new theorem. -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

open PercLib.CriticalLRP.Orchestration.I513.LogErrorCorrection

#print axioms one_add_mul_isLogErrorFunction
#print axioms exists_logError_factors_with_slow_coefficient_products
#print axioms SourceModelData.isLogErrorFunction_p2H_of_HD23
#print axioms SourceModelData.riemannRatioError_isLogErrorFunction
#print axioms SourceModelData.firstCoefficientError_isLogErrorFunction_of_HD23
#print axioms SourceModelData.secondCoefficientError_isLogErrorFunction_of_HD23
#print axioms SourceModelData.secondCoefficientError_eq_kernelError_of_zero_errors
#print axioms SourceModelData.exists_betaAbsDeriv_mul_fourTermBracket_sub_multiplicativeLeading_bound
#print axioms SourceModelData.exists_compact_tail_ae_hasDerivAt_multiplicativeLeading
