/-
# Axiom audit for the I.5.13 coefficient-normalization audit
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I513.CoefficientGap.Main

/-! Standard Lean axiom audit for the coefficient-normalization development. -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

#print axioms PercLib.CriticalLRP.Orchestration.I513.CoefficientGap.abs_normalized_three_mul_sub_one_le
#print axioms PercLib.CriticalLRP.Orchestration.I513.CoefficientGap.abs_normalized_second_sub_one_le
#print axioms PercLib.CriticalLRP.Orchestration.I513.CoefficientGap.isBigO_normalized_three_mul_sub_one
#print axioms PercLib.CriticalLRP.Orchestration.I513.CoefficientGap.isBigO_normalized_second_sub_one
#print axioms PercLib.CriticalLRP.Orchestration.I513.CoefficientGap.inv_isBigO_log_rpow_neg_two
#print axioms PercLib.CriticalLRP.Orchestration.I513.CoefficientGap.SourceModelData.kernel_ball_standardizationFactor
#print axioms PercLib.CriticalLRP.Orchestration.I513.CoefficientGap.SourceModelData.firstCoefficient_sub_source_normalized
#print axioms PercLib.CriticalLRP.Orchestration.I513.CoefficientGap.SourceModelData.secondCoefficient_sub_source_exact
#print axioms PercLib.CriticalLRP.Orchestration.I513.CoefficientGap.SourceModelData.exists_riemann_relative_error_bound
#print axioms PercLib.CriticalLRP.Orchestration.I513.CoefficientGap.SourceModelData.firstCoefficient_sub_source_isBigO_log_sq_of_rates
#print axioms PercLib.CriticalLRP.Orchestration.I513.CoefficientGap.SourceModelData.secondCoefficient_sub_source_isBigO_log_sq_of_rates
