/-
Integrated from member packet `smx9fpg1a/m6` after coordinator source review
and independent strict compilation. The full member-relative source mapping is
retained in this batch's integration documentation. This is PARTIAL support,
not a FULL numbered-row promotion.
-/
/-
# Axiom audit for the I.5.13 quantitative coefficient-rate packet
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I513.LogRate.Main

/-! Standard-axiom reports for the scalar obstructions and conditional closure. -/

set_option autoImplicit false
set_option linter.hashCommand false

open PercLib.CriticalLRP.Orchestration.I513.LogRate

#print axioms isLogErrorFunction_log_rpow_neg_three_halves
#print axioms not_isBigO_log_rpow_neg_three_halves_log_sq
#print axioms exists_isLogErrorFunction_not_isBigO_log_sq
#print axioms not_isBigO_rpow_two_sub_alpha_mul_log_sq_of_alpha_lt_two
#print axioms isBigO_rpow_two_sub_alpha_mul_of_two_le_alpha
#print axioms SourceModelData.exists_sourceError_le_log_sq_of_rates
#print axioms SourceModelData.exists_sourceLeading_log_sq_of_rates
#print axioms SourceModelData.exists_sourceLeading_log_sq_of_rates_of_two_le_alpha
#print axioms SourceModelData.exists_compact_tail_ae_hasDerivAt_log_sq_of_rates
