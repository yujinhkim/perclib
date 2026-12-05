module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57Uniform.Main

/-! # Axiom audit for the uniform I.5.7 assembly -/

set_option autoImplicit false
set_option linter.hashCommand false

open PercLib.CriticalLRP.I57Uniform

#print axioms PercLib.CriticalLRP.I57Uniform.DirectionalGyrationLower
#print axioms PercLib.CriticalLRP.I57Uniform.normalized_error_of_multiplicative_bound
#print axioms PercLib.CriticalLRP.I57Uniform.isLogErrorFunction_log_rpow_neg_two
#print axioms PercLib.CriticalLRP.I57Uniform.isLogErrorFunction_abs
#print axioms PercLib.CriticalLRP.I57Uniform.exists_hd_sourceLeading_log_bound
#print axioms PercLib.CriticalLRP.I57Uniform.exists_hd_normalized_tail
#print axioms PercLib.CriticalLRP.I57Uniform.exists_hd_exact_error_interface
#print axioms PercLib.CriticalLRP.I57Uniform.exists_i57_exact_error_interface_of_HDplus
#print axioms PercLib.CriticalLRP.I57Uniform.exists_i57_logError_interface_of_HD
#print axioms PercLib.CriticalLRP.I57Uniform.forall_i57_exact_error_interface_of_HDplus
