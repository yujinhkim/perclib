/-
Axiom audit for the corrected source-facing Lemma I.5.6 wrappers.
-/
module

public import PercLib.CriticalLRP.Analysis.Lemma_I_5_6_Corrected.Main

/-! # Standard-axiom audit -/

set_option autoImplicit false
set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.Analysis.I56Corrected.lemma_I_5_6_corrected
#print axioms PercLib.CriticalLRP.Analysis.I56Corrected.pos_of_tendsto_div_mul_rpow
#print axioms PercLib.CriticalLRP.Analysis.I56Corrected.lemma_I_5_6_log_corrected

#print axioms PercLib.CriticalLRP.Analysis.I56Driver.lemma_I_5_6_of_driver
#print axioms PercLib.CriticalLRP.Analysis.I56Driver.lemma_I_5_6_of_errors_of_driver
#print axioms PercLib.CriticalLRP.Analysis.lemma_I_5_6_of_errors
#print axioms PercLib.CriticalLRP.Analysis.lemma_I_5_6_log_of_errors
