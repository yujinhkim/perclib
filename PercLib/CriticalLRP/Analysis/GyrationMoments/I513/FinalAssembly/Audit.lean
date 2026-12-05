module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I513.FinalAssembly.Main

/-! Standard-only axiom audit for the corrected conditional I.5.13 assembly. -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

open PercLib.CriticalLRP.Orchestration.I513.FinalAssembly

#print axioms isLogErrorFunction_zero
#print axioms exists_i513_multiplicative_logError_of_ne_zero
#print axioms exists_i513_multiplicative_logError
#print axioms exists_compact_tail_ae_hasDerivAt_i513_multiplicative_of_ne_zero
#print axioms exists_compact_tail_ae_hasDerivAt_i513_multiplicative
