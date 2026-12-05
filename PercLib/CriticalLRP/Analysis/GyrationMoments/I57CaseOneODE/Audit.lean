module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57CaseOneODE.Zero

/-! Axiom audit for the Case-1 normalized second directional-moment ODE. -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

#print axioms PercLib.CriticalLRP.I57CaseOneODE.i57CaseOneODEError
#print axioms PercLib.CriticalLRP.I57CaseOneODE.SourceModelData.i57CaseOneODEError_isLogErrorFunction
#print axioms PercLib.CriticalLRP.I57CaseOneODE.SourceModelData.sourceLeading_pos
#print axioms PercLib.CriticalLRP.I57CaseOneODE.SourceModelData.normalized_derivative_error_bound_aux
#print axioms PercLib.CriticalLRP.I57CaseOneODE.SourceModelData.exists_caseOne_normalized_secondDisplacementMoment_ode

#print axioms PercLib.CriticalLRP.I57CaseOneODE.SourceModelData.exists_caseOne_normalized_secondDisplacementMoment_ode_zero
