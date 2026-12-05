module

public import PercLib.CriticalLRP.Analysis.Cutoff.I42.Capstone.Main

/-! Axiom audit for Proposition I.4.2 at arbitrary normalized sources. -/

set_option autoImplicit false
set_option linter.hashCommand false

#check @PercLib.CriticalLRP.PropositionI42Source.isLogErrorFunction_cutE1_of_nablaTail
#check @PercLib.CriticalLRP.PropositionI42Source.isLogErrorFunction_p2H_of_triangle_logTail
#check @PercLib.CriticalLRP.PropositionI42Source.propositionI42_of_phase_disjunction

#print axioms PercLib.CriticalLRP.PropositionI42Source.isLogErrorFunction_cutE1_of_nablaTail
#print axioms PercLib.CriticalLRP.PropositionI42Source.isLogErrorFunction_p2H_of_triangle_logTail
#print axioms PercLib.CriticalLRP.PropositionI42Source.propositionI42_of_phase_disjunction
