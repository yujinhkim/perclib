/- Focused signature and axiom audit for the I.4.20 assembly. -/
module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I420.Alternatives.Main

/-! Axiom audit for the three-alternative I.4.20 capstone. -/

set_option linter.hashCommand false

#check PercLib.CriticalLRP.PropositionI420.propositionI420_of_three_alternatives
#print axioms PercLib.CriticalLRP.PropositionI420.propositionI420_of_three_alternatives
