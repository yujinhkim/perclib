/- Axiom audit for the corrected I.5.6 source assembly and its retained refutation. -/
module

public import PercLib.CriticalLRP.Analysis.Lemma_I_5_6_Corrected.SourceAssembly
public import PercLib.CriticalLRP.Analysis.Lemma_I_5_6_Counterexample.Main

/-! # I.5.6 standard-axiom audit -/

set_option autoImplicit false
set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.Analysis.I56Corrected.lemma_I_5_6_source_corrected
#print axioms PercLib.CriticalLRP.Analysis.I56Corrected.lemma_I_5_6_of_logErrors_source
#print axioms PercLib.CriticalLRP.Analysis.I56Literal.literal_unconstrained_delta_two_false
#print axioms PercLib.CriticalLRP.Analysis.I56Literal.literal_unconstrained_delta_two_log_false
