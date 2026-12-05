module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.LaplaceAE.StableMoment.Basic

/-!
# Axiom audit for the stable even-moment recurrence induction
-/

set_option autoImplicit false
set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.EvenMoment.stableCoeff_pos
#print axioms PercLib.CriticalLRP.EvenMoment.tendsto_momentTriSum_div
#print axioms PercLib.CriticalLRP.EvenMoment.stableMoment_laplace_induction_ae
#print axioms PercLib.CriticalLRP.EvenMoment.source_stableMoment_laplace_induction_ae
#print axioms PercLib.CriticalLRP.EvenMoment.stableDriver_bound_of_ac
#print axioms PercLib.CriticalLRP.EvenMoment.stableMoment_laplace_induction_ae_of_ac
#print axioms PercLib.CriticalLRP.EvenMoment.source_stableMoment_laplace_induction_ae_of_ac
