module

public import PercLib.CriticalLRP.LevyAnalysis.I530.StableBall.Basic

/-! Independent import and axiom audit for the supplementary I.5.30 packet. -/

set_option autoImplicit false
set_option linter.hashCommand false

namespace PercLib.CriticalLRP.LevyAnalysis

#print axioms piOneGammaTwoBallMeasure_eq_source_conv
#print axioms withDensity_piOneStoppedFourierDerivative_eq_source_measure
#print axioms withDensity_stoppedKernel_convBall
#print axioms piOneStoppedFourierDerivative_eq_convBall_ae
#print axioms tendsto_integral_norm_piLamStoppedFourierDensity_ratio_sub_convBall

end PercLib.CriticalLRP.LevyAnalysis
