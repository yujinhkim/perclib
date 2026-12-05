module

public import PercLib.CriticalLRP.LevyAnalysis.I534.RieszConv.Basic

/-!
# Axiom audit for the Riesz convolution and finite diagram estimates
-/

set_option autoImplicit false

namespace PercLib.CriticalLRP.Orchestration.I534

#print axioms hconv_rieszKernel
#print axioms exists_convBound
#print axioms diagramWeight_le_riesz
#print axioms rootDiagram_le_riesz
#print axioms rootDiagram_le_shape
#print axioms diagramSum_le_riesz
#print axioms diagramSum_factorial_le
#print axioms indicator_ball_le_decayWeight

end PercLib.CriticalLRP.Orchestration.I534
