module

public import PercLib.CriticalLRP.LevyAnalysis.I534.Primitive.Final

/-!
# Axiom audit for the Lemma I.5.34 development

Every exported capstone of the development depends only on the three standard
axioms `propext`, `Classical.choice` and `Quot.sound`.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace PercLib.CriticalLRP.Orchestration.I534

#print axioms PercLib.CriticalLRP.Orchestration.I534.RTree.encode_length
#print axioms PercLib.CriticalLRP.Orchestration.I534.RTree.encode_injective
#print axioms PercLib.CriticalLRP.Orchestration.I534.RTree.shapeFun_injective
#print axioms PercLib.CriticalLRP.Orchestration.I534.RTree.card_shape_le
#print axioms PercLib.CriticalLRP.Orchestration.I534.RTree.card_shape_le_pow
#print axioms PercLib.CriticalLRP.Orchestration.I534.decayWeight_le_one
#print axioms PercLib.CriticalLRP.Orchestration.I534.decayWeight_mul
#print axioms PercLib.CriticalLRP.Orchestration.I534.lintegral_decayWeight_lt_top
#print axioms PercLib.CriticalLRP.Orchestration.I534.integrableOn_rieszReal_ball
#print axioms PercLib.CriticalLRP.Orchestration.I534.integral_rieszReal_ball
#print axioms PercLib.CriticalLRP.Orchestration.I534.lintegral_rieszKernel_ball
#print axioms PercLib.CriticalLRP.Orchestration.I534.diagramWeight_le
#print axioms PercLib.CriticalLRP.Orchestration.I534.rootDiagram_le
#print axioms PercLib.CriticalLRP.Orchestration.I534.lemma_I_5_34_reduced
#print axioms PercLib.CriticalLRP.Orchestration.I534.reduced_constant_ne_top

end PercLib.CriticalLRP.Orchestration.I534
