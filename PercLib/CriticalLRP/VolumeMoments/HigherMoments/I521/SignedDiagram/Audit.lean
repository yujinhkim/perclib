/-
Integrated from member packet `smx9hs04l/m8` after coordinator source review
and independent strict compilation. Detailed source mappings are retained in
the batch documentation. This is PARTIAL support, not a FULL promotion.
-/
module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I521.SignedDiagram.Factor

/-!
# Axiom audit for the signed non-plane and root-cut component

Every substantive export is checked below. Only the three standard logical
axioms are permitted.
-/

set_option autoImplicit false
set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.I521.SignedDiagram.subtreeWeight_eq_of_mem_swapFiber
#print axioms PercLib.CriticalLRP.I521.SignedDiagram.treeDiagram_eq_of_mem_swapFiber
#print axioms PercLib.CriticalLRP.I521.SignedDiagram.planeLabelledDiagramSum_eq
#print axioms PercLib.CriticalLRP.I521.SignedDiagram.planeLabelledDiagramSum_eq_transversal
#print axioms PercLib.CriticalLRP.I521.SignedDiagram.sum_rootCutTerm_powerset
#print axioms PercLib.CriticalLRP.I521.SignedDiagram.two_pow_mul_sourceClassDiagramSum_eq_rootCuts
#print axioms PercLib.CriticalLRP.I521.SignedDiagram.subtreeWeight_mapLabel_inl
#print axioms PercLib.CriticalLRP.I521.SignedDiagram.subtreeWeight_mapLabel_inr
#print axioms PercLib.CriticalLRP.I521.SignedDiagram.integral_rootCut_product
#print axioms PercLib.CriticalLRP.I521.SignedDiagram.positionIntegral_joined_node
