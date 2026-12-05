/-
Integrated from member packet `smx9fpg1a/m7` after coordinator source review
and independent strict compilation. The full member-relative source mapping is
retained in this batch's integration documentation. This is PARTIAL support,
not a FULL numbered-row promotion.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.I534.LabelledDiagram.Position

/-!
# Axiom audit for the labelled source-diagram development

The audited statements concern the actual non-plane labelled source class.  No
canonical excursion measure is constructed by the audit.
-/

set_option autoImplicit false
set_option linter.hashCommand false

namespace PercLib.CriticalLRP.Orchestration.I534Canonical

#print axioms leafCount_eraseLabels
#print axioms nodeCount_eraseLabels
#print axioms M_le_two_pow_mul_factorial
#print axioms sourceClassDiagramSum_le_of_tree_bound
#print axioms canonical_prefactor_mul_tree_bound_le
#print axioms canonicalMomentDiagram_factorial_le_of_tree_bound
#print axioms measurable_rieszKernel_pair
#print axioms measurable_posSubtreeWeight
#print axioms posTreeIntegral_leaf
#print axioms posTreeIntegral_node
#print axioms posTreeIntegral_eq_diagramWeight
#print axioms subtreeWeight_eq_posSubtreeWeight
#print axioms fullyLabelled_orbitRep
#print axioms treeDiagram_eq_posTreeIntegral_of_fullyLabelled
#print axioms treeDiagram_le_riesz_of_fullyLabelled
#print axioms canonicalMomentDiagram_factorial_le_riesz
#print axioms sourceTest_exists_decayEnvelope
#print axioms exists_repeatedSourceTestMoment_factorial_bound_riesz

end PercLib.CriticalLRP.Orchestration.I534Canonical
