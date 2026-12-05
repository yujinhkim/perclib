/-
Integrated from
`.ultramath/smx9u3mr3/m7/src/PercLib/CriticalLRP/LevyAnalysis/I536/SignedBridge/Audit.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Imported from the reviewed smx9u3mr3 packet; remaining source inputs stay explicit.
-/

/-
Axiom audit for the signed bridge and conditional actual-source I.5.36 assembly.
-/
module
public import PercLib.CriticalLRP.LevyAnalysis.I536.SignedBridge.Check

/-! Axiom audit for the signed bridge and conditional actual-source assembly. -/

set_option linter.hashCommand false
set_option linter.style.longLine false
set_option autoImplicit false

#print axioms PercLib.CriticalLRP.I536.SignedBridge.posSubtreeWeight
#print axioms PercLib.CriticalLRP.I536.SignedBridge.posTreeIntegral
#print axioms PercLib.CriticalLRP.I536.SignedBridge.posJoinIntegrand
#print axioms PercLib.CriticalLRP.I536.SignedBridge.vertexJoinIntegrand
#print axioms PercLib.CriticalLRP.I536.SignedBridge.SignedFubiniReady
#print axioms PercLib.CriticalLRP.I536.SignedBridge.clusterProductMoment
#print axioms PercLib.CriticalLRP.I536.SignedBridge.signedRealDiagramMoment
#print axioms PercLib.CriticalLRP.I536.SignedBridge.canonicalSignedProductMoment
#print axioms PercLib.CriticalLRP.I536.SignedBridge.HasSignedRealCanonicalMomentFormula
#print axioms PercLib.CriticalLRP.I536.SignedBridge.signedSubtreeWeight_eq_posSubtreeWeight
#print axioms PercLib.CriticalLRP.I536.SignedBridge.integral_signedSubtreeWeight_eq_posTreeIntegral_of_fullyLabelled
#print axioms PercLib.CriticalLRP.I536.SignedBridge.signedPositionIntegral_eq_posTreeIntegral_of_fullyLabelled
#print axioms PercLib.CriticalLRP.I536.SignedBridge.fullyLabelled_orbitRep
#print axioms PercLib.CriticalLRP.I536.SignedBridge.posTreeIntegral_eq_vertexDiagram
#print axioms PercLib.CriticalLRP.I536.SignedBridge.signedPositionIntegral_eq_vertexDiagram_of_fullyLabelled
#print axioms PercLib.CriticalLRP.I536.SignedBridge.signedSourceClassDiagramSum_eq_sum_vertexDiagram
#print axioms PercLib.CriticalLRP.I536.SignedBridge.canonicalVertexMoment_eq_signedRealDiagramMoment
#print axioms PercLib.CriticalLRP.I536.SignedBridge.lemma_I_5_36_conditional
#print axioms PercLib.CriticalLRP.I536.SignedBridge.signedFubiniReady_leaf
