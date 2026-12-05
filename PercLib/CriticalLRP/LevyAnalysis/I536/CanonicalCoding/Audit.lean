/-
Integrated from member packet `smx9hs04l/m6` after coordinator source review
and independent strict compilation. Detailed source mappings are retained in
the batch documentation. This is PARTIAL support, not a FULL promotion.
-/
/-
Axiom audit for the source-faithful I.5.36 canonical coding packet.
-/
module
public import PercLib.CriticalLRP.LevyAnalysis.I536.CanonicalCoding.TwoLeaf

/-!
# Axiom audit: canonical coding and signed leaf tests
-/

@[expose] public section

set_option autoImplicit false
set_option linter.hashCommand false

#print axioms UltraM6.measurable_leafWeight
#print axioms UltraM6.tendsto_leafWeight_diagram_of_localL1
#print axioms UltraM6.tendsto_finset_leafWeight_diagram_of_localL1
#print axioms UltraM6.twoLeaf_charted_weight
#print axioms UltraM6.treeDiagram_twoLeaf_eq_chart
#print axioms UltraM6.canonicalMomentDiagram_twoLeaf_eq_chart
