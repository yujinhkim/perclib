/-
Integrated from member packet `smx9gn1vj/m4` after coordinator source review
and independent strict compilation. The full member-relative source mapping is
retained in this batch's integration documentation. This is PARTIAL support,
not a FULL numbered-row promotion.
-/
/-
Axiom audit for the dominated local-`L¹` leaf-weighted I.5.36 diagram packet.
-/
module
public import PercLib.CriticalLRP.LevyAnalysis.I536.LeafWeightedCheck

/-!
# Axiom audit: leaf-weighted I.5.36 diagrams
-/

set_option linter.hashCommand false

#print axioms UltraM6.tendsto_diagram_of_ae_of_dominating
#print axioms UltraM6.tendsto_toFinite_of_tendsto_measure
#print axioms UltraM6.tendstoInMeasure_of_integral_norm_sub_tendsto'
#print axioms UltraM6.tendstoInMeasure_toFinite_of_compact
#print axioms UltraM6.tendsto_diagram_of_localL1_of_dominating
#print axioms UltraM6.tendsto_finset_diagram_of_localL1_of_dominating
#print axioms UltraM6.tendsto_leaf_weighted_diagram_check
