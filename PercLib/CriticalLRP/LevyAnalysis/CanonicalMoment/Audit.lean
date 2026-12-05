module

public import PercLib.CriticalLRP.LevyAnalysis.CanonicalMoment.Basic
public import PercLib.CriticalLRP.LevyAnalysis.I534.SourceRoot.Basic

/-!
# Axiom audit for the exact canonical-diagram coding and source-root Riesz bound
-/

set_option autoImplicit false
set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.Orchestration.I111.subtreeWeight_eq_of_mem_swapFiber
#print axioms PercLib.CriticalLRP.Orchestration.I111.treeDiagram_eq_of_mem_swapFiber
#print axioms PercLib.CriticalLRP.Orchestration.I111.planeLabelledDiagramSum_eq
#print axioms PercLib.CriticalLRP.Orchestration.I111.canonicalMomentDiagram_eq_plane
#print axioms PercLib.CriticalLRP.Orchestration.I111.canonicalMomentDiagram_one_eq_lintegral
#print axioms PercLib.CriticalLRP.Orchestration.I111.card_sourceClasses
#print axioms PercLib.CriticalLRP.Orchestration.I111.measurable_testWeight
#print axioms PercLib.CriticalLRP.Orchestration.I111.hasCanonicalMomentFormula_iff_plane
#print axioms
  PercLib.CriticalLRP.Orchestration.I111.randomProductMoment_one_of_hasCanonicalMomentFormula
#print axioms PercLib.CriticalLRP.Orchestration.I534.sourceRootDiagram_le_riesz
#print axioms
  PercLib.CriticalLRP.Orchestration.I534.sourceRootDiagram_le_riesz_of_leafCount
#print axioms PercLib.CriticalLRP.Orchestration.I534.planeSourceShapeSum_le_riesz
#print axioms PercLib.CriticalLRP.Orchestration.I534.planeSourceShapeSum_factorial_le_riesz
#print axioms
  PercLib.CriticalLRP.Orchestration.I534.two_pow_mul_planeSourceShapeSum_factorial_le_riesz
#print axioms PercLib.CriticalLRP.Orchestration.I534.two_pow_mul_planeSourceShapeSum_ne_top
