module

public import PercLib.CriticalLRP.Analysis.Polygon.CaseThree.Main

/-! # Axiom audit for the Case-3 instantiation of Lemma I.4.18 -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

#print axioms PercLib.CriticalLRP.I418C.exists_uniform_source_polygon_bound_of_caseThree_all_radii
#print axioms PercLib.CriticalLRP.I418C.exists_uniform_source_polygon_bound_of_case3HDLarge_all_radii
#print axioms PercLib.CriticalLRP.I418C.exists_uniform_source_polygon_bound_of_case3HDLarge_all_radii_logError

-- The false printed endpoint remains audited rather than being silently promoted.
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.not_source_ell_three_bound
#print axioms PercLib.CriticalLRP.I418C.one_le_polyK_three
