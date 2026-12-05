/-
Integrated from member packet `smx9hs04l/m2` after coordinator source review
and independent strict compilation. Detailed source mappings are retained in
the batch documentation. This is PARTIAL support, not a FULL promotion.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I54.BoundaryMain

/-! Axiom audit for every substantial declaration in the I.5.4 boundary
reduction.  All real integrations, differentiation steps and percolation-mass
comparisons are included; no endpoint wrapper is singled out instead. -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.I54Boundary.mixedSpatialRatio_tendsto_zero_of_distinct
#print axioms PercLib.CriticalLRP.I54Boundary.i57CaseOneODEError_tendsto_zero_of_secondWindow
#print axioms PercLib.CriticalLRP.I54Boundary.exists_boundary_normalized_compact_fixed
#print axioms PercLib.CriticalLRP.I54Boundary.exists_boundary_normalized_tail
#print axioms PercLib.CriticalLRP.I54Boundary.exists_boundary_exact_error_interface
#print axioms PercLib.CriticalLRP.I54Boundary.boundary_directional_lt_of_secondWindow
#print axioms PercLib.CriticalLRP.I54Boundary.secondWindowLimit_of_distinct
#print axioms PercLib.CriticalLRP.I54Boundary.boundary_xi2sq_of_secondWindows
#print axioms PercLib.CriticalLRP.I54Boundary.boundary_xi2sq_of_distinctWindows
#print axioms PercLib.CriticalLRP.I54Boundary.boundary_xi2sq_of_basisSecondWindows
#print axioms PercLib.CriticalLRP.I54Boundary.boundary_xi2sq_of_basisDistinctWindows
#print axioms PercLib.CriticalLRP.I54Boundary.exists_cutSourceBallMass_ge_half_of_xi
#print axioms PercLib.CriticalLRP.I54Boundary.exists_scaled_sourceBallMass_lower_of_xi
#print axioms PercLib.CriticalLRP.I54Boundary.exists_sourceBallMass_lower_of_xi
#print axioms PercLib.CriticalLRP.I54Boundary.exists_normalizedSourceBallAverage_lower_of_xi
#print axioms PercLib.CriticalLRP.I54Boundary.exists_boundary_normalizedSourceBallAverage_lower_of_distinct
