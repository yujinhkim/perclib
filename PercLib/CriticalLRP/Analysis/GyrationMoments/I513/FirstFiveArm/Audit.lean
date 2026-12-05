module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I513.FirstFiveArm.Basic

set_option autoImplicit false
set_option linter.hashCommand false

open Filter Topology
open scoped ENNReal BigOperators Topology
open PercLib.CriticalLRP Orchestration

namespace PercLib.CriticalLRP.Orchestration.I513

#print axioms cutTwoPoint_row
#print axioms firstFiveArm_eq_moment_sq_mul_core
#print axioms firstFiveArm_eq_source_order
#print axioms sqEuclid_le_three_terms
#print axioms endpointCore_eq_weightedTriangle
#print axioms firstThreeLegCore_le_triangle_sum
#print axioms firstThreeLegCore_le_of_weightedTriangles
#print axioms eventually_regimeEnvelope_le_mul_log_neg_two
#print axioms exists_firstFiveArm_error_bound
#print axioms exists_firstFiveArm_sourceOrder_error_bound

#check firstFiveArm_eq_source_order
#check exists_firstFiveArm_sourceOrder_error_bound

end PercLib.CriticalLRP.Orchestration.I513
