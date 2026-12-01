/- Axiom audit for the bounded ordered-DFS Gladkov instance. -/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.DFS.Main

/-!
# Declaration and axiom audit for the five-vertex DFS example

The theorem type is checked explicitly so that the fixed native finite model
cannot be mistaken for the arbitrary-graph or infinite-volume theorem.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open PercLib.CriticalLRP.Correlation.Gladkov.DFSFive

#check three_point_sq_le
#print axioms three_point_sq_le
#print axioms measure_routeBThree_sq_le
#print axioms measure_routeCThree_sq_le
#print axioms measure_routeB
#print axioms measure_routeC
#print axioms measure_routeBThree
#print axioms measure_routeCThree
#print axioms measure_conn_ab
#print axioms measure_conn_ac
#print axioms measure_conn_bc
#print axioms measure_route_union
#print axioms measure_threePoint_split
#print axioms mem_route_union_of_supported
#print axioms mem_routeBThree_of_supported
#print axioms mem_routeCThree_of_supported
#print axioms ae_config_subset_hostEdges
#print axioms profile_eq_zero_of_not_mem_host
#print axioms first_route_polynomial
#print axioms second_route_polynomial
#print axioms trace_routeB_side_backtracks
#print axioms trace_routeC_side_backtracks
#print axioms halfParams_nondegenerate
#print axioms dfsTrace
#print axioms firstTarget
#print axioms profile
#print axioms host
#print axioms hostEdges
#print axioms routeB
#print axioms routeC
#print axioms threePoint
