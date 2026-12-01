/-
Accepted and independently rebuilt from Ultramath `smx434dkv`, member `m4`.
Production review base `e6e1939aa3f80ee19b5a921ee9540a6982690476`;
reviewed scratch source `.ultramath/smx434dkv/m4/Audit.lean`.
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.Main

/-!
# General finite-DFS statement and axiom audit
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

#check dfs
#check valid_dfs
#check fresh_dfs
#check mem_routeTargets_iff_of_supported
#check routeAt_subset_conn
#check measure_two_routeAt
#check measure_threePoint_two_routeAt
#check measure_routeAt_le_conn

#print axioms step
#print axioms work_step_lt
#print axioms run_terminal_of_work_lt
#print axioms valid_backtrack
#print axioms valid_consume
#print axioms valid_query_noDiscovery
#print axioms valid_query_discovery
#print axioms valid_dfs
#print axioms fresh_dfs
#print axioms mem_routeTargets_iff_of_supported
#print axioms routeTargets_ae
#print axioms measure_two_routeAt
#print axioms threePoint_two_routeAt_ae
#print axioms measure_threePoint_two_routeAt
#print axioms measure_routeAt_le_conn
