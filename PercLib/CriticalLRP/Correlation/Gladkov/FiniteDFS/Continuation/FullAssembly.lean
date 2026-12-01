/-
Accepted and independently rebuilt from Ultramath `smx52mqyn`, member `m1/m6`.
Production review base `2aa944bc412e387592af74a505c0c93eb3896598`;
reviewed source: coordinator wrapper joining the accepted adapter and route packets.

-/

module
public import PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.Continuation.Adapter
public import PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.RouteAssembly.Basic
/-!
# Finite-host Gladkov three-point assembly

The concrete adapter facts proved in `Continuation.Adapter` discharge every
preliminary hypothesis of `RouteAssembly.three_point_sq_le_of_native_dfs_adapter`.
This is the finite simple-host formulation, not infinite-volume I.2.7.
-/
set_option autoImplicit false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set
open scoped ENNReal

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Unconditional finite-host version of Gladkov's constant-eight three-point estimate,
at distinct targets and a host-supported inhomogeneous Bernoulli law. -/
theorem three_point_sq_le_finite_dfs (G : SimpleGraph V) (root b c : V)
    (q : Sym2 V → unitInterval) (hq : ∀ e, e ∉ G.edgeSet → q e = 0) (hbc : b ≠ c) :
    law q (conn root b ∩ conn root c) ^ 2 ≤
      8 * law q (conn root b) * law q (conn b c) * law q (conn c root) := by
  classical
  exact three_point_sq_le_of_native_dfs_adapter G root b c q hq hbc
    (dfsTree_continues_nativeDfsContinuation G root {b, c})
    (dfsTree_allS G root {b, c})
    (dfsTree_gladkovCS_decides_routeAt G root {b, c} b)
    (dfsTree_gladkovCS_decides_routeAt G root {b, c} c)

end
end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

set_option linter.hashCommand false
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.three_point_sq_le_finite_dfs
