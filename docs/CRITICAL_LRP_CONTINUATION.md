# Continuation of the actual finite DFS decision tree

`Correlation/Gladkov/FiniteDFS/Continuation/Basic.lean` was independently
reviewed from `smx46t47y/m3`.

The generic `continueFrom` construction preserves every old node, class and
answer transition. At each old leaf it queries precisely the listed edges not
queried on that branch, with class `false` (complement `S`). Thus it proves
freshness/no-repetition, exact preservation of `evalSet`, `evalFirst`, and the
pathwise revealed-edge formula. A previously unqueried edge stays outside `S`.

`dfsContinuation` uses the host's `G.edgeFinset.toList` on the actual `dfsTree`.
It is well formed, evaluates `S` and the first amalgamation using the concrete
final DFS revealed set, and covers every remaining host coordinate. A separate
`nativeDfsContinuation` queries every native coordinate, including off-host and
diagonal pairs; it is not confused with the host construction.

At an actually followed old leaf, `subtree_continuation_old_leaf` gives the
induced complement chain. This is standalone well formed, and its local
`evalFirst` is exactly `copy true`, as required when Theorem 5.2 conditions on
the old leaf. `dfsContinuation_decidesOn_abc` decides `conn root b ∩ conn root c`
on the explicitly retained host-supported domain. The unconditional
full-native-coordinate variant is stated separately.

## Open obligations

This is structural continuation input, not by itself Gladkov's probabilistic
assembly. The later independently rebuilt `DecisionTree/HK/Continuation`
packet proves the abstract finite-tree square and ratio bounds for both
increasing and decreasing refinement events; see
`CRITICAL_LRP_CONTINUATION_HK.md`. Instantiating all of its concrete DFS
continuation, AllS and complete-run-decidability premises, and assembling the
route-specific ratio and conditional probability/measurability steps, remain open. The subsequent independently
rebuilt `RouteGeometry/Basic` packet supplies the final-path/off-path witnesses
and exact-factor-two route upper bounds; see `CRITICAL_LRP_DFS_ROUTE_GEOMETRY.md`.
Its left event is an upper-bound superset, not an equality with the full
second-copy route event. Continuation/HK, route-level numerator identification,
`GladkovInput`, I.2.7 and the infinite-volume consequence remain open. No route event is falsely claimed to be
upper-closed merely because it has now been decided on a domain.


## Completed constant-eight finite assembly

`Continuation/Adapter` proves the former concrete missing obligations:
`Continues`, `AllS`, and complete-run decidability of actual first-target routes.
It uses the exact concrete final DFS state rather than a leaf-answer hypothesis.
The full native continuation decides arbitrary events; host-only continuation
retains only route decidability, not arbitrary off-host connection decidability.
`Continuation/FullAssembly.three_point_sq_le_finite_dfs` consequently proves
`law q (conn root b ∩ conn root c)^2 ≤ 8 * law q (conn root b) * law q (conn b c) *
law q (conn c root)` with only `b≠c` and host support. General `GladkovInput`,
infinite volume, and the first unrefined `abc` application remain outside.
