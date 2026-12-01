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

This is structural continuation input, not Gladkov's probabilistic assembly.
Theorem 5.2's continuation/HK lower bound, its ratio and its conditional
probability/measurability steps remain open. So are the final-path/off-path
geometric witnesses, exact route upper bounds, `GladkovInput`, I.2.7 and the
infinite-volume consequence. No route event is falsely claimed to be
upper-closed merely because it has now been decided on a domain.
