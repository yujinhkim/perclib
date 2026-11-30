# The canonical cluster tail is decided by the canonical exploration

`CriticalVolumeTail/ClusterDecides` migrates the independently checked `smx2xm106/m2` package
as a seven-module dependency DAG. This is a genuine event/decision-tree compatibility result for
the normalized long-range model, not just an abstract fixed-enumeration witness.

## Fairness, the cap, and no fictitious halting

For an arbitrary endpoint/rule instantiation satisfying the `Encodable E` interface,
`Fairness` proves that while the cap is never reached, every edge incident to the discovered set
is queried eventually. The proof uses least-index pigeonholing, not a finite edge set or
compactness, and does not require `decode` to be injective as a map of edges.

`Cap.exists_disc_stabilizes` proves that non-cap discovery stabilises. Fairness makes that limit
closed under open edges, so it contains the whole cluster. Together with the reverse implication,
`Cap.exists_cap_iff` gives
$$\bigl(\exists k,\ n\le\#D_k\bigr)\iff n\le|K_{\mathrm{root}}|,$$
for every finite threshold and every configuration.

`Replay` reports that replay halting exactly on this event requires the explicit candidate
exhaustion premise: a nonempty finite discovered set always has an edge outside any finite
already-queried set. Without that premise a `none` step can mean no incident candidates, rather
than reaching `n`. The open and closed stars remain useful: a finite root cluster need not halt
when only finitely many incident candidates exist. No almost-sure or global halting assumption
appears in the proofs.

On the canonical `Sym2 V` edge type, `Endpoints` constructs enumerative endpoint maps and shows
that an infinite `V` supplies the candidate premise. Its reachability relation is transported to
`Config V`, so `clusterCard` is the actual canonical root-cluster cardinality, rather than an
abstract surrogate. The model vertex type `(Fin d → ℤ)` is infinite for `d ≥ 1`.

## Exact model-tail identity and finite witnesses

The new `HaltingLaw.model_lawTailAt_eq` says that `M.lawTailAt β n` is the `M.law β` probability
that the canonical cap-`n` replay tree on `bitOf` halts. The off-tail tree continues querying.
This is an exact identity at the model law, not an approximation by finite boxes or a claim that
every exploration halts.

`Witness`, `Stages`, and `Audit` give an independent finite-certificate form of the same event.
It is a countable union over finite edge sets: each witness consists of `n` vertices, each with a
finite simple open path from the root carried by the witness edge set. This supplies a genuine
`Σ⁰₁` cylinder representation. Along a surjective edge enumeration, `lawTailAt_eq_iSup_stage`
expresses the same tail probability as the supremum of probabilities of finite-stage witness
cylinders. That fixed-enumeration supremum is not confused with adaptive revealment.

The assembled candidate and its migration were rebuilt under the strict flags. The focused
axiom checks contain only `propext`, `Classical.choice`, and `Quot.sound`.

## What this closes, and what it does not

This layer closes the canonical cluster-event computation/measurability problem: the exact model
tail probability is the canonical decision tree's halting probability. It also supplies finite
open-path witnesses instead of relying only on a global cardinality measurability assertion.

It does **not** identify the halting time's distribution or condition the canonical transcript law
on halting. The subsequent adaptive KL layer proves the stopped-prefix conditional KL chain and
converts its finite-depth query budget into canonical revealment; its cluster replay application
still requires incident-weight normalization. See [the adaptive KL note](CRITICAL_LRP_ADAPTIVE_KL.md)
and [the revealment charging note](CRITICAL_LRP_REVEALMENT_CHARGING.md). The source-orientation
infinite-depth KL bound, ambient-window `hEv`/`hChi`/`hwin` premises, susceptibility bound,
infinite-volume two-intensity comparison, and critical $n^{-1/2}$ tail remain unproved.
