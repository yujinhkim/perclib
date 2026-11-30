# Canonical next-edge selection and infinite-edge exploration

`CriticalVolumeTail/Entropy/CanonicalNextEdge` defines a concrete next-edge rule for every
`Encodable E`, without a finite edge type. `nextEdge S Q` takes the least index in
`Encodable.decode` whose edge is incident to the finite discovered set `S` and is not already
queried in `Q`. It returns `none` exactly when no such edge exists. `nextIdx_le_encode` proves
the least-index characterization, and the finite-candidate stopping condition is compatible with
the earlier finite development. `encodable_sym2` supplies the required encodability at a
countable vertex type, including the canonical long-range setting.

The choice is relative to the selected enumeration; it is not a claim of a unique geometric
ordering. Both `Encodable` and ordinary classical choice are used only as permitted by the
standard axiom allowance.

## The constructed exploration

`Entropy/InfiniteExplore` runs the rule starting from one root. Unlike a structure that puts
incidence or freshness in its assumptions, the machine computes all of these from the concrete
rule:

* discovered vertices are reachable from the root through open queried edges;
* every queried edge is incident to the current discovered set;
* an open queried edge has both endpoints discovered;
* the discovered set has at most `n` vertices, while the queried prefix is finite and fresh;
* before stalling, the queried prefix has exactly its time-index cardinality.

`Stalled` means that the cap `n` has been reached or no candidate remains. On that hypothesis,
`stalled_card_eq_min` gives the extended-natural-number identity

$$|\mathrm{disc}|=\min\{|K_{\mathrm{root}}|,n\}.$$

The `ℕ∞` formulation is necessary on infinite vertex sets. The finite-vertex corollary returns the
old `clusterF` cardinality. `exists_stalled_of_cand_subset` gives halting within a fixed finite
candidate cover, while `exists_stalled_of_fintype` recovers the finite-edge machine's bound.

`exists_quer_witness` isolates the incidence needed by an infinite-edge charging argument: at each
finite time, every queried edge has an endpoint in a set of at most `n` vertices reachable from the
root. It is not itself the probabilistic budget or an identification of `hRev`.

## Why stalling cannot be assumed

`Entropy/InfiniteInstance` computes the explicit rule on a star on `ℕ`, whose edge `k` joins `0` to
`k+1`. For all-open edges, the exploration reaches `n` vertices in `n-1` steps and computes the
above identity. For all-closed edges, however, the root cluster is `{0}` but the exploration
queries a new closed edge forever. `star_closed_not_stalled` and `star_closed_no_finite_cand_set`
show that cap-bounded discovery alone neither implies halting nor provides a finite candidate
cover.

Consequently, appendices to a halted finite-box paper proof cannot be substituted without further
work. The correct next steps are to connect this actual cluster exploration with its adaptive
product-prefix law and with its generalized (possibly nonhalting) transcript. See
[the adaptive-prefix note](CRITICAL_LRP_ADAPTIVE_PREFIX.md),
[the generalized transcript note](CRITICAL_LRP_INFINITE_TRANSCRIPT.md), and
[the infinite revealment budget](CRITICAL_LRP_INFINITE_REVEALMENT.md).

This module is combinatorial. It does not itself prove a full canonical probability estimate,
susceptibility finiteness, or the critical volume tail.

The later [canonical cluster-decision layer](CRITICAL_LRP_CLUSTER_DECISION.md) now identifies the
normalized model tail with the halting probability of this exact exploration, and gives finite
simple-path witnesses of the event. Stopping-time conditioning and revealment-normalized entropy
estimates remain separate; those later results do not reverse the closed-star counterexample.
