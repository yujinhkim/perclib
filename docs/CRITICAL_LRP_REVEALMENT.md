# Finite cluster exploration and revealment

`Analysis/SecondMomentCase3/CriticalVolumeTail/Entropy/Revealment` proves an
unconditional finite cluster-exploration/revealment estimate. Finite vertex and
edge types have endpoint maps `lft rgt` and real edge weights `J`. The source's
product Bernoulli model is reused through `confWeight` and `evProb`.

At each step the exploration selects a new edge incident to the discovered
vertex set, then reads that edge. If open, it adds the far endpoint. No queried
edge is repeated, `disc` stays inside the open root cluster and has at most `n`
vertices, and open queried edges have both endpoints discovered. Once it stops,
the discovered set has exactly `|K| ∧ n` vertices.

The bound is
$$\sum_e J_e P_\beta(e\text{ is revealed by time }k)
 \le A\sum_{j=1}^n P_\beta(|K|\ge j),$$
provided every vertex has incident weight sum `weightAt = A`. This is the
homogeneity/transitivity assumption used to replace a vertexwise charge by
`A times #disc`; the inhomogeneous form keeps the weighted sum explicit. It is
a genuine probability of `e ∈ quer`, not a path-multiplicity or a raw inductive
count. `revealment_budget_stopped` states the bound at `Fintype.card E` steps.
A one-edge example computes the revealment probability and unit cluster-tail
term explicitly, so the interfaces are not vacuous.

## Remaining source assumptions

The theorem is finite-dimensional. It does not prove convergence of restricted
explorations or revealment sums, compatibility of the source's infinite
transcript space with this finite class outline, or
`TwoIntensityTailComparison`; the separate canonical layer-cake and
finite-window results are in
[the canonical-tail note](CRITICAL_LRP_CANONICAL_TAIL.md). The source's
root-cluster computation and
weighted incidence assumptions must be established separately for the canonical
infinite long-range model.

The subsequent `Entropy/GreedyPlan` module realizes the finite exploration as a
fresh query plan and computes its active-cylinder revealment using actual
`confWeight` masses. Fresh padding after stopping is still present, so its
`Rev ≤ rev` and exact padding deficiency identify the padding contribution.
The subsequent `Entropy/HaltChain` module removes that contribution: at every
finite edge type with `0 < J e`, it proves the halted-transcript chain rule and
the revealment bound with no padding term. Infinite edge sets and zero-weight
edges remain outside its scope. Its finite-box and canonical-window consumers
are documented in [the finite-box/window note](CRITICAL_LRP_TWO_INTENSITY_WINDOW.md).

`CriticalVolumeTail/MonotoneFiniteBox` now generalizes the incidence charging to
`weightAt ≤ A`: `charge_le`, `quer_sum_le_min_le`, `revealment_budget_le`, and
`revealment_budget_stopped_le` no longer require every vertex to have exactly the same incident
weight. Combined with the halted-law compatibility and the sharp two-case bound, this gives
unconditional finite-box halted comparisons with source `4A/β₁` or strengthened `A/β₁`
coefficients respectively. The canonical `windowBox` assemblies still assume the ambient-window
`hEv`/`hChi` identities, so this finite result does not close the infinite-volume revealment gap.
See [the monotone finite-box note](CRITICAL_LRP_MONOTONE_FINITE_BOX.md).

`CriticalVolumeTail/Entropy/InfiniteRevealment` now proves the corresponding Tonelli and
charging bounds for a possibly countably infinite edge type. It keeps query-event measurability,
discovered-set measurability where needed, incidence, and the per-vertex incident-weight bound
explicit. The canonical `Sym2` budget is therefore available once the actual measurable
exploration and incident bound are supplied; those constructions are not part of this theorem.
See [the infinite revealment note](CRITICAL_LRP_INFINITE_REVEALMENT.md).
