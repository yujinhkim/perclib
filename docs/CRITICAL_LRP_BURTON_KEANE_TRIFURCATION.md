# Positive infinite trifurcations and their simultaneous expectation

## Proved finite-energy encounter mechanism

`Uniqueness/EncounterTrifurcation/Basic.lean` proves positive-probability
three-arm infinite clusters from the `giantCount = ⊤` alternative on every
independent bond law whose non-loop parameters lie in `0 < p < 1`.

Four separated infinite roots provide three clusters avoiding the prescribed
centre: at most one can contain it. These old clusters are retained exactly
when all bonds incident to the centre are subsequently deleted, so this
construction does not need a finite-cluster or finite-deletion-survival
premise. The three actual attachment bonds are the only edges forced open.
They produce three genuine off-diagonal centre adjacencies and natural,
translation-invariant finite-cube positivity replaces any vacuous
`∞−k` or `⊤+1 ≤ ⊤` calculation.

`HasInfiniteTrifurcation` asks for three genuine open centre adjacencies and
three infinite, pairwise separated clusters after deleting all centre bonds.
This is deliberately an "at least three selected arms" event: additional
finite or infinite components are allowed. It is not the exact
three-infinite-components/no-finite-components convention in the original
paper. That lower bound is precisely what allows reuse of the completed
single-centre `Encounter` forest: a trifurcation yields an original acyclic
subgraph with three real centre adjacencies and three centre-avoiding
`BranchMeets` paths. This is still a local forest for one selected centre,
not a simultaneous forest for every trifurcation point in a box.

## Source positivity and simultaneous expectation

The actual `SourceModelData.pos_hasInfiniteTrifurcation_of_top` proves the same
for the literal normalized uncut critical law at positive `β_c`, using the
proved strict interiority of critical non-loop edge probabilities. No
near-critical susceptibility bound is manufactured, and no preserved open
singleton or nearest-neighbour proxy replaces selected long-range bonds.

Both post-deletion cluster infinities and disconnectedness are measurable.
Vertex-bijection transport preserves those clusters and original adjacency.
Stationarity therefore gives the same trifurcation probability for every centre.
The finite-window first moment is exactly

`E[trifurcationCount Λ] = |Λ| * P(HasInfiniteTrifurcation x₀)`,

with all simultaneously selected centres in `Λ`, not only a probability of one
merger. At positive critical intensity, this count is strictly positive for
each nonempty finite window in the almost-sure top case.

## Comparison with Burton–Keane theorems

The primary reference was checked directly:
[Burton and Keane, *Density and Uniqueness in Percolation*, theorem 2 and proof](https://sites.math.northwestern.edu/~auffing/papers/BurtonKeane.pdf).
Finite energy creates an encounter event with positive probability;
stationarity/ergodicity produces rectangle frequency; compatible three-part
boundary partitions then bound encounters by boundary size and give the
contradiction. The supplied Hutchcroft PDF is not asserted to establish this
external theorem verbatim.

At this precursor stage, the formal arms were genuine infinite clusters but the
pointwise comparison

`trifurcationCount Λ ω ≤ ordered escape-pair count Λ ω`

was still missing. The single-centre forest above did not close that global
condition, and a naive spanning forest need not preserve branching after further
deletions.

That successor step is now completed by `Uniqueness/EncounterPartitions`: a
direct compatible three-part boundary partition argument supplies the comparison.
`measure_hasInfiniteTrifurcation_eq_zero` joins it to the expectation and
vanishing-boundary results, and `ae_giantCount_ne_top` plus
`ae_giantCount_le_one` derive the direct almost-sure forms at positive critical
intensity. These are at-most-one, not existence or finite-cluster, assertions.
See `docs/CRITICAL_LRP_BURTON_KEANE_PARTITIONS.md`. The current packet is
therefore a completed positive-encounter ingredient, not a FULL row by itself.

## Verification

`build.sh` was run independently under the required strict Lean 4.35.0 flags,
passing with a clean forbidden-construct scan. It verifies all principal
axiom reports: only `propext`, `Classical.choice` and `Quot.sound`. Production
now also builds the module and the independent 13-declaration audit. The
migration removed an unrelated bare terminator from the audit without altering
any theorem, definition or hypothesis.
