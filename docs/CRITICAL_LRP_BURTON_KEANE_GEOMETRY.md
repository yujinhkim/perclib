# Burton–Keane geometry: pruning and the terminal degree count

`Analysis/BurtonKeane/{BKCount,NaiveCountFalse,Audit}.lean` integrates the
*expanded partial* packet from `.ultramath/smx6stqzi/m1/lean`. This is a
finite-graph input for an infinite-cluster uniqueness argument, **not** a
proof of infinite-cluster uniqueness or tail decay.

## Verified content

- `BranchMeets` selects a neighbour's finite path to an $N$-vertex that avoids
  the removed centre, and `branchCount` counts the corresponding adjacent
  branches. The master counter is no larger than the neighbour-degree; it is
  monotone in $N$, and is zero for the empty graph.
- A simple path can visit a degree-at-most-one vertex only as an endpoint.
  Leaf existence uses `ConnectedComponent.toSimpleGraph` and comparison of
  the graph/subgraph degrees. Degenerate deletion of a vertex outside $N$
  preserves the predicate and the count at every other vertex:
  `branchCount_induce_compl`.
- `card_degree_three_le_card_degree_one` proves the tree degree-sum inequality,
  and `tree_branchCount` gives the terminal counting inequality when every
  leaf already belongs to $N$. Both use only ordinary finite graph and path
  types, with no combinatorial counterexample axiom.
- `NaiveCountFalse` separates the branch-adjacency count from a naive count
  of every component meeting $N$. The naive bound is *false*: even in the
  empty graph three flags give count three per vertex, and `naive_unbounded`
  generates any requested number of such vertices. Components with no edge
  to the removed centre must not be counted as that centre's branches.

These counterexamples do not refute the correct corrected finite-window
Burton–Keane machinery, only a natural but invalid transcription that drops
vertex adjacency. That distinction is important for long-range models.

## Remaining work

The general finite forest induction is now supplied by the companion
`ForestInduction/{Basic,Audit}` module: every finite tree and acyclic graph
obeys the same adjacent-branch inequality, without a terminal-leaf premise.
Its forest monotonicity adds edges only to make the finite counting bound and
does not identify the original graph's deletion-component decomposition.
Completed companions now supply two further gaps:
`Analysis/BurtonKeane/Encounter` preserves exact deleted-graph reachability
while adding original centre edges between distinct deleted components, with
finite-cardinality and three-branch bounds. `Uniqueness/BoundaryEscape` proves
exact ordered critical-law boundary expectation bounds and vanishing
critical boundary intensity along a directly constructed cubic-box Følner
exhaustion. Both retain the source's normalized kernel and avoid `toReal`-top
cancellation. See `CRITICAL_LRP_BURTON_KEANE_BOUNDARY.md`.

`Uniqueness/EncounterTrifurcation` now also supplies fresh trifurcations
with positive probability from the top-multiplicity event, using three
genuine open bonds and old infinite clusters that avoid the centre. Vertex
transport and the completed event measurability produce the exact
normalized-critical simultaneous expectation formula `|Λ| P(trifurcation)`,
strictly positive at positive intensity. What remains is the pointwise
encounter-count bound by ordered escape pairs (a simultaneous forest or
compatible three-part boundary partitions), and then the final contradiction
with `giantCount = ⊤`. Consequently there is still no
uniqueness theorem, finite-cluster conclusion, or downstream Kozma or
percolation-moment theorem to integrate. See
`CRITICAL_LRP_FOREST_INDUCTION.md`.

The source and the old non-module-informed helpers were migrated to the
production module system; `BranchMeets` and `branchCount` occur only once.
Independent strict builds and the combined audit pass, with only `propext`,
`Classical.choice` and `Quot.sound`. Auxiliary `branchCount_mono` and
`branchCount_bot` were restored in their proper scope, not by suppressing the
verification of the counterexamples.
