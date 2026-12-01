# Accepted bounded contributions from `smx434dkv`

This note records seven independently reviewed contributions. **It is not a
completion claim for the paper.** Each packet was rebuilt with the project's
strict focused command at production base `e6e1939aa3f80ee19b5a921ee9540a6982690476`.
The migrated declarations use only `propext`, `Classical.choice`, and `Quot.sound`;
whole-package validation is recorded separately in the current validation marker.

## General finite-graph Gladkov infrastructure

### Arbitrary finite four-way decision-tree HK

`Correlation/Gladkov/DecisionTree/HK/FiniteTree/Basic.lean` introduces finite
four-way trees with a queried edge and class at each node and a continuation
for each pair of answers. `WellFormed` is the no-repeated-query condition on
every branch. The theorem

```lean
PercLib.GladkovAmalgam.FiniteTree.prodBernoulli_finiteTree_hk
```

proves Gladkov Theorem 3.2 for arbitrary upward events and inhomogeneous
profiles on that syntax. The proof follows the deepest-`S` replacement, including
the exact original/flipped fibre identities, off-path invariance, four-bit
comparison and finite atom reindexing. A compiled depth-two adaptive example
includes both an `S` ancestor and an `S` descendant.

No conversion between this finite syntax, the older transcript trees and the
new concrete DFS is proved. Gladkov 4.3/vdBK and Hutchcroft I.2.7 remain open.

### Concrete DFS on every finite simple host

`Correlation/Gladkov/FiniteDFS/{Defs,Main,Audit}.lean` implements a terminating
ordered stack DFS with actual skipped/revealed coordinates and backtracking.
`valid_dfs` proves the route invariants, `fresh_dfs` proves no repeated query,
and the stack-empty argument exhausts the root's open host component. The
native measure theorems

```lean
measure_two_routeAt
measure_threePoint_two_routeAt
```

hold on `Set (Sym2 V)` for arbitrary inhomogeneous host-supported Bernoulli
laws. The `Fin 3` complete-host example has positive edge probability.

This packet does not package the source's backtracked path/off-path
amalgamation, prove a route-specific vdBK bound, or construct `GladkovInput`.
The audit module is imported by `PercLib.CriticalLRP`.

### Finite-to-infinite-window passage

`Correlation/Gladkov/WindowLimit.lean` proves

```lean
three_point_sq_le_of_finite_exhaustion
gladkovInput_of_finite_exhaustion
```

by exact transport to finite induced product laws, increasing common windows
and continuity from below. It preserves the constant eight and the three native
two-point arms. The necessary finite-domain `GladkovInput`s remain explicit;
there is no unconditional finite-graph or infinite-volume I.2.7 theorem.

## A new mixed-sixth BK shape

`Correlation/SixPoint/MixedSixth/SecondSpine/Defs.lean` proves

```lean
PercLib.CriticalLRP.SixPoint.MixedSixth.secondSpineEventK_tsum_le
```

for every `k : Fin 15`, at first split `j = 2` and second attachment `i = 6`
(the previously integrated class is `i = 7`). The two genuine joint BK groups
and five singleton links are constructed from the labelled walks, keeping the
positions and possible terminal coincidences explicit. Exact peel orders give
`(secondMoment π 0)^2 * (Σ_x τ(0,x))^5` without assuming finite moments.

This is one bounded class in I.4.16, not the full `p = 6,k = 2` bound, a
complete labelled-shape cover, or Lemma I.4.16. The known `840` versus `945`
counting discrepancy remains recorded rather than being silently repaired.

## One-dimensional random-box exit decomposition

`Tightness/RandomBoxExit/Basic.lean` sums the native uncut first-exit bound
across translated intervals in dimension one. Exact interval-difference
geometry bounds the centre multiplicity by displacement, with the same result
at `criticalBeta`. This is a bounded component toward Hutchcroft Theorem I.2.14
through arXiv:2404.07276 Lemma 2.2. The arbitrary-dimensional volume estimate,
the subsequent analytic induction and lower pointwise bounds are not proved.
The compiled centred-box betweenness counterexample concerns an auxiliary
geometric assertion, not a refutation of either paper's theorem.

## A bounded-intensity sharpness obstruction, not a lattice result

`Analysis/Sharpness/BoundedIntensity/Defs.lean` combines the finite bush with a
scaled binary tree under the canonical `longRangeMeasure`. It proves a uniform
pointwise intensity bound, a threshold strictly above one, no percolation at
one, and an infinite rooted first moment at one. It also proves that the row
sums are unbounded and the construction is intentionally not transitive.
This rules out a generic sharpness shortcut but gives **no** counterexample or
proof for the translation-invariant power-law lattice. Canonical subcritical
sharpness remains an input.

## Literal small-radius cutoff obstruction

`Analysis/GyrationMoments/SmallRadius.lean` computes the exact power-law
`SourceModelWitness` under its `2‖·‖∞` normalization. At `r ≤ 2` its subtractive
cutoff kernel is identically zero and every positive radial moment vanishes.
Consequently the displayed positive Case-2 and Case-3 all-radius lower bounds
do not hold on this witness; Case 3 is evaluated at `r = 3/2`, where the log
factor is positive.

This is a faithful calculation on the source carrier, **not** a verification
that the witness satisfies every HD+ premise and **not** a refutation of
Hutchcroft's full lemma. The integrated eventual large-radius bounds remain
valid. The module also derives a positive single-edge lower summand above
`r = 2`, conditional on positive critical intensity, rather than assuming a
positive base moment. A source-compatible global repair and the canonical
first-moment/HD inputs remain open. I.5.11 stays PARTIAL.
