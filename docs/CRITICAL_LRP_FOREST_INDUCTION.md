# General finite-forest pruning

## Proved result

`Analysis/BurtonKeane/ForestInduction/Basic.lean` extends the already landed
adjacency-aware `BKCount` machinery without redefining it.

* `branchMeets_mono_graph` transports centre-avoiding path witnesses from a
  finite graph to a supergraph on exactly the same vertex type.
* `branchCount_mono_graph` transports the corresponding neighbour-restricted
  branch count. It does not identify vertices or components.
* `tree_branchCount_general` removes the condition that every terminal leaf
  belong to the marked finite set `N` and bounds the number of vertices with
  branch count at least three by `N.card`.
* `forest_branchCount` gives the same bound for every finite acyclic graph.

The proof uses a proper induction on total vertex cardinality. A degree-one
vertex outside `N` cannot lie in the high-branch set because branch count is at
most degree. It is removed, connectedness is preserved by Mathlib's
`Connected.induce_compl_singleton_of_degree_eq_one`, and
`branchCount_induce_compl` transfers the other vertices' counts, including
vertex–neighbour adjacency and centre-avoiding reachability into `N`. After
`restrictN`, cardinalities agree by `card_restrictN`. If no such removable leaf
exists, the already proved terminal degree-sum theorem `tree_branchCount`
applies. The trivial graph is handled separately.

For the forest corollary a finite forest is extended to a finite tree on the
same vertices. Monotonicity preserves the branch witnesses and makes the
finite counting bound immediate. This does **not** assert that an original
graph and an arbitrary spanning forest have the same deletion components:
that statement is not part of this artifact and is not used.

This adjacency-aware definition is the point of the theorem. It is not the
naive component count refuted by `NaiveCountFalse.lean`.

## Exact residual Burton–Keane work

The remaining steps are the encounter/trifurcation construction on the source
infinite graph, a spanning-forest reduction retaining the original
adjacency/deletion-component structure, finite-window escape expectations,
normalized-source escape-intensity asymptotics, and the final contradiction
with `giantCount = ⊤`. None is supplied by the finite forest inequality. Finite
clusters, uniqueness and downstream Kozma/cluster-volume consequences are not
inferred. **No FULL row is promoted.**

## Verification

`smx6wat69/m4/build.sh` was run independently. It produces an importable
`ForestInduction.olean`, then builds the axiom audit under the required strict
flags on Lean 4.35.0. All five declarations use only `propext`,
`Classical.choice` and `Quot.sound`; the script's forbidden-token scan passes.
Migration preserves the proof structure and its `open SimpleGraph` scope and
separates the theorem file from its audit.

The principal `smx6wat69` run is now closed with six accepted packets,
including this one. All six were reviewed at their stated PARTIAL scopes; no
source theorem was promoted merely because a direction was accepted.
