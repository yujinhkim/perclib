# Compatible Burton–Keane partitions and top-multiplicity exclusion

## Completed results

`Uniqueness/EncounterPartitions/{Defs,Basic,Exclusion}.lean` closes the
simultaneous boundary-counting step that was missing after the positive
trifurcation construction. For every simple graph and every finite vertex window,
`trifurcationCount_le_encard_ordered_pairs` proves the literal pointwise bound

$$\#\{\text{trifurcation centres in }\Lambda\}
 \le \#\{(z_1,z_2): z_1\in\Lambda,\ z_2\notin\Lambda,\ z_1\sim z_2\}.$$

The right-hand set is the exact ordered-open-boundary set used by
`Uniqueness/BoundaryEscape`. If it is infinite the comparison is immediate;
otherwise the finite compatible-partition argument applies. There is no
local-finiteness assumption, no infinite cardinal subtraction, and no
`toReal` cancellation of infinity.

For every arbitrary normalized `M : SourceModelData`, the production module
proves:

* `measure_hasInfiniteTrifurcation_eq_zero`: every fixed-centre trifurcation
  event has probability zero under the literal `M.criticalLaw`;
* `not_ae_giantCount_eq_top`: for `0 < M.betaCrit`, it is not almost sure that
  `giantCount = ⊤`;
* `ae_giantCount_ne_top`: for the same positive intensity,
  `giantCount ≠ ⊤` almost surely, using the existing `0,1,⊤` trichotomy;
* `ae_giantCount_le_one`: for the same positive intensity,
  `giantCount ≤ 1` almost surely.

The last two are short direct corollaries added during production integration
and independently rebuilt and audited. They allow either zero or one infinite
cluster and do not assert existence, almost-sure finite clusters, or any tail
estimate.

## Finite compatible three-partitions

A `ThreePartition Y` is a surjective colouring `Y → Fin 3`; its three fibres are
nonempty. Compatibility of `p,q` means that two fibres of `q` are contained in
one fibre of `p`. The relation is symmetric and irreflexive on genuine
three-partitions. The `PairwiseCompatible` hypothesis explicitly applies only
to distinct members, since a partition is not compatible with itself.

For a finite pairwise-compatible family `F`,
`card_compatible_partitions_aux` proves the sharp bound

$$F=\varnothing\quad\text{or}\quad |F|+2\le |Y|.$$

The induction chooses `p` and divides the other partitions by the distinguished
fibre of `p`. Restricting each group to that fibre and adding one dummy point
for everything outside it preserves surjectivity, injectivity and pairwise
compatibility. Three recursive fibre estimates sum to the desired bound.
This follows the finite induction in Burton–Keane Theorem 2, rather than merely
reusing the incorrect bound by all connected components meeting a marked set.

## Shared boundary carrier and graph compatibility

A graph trifurcation has three original open attachments and three infinite,
pairwise separated components after deleting every centre bond. Additional
finite or infinite deleted components are allowed. They need not be deleted or
made exact: the selected three classes cover every boundary point by coarsening
all remaining components into class zero.

Each selected infinite arm supplies an ordered crossing edge by following a
walk from the finite window to its complement. All centres and all three
choices per centre use one shared finite set of ordered crossing edges.
Grouping these edges by their outside endpoint's original connected component
keeps the component sums disjoint.

For two centres in the same original component, three arms supply one arm
avoiding the other centre. Its boundary representative remains reachable after
deletion of both centres. If deleting `y` disconnects a boundary point from
`x`, a simple original path from `x` to that point must visit `y`; its suffix
lies in the `x`-deleted component of `y`. This produces the distinguished
fibres required for compatibility. Distinct centres cannot produce identical
partitions, because their compatibility would contradict irreflexivity.
Summation over original components completes the ordered-edge bound without a
centre-by-centre spanning-forest argument.

## Probability and source scope

Integration of the pointwise bound gives

$$|\Lambda|\,P(\mathrm{HasInfiniteTrifurcation}(x_0))
 \le \mathbb E[\#\mathrm{orderedOpenBoundary}(\Lambda)].$$

The existing exact simultaneous expectation identity supplies the left side.
The existing `lintegral_boundary_le_ofReal_displacementEscapeMass` gives a
finite real upper bound before applying `ENNReal.toReal` monotonicity. Division
by box cardinality and `tendsto_critical_boundary_intensity_box` force the
fixed-centre probability to zero. The previously proved positive probability
of that event under almost-sure top multiplicity contradicts it at positive
critical intensity.

The primary finite-partition comparison is Burton–Keane Theorem 2 and its proof
on pp. 503–504:
<https://sites.math.northwestern.edu/~auffing/papers/BurtonKeane.pdf>.
The supplied Hutchcroft PDF is not claimed to reproduce that external theorem
verbatim. The formal `HasInfiniteTrifurcation` is broader than the original
exact-three-infinite-components/no-finite-components encounter event, and the
proof handles that broader event directly.

This is a source-model top-multiplicity exclusion, not a general stationary
finite-energy percolation theorem. No FULL row is promoted merely by this
component, and the HTML dashboard is unchanged.

## Verification

The member sources were independently rebuilt sequentially with strict Lean
4.35.0 flags before acceptance. The migrated `Defs`, `Basic`, `Exclusion`, and
`Audit` files all also pass direct strict checks in production. The audit
covers the sharp finite lemma, graph compatibility, component and simultaneous
counts, ordered-boundary comparison, probability-zero identity, top exclusion,
and both direct trichotomy corollaries. Every report uses only `propext`,
`Classical.choice`, and `Quot.sound`.
