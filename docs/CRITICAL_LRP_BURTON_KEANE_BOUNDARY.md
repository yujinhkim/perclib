# Original-graph encounter forests and source escape intensity

Two substantive missing inputs of the Burton–Keane route are now supplied. They
are not, by themselves, a proof of `giantCount ≠ ⊤`, uniqueness or finite
clusters.

## Original-graph deleted-centre forest

`Analysis/BurtonKeane/Encounter/Basic.lean` proves that for a simple graph `G`,
centre `x`, finite vertex set `N` and finite selected neighbour set `A`, if:

* every `a ∈ A` is a genuine `G`-neighbour of `x`;
* distinct selections are not connected in `G.deleteIncidenceSet x`; and
* each selection reaches `N` in that deleted graph,

then there are forests `F₀ ≤ G.deleteIncidenceSet x` and `F ≤ G` with exact
`F₀.Reachable = (G.deleteIncidenceSet x).Reachable`. Each selected `a` is an
actual `F`-neighbour of the centre and has a genuine centre-avoiding
`BranchMeets F N x a` path.

The proof does not choose an arbitrary spanning tree and declare its deleted
components equal. It first chooses a maximal forest preserving the deleted
graph's exact reachability, then adds only centre edges connecting distinct
deleted components. A path away from the centre stays in that forest, proving
acyclicity after attachment. The finite-cardinality and three-branch variants
invoke the already completed general `forest_branchCount`. This is precisely
the adjacency-aware count, distinct from the counterexample count that would
count every component meeting the marked set.

## Weighted Følner escape

`Uniqueness/BoundaryEscape/{Defs,Folner/Basic}.lean` defines an ordered
nonnegative displacement mass
`∑_g |{x∈Λ : x+g∉Λ}| w g`, identifies its translation/ordered-vertex form,
and proves `displacementEscapeMass ... / |Λ| → 0` for any nonnegative summable
`w` along a counting-measure `IsAddFoelner` exhaustion. Tannery's dominated
convergence is applied to each displacement, with finiteness of the counting
sets checked before all real conversions. The boundary-count statements use
real nonnegative sums, not `toReal ⊤` cancellation.

## Exact cubic-box Følner exhaustion

`Uniqueness/BoundaryEscape/Box/Basic.lean` proves
`BKCount.isAddFoelner_box` for the ordinary centred sup-norm cubes. A
size-`k` displacement can escape only through the shell between radii `n-k`
and `n`. Exact box cardinalities `(2n+1)^d` show that the shell-to-volume ratio
vanishes. Exit counts for a displacement and its inverse control translated
symmetric differences. The formula is the actual cube count, not a substitute
unit-volume norm-ball assertion or a source ball/cardinality estimate with a
different normalization.

## Actual normalized critical boundary intensity

`Uniqueness/BoundaryEscape/Source/Basic.lean` uses the inherited
`M.kernel_row_summable` for the critical displacement weight
`β_c * M.kernel s(0,y)`, kept as a nonnegative real weight. Translation and
Tonelli establish the ordered edge probability form `1-exp(-t) ≤ t`, and the
exact `lintegral_encard_boundary_pairs` expectation is bounded by the real
displacement escape mass. No finite-cluster claim, critical mean bound or
susceptibility assumption is introduced to make that comparison.

Combining the bounded expectation with the explicit cubic exhaustion gives
`tendsto_critical_boundary_intensity_box`: for every arbitrary normalized
`SourceModelData`, the `M.criticalLaw` expectation of the number of ordered
open adjacent pairs from the box to its complement, converted one-sidedly to
real, divided by `(2n+1)^d`, tends to zero.

The source balls and the actual normalized kernel are preserved throughout.
The cube is precisely the lattice exhaustion required by this statement; it
is not a finite-window replacement law.

## Historical gap and completed successor

At this earlier packet, `Uniqueness/EncounterTrifurcation` supplied positive-
probability trifurcations and their exact simultaneous expectation, while this
packet supplied the vanishing escape intensity. The remaining comparison was
the pointwise simultaneous count by ordered boundary pairs. The single-centre
forest did not supply a simultaneous forest of all centres.

`Uniqueness/EncounterPartitions` now closes that comparison directly through
compatible three-part boundary partitions and completes the
encounter-expectation contradiction. At positive critical intensity it proves
`ae_giantCount_ne_top` and `ae_giantCount_le_one`. No finite-cluster,
infinite-cluster-existence or tail claim follows merely from these statements.
See `docs/CRITICAL_LRP_BURTON_KEANE_PARTITIONS.md`. There is no
`⊤+1 ≤ ⊤` vacuous positivity argument and no FULL promotion.

## Verification

The supplied `build.sh` rebuilt all five new mathematical modules and both
audits inside a production-compatible source/olean overlay under strict Lean
4.35.0 flags. All checks passed, with only `propext`, `Classical.choice` and
`Quot.sound` in the reports and a clean forbidden-construct scan. The same
modules and audits now build in production too. `smx6yi599` is closed with
both accepted contributions: normalized Case-3 moments and these two global
Burton–Keane inputs. Neither has advanced the FULL tally.
