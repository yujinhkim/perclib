# Conditional Gladkov mixed-moment bound (I.2.8)

`CriticalLRP/Correlation/Gladkov.lean` proves Corollary I.2.8 from exact
Gladkov structure `GladkovInput`, not from a custom axiom.

**Status update.** `Correlation/Gladkov/InfiniteAssembly.lean` now proves this
input as `gladkovInput_native` for every native bond profile on every countable
vertex type, using the completed finite-host DFS theorem on literal restricted
finite windows and then continuity to the infinite-volume native law. Arbitrary
loop parameters and coincident targets are handled explicitly, and the exact
constant eight is preserved. `three_point_sq_le_intensityProfile` is the source
intensity specialization. Earlier sections below retain the partial-development
record.

`Correlation/Gladkov/InfiniteMoments.lean` then proves
`mixed_moment_le_of_gladkov_native` and
`mixed_moment_le_of_gladkov_cutoff_native`, removing that former input from the
I.2.8 consumers. Root independence remains an explicit hypothesis in the
abstract statement, and the cutoff specialization uses its established
translation-invariance construction. No moment-finiteness inference is made.
`Correlation/Gladkov/InfiniteTransitive.lean` now supplies exactly that bridge:
product-law invariance under profile-preserving permutations and existing
native transport yield root independence. The resulting
`mixed_moment_le_of_gladkov_native_of_transitive` and
`mixed_moment_le_of_gladkov_intensityProfile_of_transitive` complete I.2.8
on the repository's countable weighted/transitive native interface. The latter
retains arbitrary finite nonnegative `J`, `β : ℝ≥0`, all finite windows and the
source's `2^(3/2)` prefactor; no added finiteness or root-independence premise
survives.

## Main statement

For native Bernoulli bond percolation on a countable vertex type, suppose
root independence holds:

```text
∀ z, chi π z = chi π x
```

and `input : GladkovInput π x` supplies

```text
∀ y z, law π (conn x y ∩ conn x z)^2 ≤
    8 * law π (conn x y) * law π (conn y z) * law π (conn z x).
```

Then `mixed_moment_le_of_gladkov` proves, for every finite window `W`,

```text
E[|K_x| |K_x∩W|] ≤ 8^(1/2) (E|K|) * (|W| E|K_x∩W|)^(1/2).
```

The whole unwindowed mean is outside the second square root. `gladkov_constant`
proves `8^(1/2) = 2^(3/2)`, so this is the source's `2^(3/2)` prefactor. This
parenthesization was checked against the rendered supplied PDF page 24 rather
than the extracted radical grouping.

No finiteness premise on the full mean is introduced. All inequalities,
indicator expansions and Cauchy–Schwarz steps are in `ℝ≥0∞`, including
infinite values; there is no `toReal` conversion of an unbounded mean.

## Proof composition

* `inner_sum_bound` takes half-powers of the exact squared Gladkov input and
  applies Cauchy–Schwarz over `y`.
* `window_sum_bound` reorders the two sums and applies Cauchy–Schwarz over the
  finite window, producing exactly the square root of the window cardinality
  times the expected window volume.
* `lintegral_cluster_mul_inter_eq_tsum` identifies
  `E[|K_x| |K_x∩W|]` with the double sum of joint connection probabilities.
* `lintegral_cluster_inter_eq_tsum` gives the separate expected window volume
  used in the second Cauchy–Schwarz step.
* Root independence identifies every full mean with `chi π x`. The Tonelli
  identity `chi_eq_tsum_tau` turns these into the row sums used in the scalar
  bound. Compared mean roots and connection symmetry are explicit; this is not
  inferred from a homogeneous second-moment estimate.

The module also exports `mixed_moment_le_of_gladkov_cutoff`. This uses the
loop-safe `CutoffKernel.cutoffSymKernel` model and proves root independence
from `CutoffKernel.cutoffSymKernel_shift` and `Hvol.hvol_cardFun`.
Compatibility with the native bond law is via `edgeMeasure_eq_law`. Thus the
intended cutoff family does not need an additional root-independence premise.

## Input status and non-vacuity

`Correlation/Gladkov/Defs.lean` defines `GladkovInput`, with the exact source
three-point statement as its only field. Its singleton witness proves the
input is inhabited: on a one-vertex model, self-connection has measure one
regardless of the diagonal pair's probability. The source reference and
remaining proof obligation are listed in `docs/CITED_INPUTS.md`.

Nothing here proves the finite decision-tree argument underlying Gladkov's
theorem or its infinite-volume limiting step. The status of I.2.7 is
therefore not upgraded as a proved source theorem. I.2.8 is PARTIAL because
its remaining explicit input is precisely I.2.7. Higher-k and four-point
Gladkov inequalities remain outside this module's scope.

This work also does not complete I.4.9, sharpness, a finite-mean bootstrap at
criticality, triangle finiteness, or the cutoff derivative. Extended-real
mean bounds do not silently become statements of finite susceptibility.

## Bounded final route assembly

`Correlation/Gladkov/SquareAssembly` proves the final algebra of the native-law route
decomposition. If `R_b` and `R_c` split the three-point probability in the displayed way, their
squared masses have the two route bounds, and their masses are bounded by the appropriate two-
point probabilities, then their sum obeys the exact factor 8. The ENNReal identity
`(a+b)^2 ≤ 2(a^2+b^2)` includes infinite endpoints and a singleton example checks instantiation.

The actual DFS routes, split, conditional decision-tree and vdBK inequalities, and the
infinite-volume limiting step remain explicit hypotheses. This removes an algebraic proof step,
not the substantive I.2.7 input; **I.2.7 is not upgraded to a source theorem**.

## Exact finite triangle route package

`Correlation/Gladkov/Triangle` constructs the nondegenerate first-hit routes on a triangle with target
order 1 then 2. The first event is the open root-to-first-target edge, while the second has the
first edge closed and the second root edge open. Root isolation after both incident edges close is
proved by induction on reachability, so the events cover and disjointly partition the targets'
connection to the root.

The module proves the exact three-point probability split and the adaptive masses $P(R_b)=p_{01}$
and $P(R_c)=(1-p_{01})p_{02}$, rather than assuming independence of the random route. It instantiates
`three_point_sq_le_of_dfs_route_bounds` while retaining precisely the two conditional decision-
tree/vdBK inputs. The positive $1/2$ example has masses $1/2$ and $1/4$; zero intensity is only a
smallest-case check of the remaining algebra. This provides an actual finite first-hit
construction, not general DFS or the infinite-volume limit.

## The overlined set in the vdBK definition

The checked original Definition 2.3 makes $C_1\to_S C_2$ use $C_1$ on $S$ and $C_2$ on its
complement. Definition 4.2 consequently requires $I\cap J\subseteq\\overline{S}$, not bare $S$.
The text-only PDF extraction omits this overbar. The earlier interpretation that treated bare `S`
as the printed symbol, and the corresponding bare-$S$ counterexample, was therefore incorrect and
is not integrated. The original complement-based formulation remains the source-compatible one;
it needs its own proof review rather than a claim that Gladkov changed the definition.

## A genuine adaptive HK instance

`Correlation/Gladkov/DecisionTree/HK/Basic.lean` defines the joint event
`TreeJointEvent` using the existing adaptive revealer and amalgamation, and `Main.lean` proves
`prodBernoulli_twoEdge_hk` for all upper events and arbitrary inhomogeneous product laws on
`twoEdgeTree`. The open branch has revealed set `{true}`: after intersecting `A` with the
branching coordinate being open, it applies `prodBernoulli_harris` to that first-copy event and a
fixed-amalgamation preimage of `B`. The closed branch has revealed set `∅`; the amalgamation is then
the second independent copy. Both marginals are proved, not assumed. Their sum is exactly
$\mu(A)\mu(B)$. Two concrete configurations witness the two branches.

This proves Gladkov Theorem 3.2 for a genuine nonconstant adaptive instance. It is not the general
finite decision-tree theorem, a disjoint-occurrence/vdBK proof, DFS construction, or an upgrade of
I.2.7.

## Exact freshness for arbitrary finite consistent trees

`Correlation/Gladkov/DecisionTree/Freshness` proves a reusable probabilistic ingredient. For any
finite consistent tree and arbitrary inhomogeneous law, the fixed-time and eventual queries of an
edge are determined off that edge. Consequently the joint probability of `i ∈ treeSet` and prescribed
values of the two fresh bits at `i` is exactly
$$P(i∈S)\,w(q,i,b_0)\,w(q,i,b_1),$$
with no positivity or nonzero-history assumption. The adaptive past is unchanged by modifying only
the two unrevealed coordinates, and consistency stops every run by `card ι`, so this also identifies
`i∈treeSet` with eventual querying with decision `S`. The general product-block calculation is not
an infinite probability-sum exchange.

The existing `twoEdgeTree` gives the explicit adaptive branch probability `wt q false true`, and the
same identity computes its pair of second-edge bits. This is finite-tree freshness infrastructure
for the still-open general HK/vdBK program, not an inequality for all trees or a status upgrade.

## Complement-S adaptive vdBK

`Correlation/Gladkov/DecisionTree/VDBK` defines `TreeDisjointOccurrence` with universal forcing
certificates on `C1` and on the actual adaptive `C1 →_S C2`, subject to `I∩J ⊆ Sᶜ`, exactly the
overbar in the rendered Definition 4.2. For `twoEdgeTree`, the open branch has `S={true}` and the
closed branch `S=∅`. The latter is an exact product event. On the open exceptional fibre, the
second witness contains `true`, the first does not, and exchanging the two copies at that edge
moves the tree excess into the plain-product excess. The involution preserves arbitrary
inhomogeneous two-copy Bernoulli measures. `prodBernoulli_twoEdge_vdbk` therefore gives the exact
$\mu(A)\mu(B)$ normalization for all upper events. An explicit event realizes equality at
`q false * q true`, with a separate inhabited exceptional configuration. This is the source-compatible
bounded vdBK theorem—not the bare-S counterexample and not arbitrary-tree induction, DFS or I.2.7.

## Arbitrary-length adaptive HK and fresh revealment

`Correlation/Gladkov/DecisionTree/HK/List` generalizes the two-edge positive HK result to any
nonrepeating list behind a binary root. Consistency and trace stabilization are proved rather than
assumed. The arbitrary-length open branch uses exactly the same fixed-amalgamation marginals and
actual Harris inequality; the original `twoEdgeTree` is the length-one instance. It is not the
arbitrary-tree deepest-S-node induction.

`Correlation/Gladkov/DecisionTree/Freshness` additionally gives the exact arbitrary-tree product
law for an edge's selected-set membership and its two newly revealed bits; it is used as
probabilistic infrastructure, not mislabelled as HK or vdBK.

## A fixed five-vertex DFS with exact probabilities

`Correlation/Gladkov/DFS.three_point_sq_le` proves the fixed-triple factor-8 inequality on a native
inhomogeneous supported graph: a stem joins the root to a cut vertex, with two target arms, a cross
edge and an ordered dead-end side branch. Its trace explicitly backtracks from that side branch,
then stops at the first target. Supported open-graph cuts establish that the first-target routes
partition the root-to-target event and identify the continuation witnesses. Cylinder formulae yield
$P(R_b)=p_0x$, $P(R_c)=p_0(1-x)y$, and all route-three-point and two-point masses at the
inhomogeneous product law.

The two remaining polynomial route bounds are proved directly, so this finite example needs no
HK or vdBK hypothesis at all; it is not merely another conditional adapter to `SquareAssembly`.
Both inequalities have factor-one slack before the source's factor-two assembly. Positive half-law
examples check the routes. This gives genuine I.2.7 coverage (PARTIAL), while an arbitrary finite
graph DFS algorithm/triple and the infinite-volume limit remain open.
