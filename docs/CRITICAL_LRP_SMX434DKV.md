# Accepted bounded contributions from `smx434dkv`, `smx44ymlk` and `smx46t47y`

The first part of this note records seven independently reviewed contributions;
subsequent sections record additional bounded packets. **It is not a
completion claim for the paper.** The initial packets were rebuilt with the project's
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

The subsequent `FiniteDFS/Tree/Basic` packet (smx44ymlk/m1) supplies the
conversion from the actual arbitrary finite-host DFS, and
`DecisionTree/VDBK/FiniteTree/Basic` proves Gladkov 4.3 on this finite syntax.
The older transcript representation, route continuation/off-path bounds and
Hutchcroft I.2.7 remain separate open obligations.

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

### Route influences and randomized route averages (smx44ymlk)

`Correlation/Gladkov/FiniteDFS/Influence.lean` proves the exact native
`connTargets` decomposition over all first-target routes, division-free weighted
Cauchy--Schwarz (including zero influences), and the square-root form. Its
arbitrary-target and two-route square bounds retain each route's
`β_t^2 ≤ δ_t j_t` continuation estimate as a hypothesis; second-copy
identification and off-path vdBK remain open.

`Correlation/Gladkov/RandomRoutes/{Defs,Main}.lean` proves the exact uniform
finite-seed average split and, given a combinatorial seed equivalence exchanging
routes, the exact half-mass identity. These specialize to `FiniteDFS.firstTarget`
for a seed-indexed host family with host-supported native law. A positive generic
route example evaluates to `1/2`; the separate actual-DFS smoke example is
explicitly zero-mass. **No fixed-host ordered PDFS or pivot-coin invariance is
proved here.** No route continuation/vdBK estimate, displays (13)/(14), or I.2.7
closure follows.

### Actual DFS adapter and general finite-tree vdBK

`Correlation/Gladkov/FiniteDFS/Tree/Basic.lean` (smx44ymlk/m1) compiles bounded
DFS suffixes with all four continuations at each fresh query. It proves
`evalSet_queryTreeFrom_union`, `dfsTree_wellFormed` and the full
`evalSet_dfsTree_eq_queryLog`, hence `prodBernoulli_dfs_hk` uses the literal
final DFS revealed set and query log, not an abstract analogue. No filtered
mixed-class evaluation is asserted.

`Correlation/Gladkov/DecisionTree/VDBK/FiniteTree/Basic.lean` (smx44ymlk/m3)
defines `vdbkEvent` using universal `ForcesOn` witnesses on `copy false ν` and
`evalFirst t ν`, with `I ∩ J ⊆ (evalSet t ν)ᶜ`. The theorem
`prodBernoulli_finiteTree_vdbk` proves the exact source normalization for every
well-formed finite four-way tree and arbitrary upward events. The exceptional
open/closed fibre uses explicit certificate edits and the copy-exchange
involution, followed by the genuine deepest-`S` induction. This does not
construct the DFS continuation tree, off-path amalgamation, per-route bounds or
`GladkovInput`, so I.2.7 remains PARTIAL.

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
counting discrepancy remains recorded rather than being silently repaired. A
subsequent `Correlation/SixPoint/MixedSixth/FirstSpine/{Defs,Evaluation,Main}`
packet (smx44ymlk/m6) adds the distinct `j = 2,i = 5` class for all 15 labels.
Its comb/spine reflection retains all nine edge-disjoint walks, and both peel
orders give the same second-moment-squared times fifth-susceptibility bound.
The other attachment positions and full mixed-sixth assembly remain open.

## One-dimensional random-box exit decomposition

`Tightness/RandomBoxExit/Basic.lean` sums the native uncut first-exit bound
across translated intervals in dimension one. Exact interval-difference
geometry bounds the centre multiplicity by displacement, with the same result
at `criticalBeta`. This is a bounded component toward Hutchcroft Theorem I.2.14
through arXiv:2404.07276 Lemma 2.2. The compiled centred-box betweenness
counterexample concerns an auxiliary geometric assertion, not a refutation of
either paper's theorem.

The subsequent `Tightness/RandomBoxExit/ArbitraryDimension/Basic` packet
(smx44ymlk/m8) supplies the arbitrary-dimensional cube geometry and summed,
normalized native first-exit decomposition. Its coordinate cover has
cardinality exactly $|v_i-u_i|(2m+1)^{d-1}$ on each chosen coordinate, yielding
$|\mathrm{crossing}|\leq\|v-u\|_1(2m+1)^{d-1}$ and the volume cap. The normalized
$\ell^1$ multiplier and the `criticalBeta` forms are proved without finite-moment
assumptions. It does not prove the arbitrary-norm source display (2.1), its
norm-equivalence/dyadic constant bookkeeping, the analytic induction, or
Theorem I.2.14, which remains PARTIAL.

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

## A Case-2 component of the spatially weighted triangle

`Analysis/GyrationMoments/WeightedTriangle/Basic` (smx44ymlk/m5) proves the
literal squared-Euclidean weighted cutoff triangle near/far decomposition for
all `d > 6`. The explicit HD hypothesis yields the twofold-convolution bound;
the inner two legs are transported to `z-x` by translation invariance and
`Equiv.subRight`. The result has the actual side conditions `r ≥ 2`,
`z ∈ M.ball r`, `R ≥ 2r`, an explicit `(d-4)` near-kernel sum, and a far term
multiplying the exact cutoff first moment without assuming its finiteness.

The `d>8`, `d=8`, and `d=7` near estimates, optimization, Case 3, and HD
instantiation remain open. I.5.12 is PARTIAL. See
[the source comparison](CRITICAL_LRP_I512.md). The later
`WeightedTriangle/Shifted/Basic` module proves the second shifted sum exactly
equal to the first by affine reindexing and cutoff translation invariance, with
no summability hypothesis. This resolves the reduction, not the remaining
asymptotic or model-input gaps.

## Conditional ordered spatial-tree recurrence

`Analysis/TreeRecurrence/Basic` (smx44ymlk/m7) proves the ordered-`Sym2`
correspondence and cardinality, coordinate-monomial homogeneity, the exact
product derivative with its dominated-integral version, and the conditional
recurrence `(p+ck) I = c ∑ e I_e` on literal trees with `x₀=0`. It isolates
transition-density scaling, the stopped-process derivative (I.5.43), and
source-kernel domination rather than assuming the recurrence. A nonzero
Dirac example checks the interface. I.5.30 is PARTIAL; see
[the source comparison](CRITICAL_LRP_I530.md).

## Actual DFS continuation and generic process scaling

`Correlation/Gladkov/FiniteDFS/Continuation/Basic` (smx46t47y/m3) preserves all
old nodes/classes, adds only complement queries without repeats, reveals every
remaining host coordinate and proves `evalFirst=copy true` on an induced old
leaf. This is precisely the structural input for Theorem 5.2, whose conditional
probabilistic assembly remains separate. Host-supported and full-native
coordinate continuations are explicitly distinguished; see
[the continuation note](CRITICAL_LRP_CONTINUATION.md).

`Analysis/TreeRecurrence/Scaling` (smx46t47y/m8) proves the stopped-transition
identity from literal process self-similarity and the arbitrary-tree Haar/
monomial scaling `I = λ^(-p-ak) I_λ`. The exact edge and spatial-dilation
factors cancel to that power, with a genuine Cauchy semigroup non-vacuity
example. The source `Pi_lam` construction, I.5.43 and analytic domination stay
open; see [the I.5.30 scope note](CRITICAL_LRP_I530.md).

The shifted weighted triangle is exactly identified with the first one and
therefore carries the same currently proved estimates, not a final I.5.12 proof.

## Fourth-arm labelled-tree/BK class (smx46t47y/m4)

`Correlation/SixPoint/MixedSixth/FourthArm/{Defs,Realization,Evaluation,Main}`
proves the bounded `j = 2,i = 4` class for all fifteen terminal labellings. The
literal `SevenShape` retains all nine walks, joint edge `Nodup`, both support
conditions and the union over both old comb centre and second landing position.
Splitting `p₂` and `p₄` gives two genuine joint certificates and five singleton
certificates, with every cross-group disjointness checked. Both explicit peel
orders evaluate to `(E|K|²)²(E|K|)⁵` in `ℝ≥0∞`, with no finite-moment premise.
This closes one more bounded class, not the other second attachments, the
840/945 counting assembly or Lemma I.4.16 as a whole.

## Case-2 near-kernel estimates (smx46t47y/m6)

`WeightedTriangle/NearGtEight` proves summability of the literal `(d-4)`-kernel
product for `d>8` and bounds it by `convConst d 4 4 0 0`. The resulting weighted
triangle bound still retains the far cutoff first moment. `NearSeven` uses
Cauchy--Schwarz, exact weight squaring, translation and finite box-shell support
to prove the `d=7` bound `ballShellConst 7 1 0 * (1+‖z‖+R)`, with its `O(R)`
source-scale consequence. The `d=8` logarithm, general `M.d=7` adapter, radius
optimization and far comparison remain open. See
[the I.5.12 scope note](CRITICAL_LRP_I512.md).

## Gaussian resolvent derivative (smx46t47y/m5)

`LevyAnalysis/BrownianResolvent/Basic` constructs actual unnormalised Gaussian
time-space pushforwards for the exponential and Gamma(2,1) time laws. It proves
the resolvent characteristic function, the exact self-convolution identity for
the Gamma(2,1) spatial law, and the `HasDerivAt` statement at `λ=1` for the
literal `λ⁻²` rate, with derivative `2 * charFun (ν∗ν)`. It also proves actual
real heat-density and Gaussian measure-semigroup identities. This is the
Fourier-transformed Brownian branch of I.5.43 only: pointwise density
differentiation, full spatial I.5.43, analytic domination and the complete
I.5.30 recurrence remain open. See [the scope note](CRITICAL_LRP_I530.md).
