# Source comparison: Lemma I.2.2 and (I.2.1)--(I.2.3)

## Verdict

**Promote ledger row I.2.2 to FULL.** The gap recorded in the current ledger is
historical: production now contains the canonical event/orbit regrouping, exact
non-plane count, arbitrary-position weight evaluation, and all-order moment
assembly. The new audit module exposes those results at the actual source law.
There is no remaining probabilistic, combinatorial, or moment premise.

This is FULL on the project's decided D-2 bond interface: a configuration is a
`Set (Sym2 V)` under the countable independent Bernoulli product law. A host
graph is represented by zero weight off its edges. It is not a separate
uncountable-carrier or multigraph interface, neither of which D-2 introduces.

## Checked source and environment

* Tom Hutchcroft, arXiv:2508.18807v1, supplied PDF p. 22.
* PDF SHA-256 checked locally:
  `c6fa1e85ebe807d99d03417030eb6b6b8e153bd4b357b60c4e6538cc921e22a3`.
* Exact extraction: `.scratch/source/paper-tex.txt`, Lemma I.2.2 through
  equation (I.2.3).
* Production commit checked locally:
  `02feb43807cc159ad3ae2fb37bae8b8dfab7a480`; Lean `4.35.0`.
* Build: see `build.log`; every target and the listed structural dependencies
  use only `propext`, `Classical.choice`, and `Quot.sound`.

## Exact printed content

First, for Bernoulli bond percolation on a weighted graph, every
$\beta\ge 0$, and every $x,y,z,w$,

$$
0\le \mathbb P_\beta(x\leftrightarrow y)\mathbb P_\beta(z\leftrightarrow w)
-\mathbb P_\beta(x\leftrightarrow y\nleftrightarrow z\leftrightarrow w)
\le \mathbb P_\beta(x\leftrightarrow y\leftrightarrow z\leftrightarrow w).
$$

Equation (I.2.1) is

$$
\mathbb P_\beta(x\leftrightarrow y\leftrightarrow z)
\le \sum_{w\in V}\mathbb P_\beta(x\leftrightarrow w)
\mathbb P_\beta(w\leftrightarrow y)\mathbb P_\beta(w\leftrightarrow z).
$$

Equation (I.2.2) is

$$
\mathbb P_\beta(x_0,x_1,\ldots,x_k\text{ all connected})
\le \sum_{T\in\mathbb T_k}\sum_{x_{k+1},\ldots,x_{2k-1}}
\prod_{\substack{i<j\\i\sim j}}\mathbb P_\beta(x_i\leftrightarrow x_j).
$$

Here $\mathbb T_k$ consists of representatives of isomorphism classes of trees
with leaves labelled $0,\ldots,k$ and unlabelled non-leaf vertices of degree
three. Finally, on a transitive weighted graph, for every integer $p\ge1$,

$$
\mathbb E_\beta|K|^p\le (2p-3)!!\,(\mathbb E_\beta|K|)^{2p-1}.
$$

## Expanded model semantics

`longRangeMeasure J hJ β` is not a schematic probability variable. It unfolds to
`edgeMeasure (bernoulliEdgeProb J hJ β)`. The latter has value
$1-\exp(-\beta J(e))$, with `J : Sym2 V → ℝ`, `hJ : ∀ e, 0 ≤ J e`, and
`β : NNReal`. This is exactly the source's symmetric nonnegative kernel and
opening probability. Finite $\beta,J(e)$ imply that this probability is strictly
below one, so the strict premise used by BK imposes no additional source
restriction. The source law remains the independent product over all of
`Sym2 V`, also identified with `Measure.infinitePi` by
`edgeMeasure_eq_infinitePi`.

`cluster ω x` is the native cluster containing `x`. `cardFun` is its extended
cardinal (the `encard` coercion), so an infinite cluster has value $\top$.
`I417.meanVol` is proved in the audit, not merely asserted, to equal the
lintegral of this first cluster cardinal. All higher-moment calculations are in
`ℝ≥0∞`; there is no `toReal` conversion, manufactured finiteness, finite-window
volume, or infinite-minus-infinite step.

The initial covariance target uses `apartSet x y z w`, defined by the three
literal conditions `x↔y`, `z↔w`, and `¬x↔z`, and `allConnSet x y z w`, defined
by the chain `x↔y↔z↔w`. It does **not** substitute the larger BK
 disjoint-occurrence event `disjSet`.

## Audited projection of the higher-point formula

The new targets are `CriticalLRP.I22Audit.treeGraph` (explicit factors) and
`treeGraph_weight` (the equivalent tree-weight form). Set $q=k$.

* `I417A.labelEvent x f` unfolds to $\forall i, f(i)\in K_x$, exactly the event
  that the pinned root and all $q$ labelled terminals are connected.
* `RTree.transversal (Fin q)` chooses one plane representative from every
  child-swap orbit. Together with the pinned root leaf, these are precisely the
  non-plane labelled binary trees in the source display. Internal vertices are
  not labelled physically: their physical values are supplied by the position
  function. `fullyLabelled_of_mem_transversal` proves that every representative
  uses every `Fin q` label exactly once.
* `φ : r.IPos → V` is an arbitrary assignment to all internal positions. It is
  not required to be injective or confined to a finite box, so repeated physical
  positions and all degenerate diagrams remain included.
* `CanonAtlas.Measure.atlasProduct` unfolds to

  ```lean
  ∏ e : AEdge r, μ (connSet (srcPos r φ x e) (dstPos r φ f e)).
  ```

  Thus every atlas edge contributes a factor. The two `srcPos`/`dstPos` maps use
  the terminal labels, the pinned root, and `φ`. For a fully labelled shape,
  `card_aedge_of_labelled` proves `Fintype.card (AEdge r) = 2*q - 1`, exactly the
  number of factors in the source formula. `treeGraph_weight` then uses the
  proved equality of the position sum with `I417Base.wtE`; it does not define a
  second or normalized substitute weight.

The cover argument is on the original infinite configuration. For every $\omega$
in the connected event, finite open paths are selected from $\omega$ itself.
`exists_canonical_realization` produces a labelled shape, all internal positions,
and finite pairwise-edge-disjoint witnesses inside $\omega$. Empty witnesses are
permitted only for genuinely degenerate connections. Finity is hence a property
of the witnesses, not of the carrier. The induction has no finite-vertex,
finite-edge, host-support, or distinct-terminal premise.

`canonCover_subset_transversal_iUnion` transports the same event and same
physical endpoints across child swaps. Countable subadditivity and genuine
finite-index BK then prove `measure_labelEvent_le_sum_transversal_bk`. Unlike the
old plane-labelled estimate, there is no residual plane multiplicity or diagram
hypothesis. `RTree.card_swapOrbits_fin_eq_dfactorial` independently closes the
exact non-plane enumeration.

## Audited moment consequence

`CriticalLRP.I22Audit.moment` has precisely:

* `q : ℕ` and `hq : 1 ≤ q`;
* an arbitrary countable `V`, finite nonnegative `J`, and `β : NNReal`;
* a root `x` and vertex transitivity at that root: for every `v`, an equivalence
  `g : V ≃ V` preserving `J` on every `Sym2 V` and satisfying `g x = v`.

This is the source's transitive weighted-graph hypothesis, expressed relative
to the chosen cluster root. It is not translation invariance imposed as an extra
assumption on a nontransitive graph. No subcriticality, sharpness, finite mean,
finite higher moment, criticality, cutoff, or named external input is assumed.

`I417A.lintegral_cardFun_pow_eq_tsum` expands the native $q$-th cluster moment
as the sum over `f : Fin q → V` of exactly the higher-point events above. The
row sums are equal by the profile-preserving permutations. For each individual
non-plane representative, `RTree.tsum_wtE_eq` evaluates all remaining free
position sums as $S^{2q-1}$, where $S$ is the literal first cluster moment.
`RTree.transversal_card_fin_eq_dfactorial` supplies the shape count. Finally,

```lean
VolumeMoments.M (q - 1) = ∏ i ∈ Finset.range (q - 1), (2*i + 1)
```

by definition, hence equals $(2q-3)!!$. The resulting theorem is literally

```text
∫⁻ |K_x|^q dPβ ≤ (2q-3)!! * (∫⁻ |K_x| dPβ)^(2*q-1).
```

The compiled existing theorem
`TreeExpansion.latticeLongRange_cardFun_pow_le_dfactorial` is a non-vacuity
witness on the canonical translation-invariant power-law lattice law, for every
dimension, tail parameter, intensity, and `q ≥ 1`.

## Actual premises and exclusions

No premise beyond those listed above survives in the new source-law targets.
In particular, there is no assumption about an existing tree-graph inequality,
no all-configurations atlas premise, no swap-transport premise, no finite-index
BK premise, no orbit-count premise, no row-sum premise after transitivity, and
no moment-finiteness premise.

The audit does not claim the mixed-hub/generalized inequality I.4.16, any
critical asymptotic, or an infinite-lattice cluster scaling limit. It also does
not claim a different uncountable or multigraph foundation. The source's trivial
one-point case is not hidden behind the canonical `q ≥ 1` cover: (I.2.2) is the
higher-point display, while (I.2.3) includes $p=1$ successfully through its
single non-root terminal and one atlas edge.

The source extraction prints “Proof of Lemma I.2.2” immediately after Lemma
I.2.1, but the proof is visibly the two-cluster proof of Lemma I.2.1. This is a
clerical heading error in the source, not a missing mathematical clause and not
a silent correction to any of the displays above.

## Why the ledger text is stale

The current row still says that the aggregate is plane-labelled and needs the
actual canonical event/orbit regrouping. At the pinned commit,
`Canonical/Transversal.lean` proves that regrouping, `ExactCount` supplies the
exact orbit count, and `Canonical/LeafSum.lean` completes the arbitrary-order
ordinary moment assembly. `Canonical/Ordinary.lean` supplies vertex-transitive
and lattice specializations. The older remarks in the documentation that defer
the ordinary bound describe an earlier stage; the declarations themselves and
this focused build establish the present state.
