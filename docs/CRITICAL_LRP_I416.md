# Source comparison — Lemma I.4.16 (FULL)

## Source statement

Hutchcroft, *Critical long-range percolation I*, arXiv:2508.18807v1, Lemma I.4.16
(`paper-tex.txt`, statement immediately before line 1208, supplied PDF pp. 43–44),
states for percolation on any transitive weighted graph, every integer $p\ge2$,
every $0\le k\le\lceil(p-1)/2\rceil$, and every $\beta>0$:
\[
 \mathbb E_\beta |K|^p \le (2p-3)!!\,
 (\mathbb E_\beta |K|^2)^k(\mathbb E_\beta |K|)^{2p-1-3k}.
\]
The proof uses a non-plane rooted binary-tree atlas, BK on the $3$-stars of a
same-parity bipartition class, and one three-point function per selected star.

The present work proves the whole statement. It does not merely supply another
conditional diagram bound, a finite case, or an upper bound with different
coefficients.

## Main Lean declarations

- `CompressedAtlas.lintegral_cardFun_pow_le_generalized_of_transitive` is the
  general source-form result in native `ℝ≥0∞`. Its inputs are the opening profile
  `π`, the canonical product law's standard BK condition `π e < 1`, the same
  profile-preserving transitivity used by the accepted canonical ordinary-moment
  theorem, `2 ≤ q`, and `k ≤ (q-1+1)/2`. Its conclusion is exactly
  `M(q-1) * secondMoment^k * firstMoment^(2q-1-3k)`, where production's `M(q-1)`
  is $(2q-3)!!$.
- `CompressedAtlas.lintegral_cardFun_pow_le_generalized` exposes precisely the
  two invariance consequences used internally (constant two-point row sums and
  root-independent second moments). The general-transitivity theorem above
  discharges both; it is not presented as the source completion by itself.
- `PercLib.CriticalLRP.TreeExpansion.latticeLongRange_cardFun_pow_le_generalized`
  specializes the same conclusion to the canonical power-law law on
  `Fin d → ℤ`, using its actual `bernoulliEdgeProb (lrKernel …) β` profile.

All moments are extended nonnegative cluster moments. No finite-moment premise,
real conversion, `toReal ⊤ = 0`, finite-box substitute, or weakened target is
used. In particular an infinite moment simply participates in the ordinary
`ℝ≥0∞` inequalities.

## What is new relative to the old hub obstruction

The old `hubSplitProd` route retained each selected centre and tried to merge
arms locally. This lost summed variables and left an unwanted susceptibility
per selected centre. Neither that definition nor `RTree.exists_hub_structure`
is used here.

`Defs.lean` instead defines two **global alternating compressed atlases**. At a
`joint` node, the centre is eliminated and its three atlas arms become one
common-cluster event on the **three neighbouring positions**, not on the centre
and two of its neighbours. The factor-incidence tree is unchanged. There is no
subset selection and no local merge-and-discard operation: only the two global
alternating diagrams are compared.

`compressed_support_g` and `compressed_support_u` transport every accepted
canonical realization into this compression. Ordinary children retain their
full supports. Children of a joint node use `atlasBodySupport`, namely support
with the root atlas edge erased, because that edge has been absorbed into the
parent's common-cluster block. `parent_disjoint_left/right`,
`leftRoot_disjoint_body`, `rightRoot_disjoint_body`, and their companions prove
that every nested disjoint-occurrence requirement comes from the original
canonical realization. In particular no two blocks share a root witness.

`canonAtlasEvent_subset_gLabelEvent` then gives event containment. The cover is
combined with production's child-swap transversal, so the shape coefficient is
one per genuine non-plane labelled tree, exactly $(2p-3)!!$; no plane factor
`2^(p-1)` is introduced.

## BK and exact diagram evaluation

`gEvent`/`uEvent` are nested finite-index `DisjFam` events with existential
positions inside the event. Eliminated centres therefore never acquire an
infinite summation multiplicity. The events are increasing and finitely
witnessed; their `bk_disjFam` bounds are proved in
`measure_gEvent_le_gWeight` and `measure_uEvent_le_uWeight`.

At a joint node the common-cluster factor is literally
`jointP π u v p = P(u↔p, v↔p)`, the source's three-point function on the three
neighbours. Degenerate positions and repeated leaf labels are retained. A
root-fixed leaf is the equality-gated event (certain when its supplied position
is its terminal, empty otherwise), so coincident terminals require no open edge
and no extra assumption.

`g_tsum_weight` and `u_tsum_weight` perform the complete countable Tonelli
summation. An ordinary node gives one first-moment factor. A joint node gives
exactly one second-moment factor after its two free neighbours are summed.
The factor-count identities are
\[
 \tau_G+3j_G+1=2p,\qquad \tau_U+3j_U+2=2p.
\]
Consequently each compressed diagram evaluates to
`secondMoment^gJoints * firstMoment^gTau`, with the required total number
`2p-1-3j` of residual two-point edges.

The two alternating joint counts sum to $p-1$, hence `bestMark` has at least
$\lceil(p-1)/2\rceil$ joints. It would be wrong to discard the other $k$ values,
so `demote_weight` proves the additional per-shape step: if $j\ge k$, excess
second moments are replaced by three first-moment factors using the ordinary
accepted bound $M_2\le\chi^3$. Conservation of edges turns this into exactly
`secondMoment^k * firstMoment^(2p-1-3k)`, with **no coefficient change**. This
covers $k=0$, $k=\lceil(p-1)/2\rceil$, and every intermediate value, including
$p=2$ and the Case-2 use $p=6,k=2$.

## Transitivity and endpoint checks

`secondMoment_root_independent_of_transitive` proves second-moment invariance
from arbitrary profile-preserving vertex equivalences, through the product-law
and connection-event transport APIs. `conn_row_sum_of_transitive` similarly
specializes the accepted general-transitivity row-sum result and identifies its
mean volume with the literal first moment. These are the only two invariance
facts needed by the diagram evaluation. Additive translation invariance is used
only as a convenient specialization; the source's general transitivity version
is also proved.

The empty/repeated case, degenerate `p=2` exponent, maximal and zero joint
counts, countable infinite vertex sets, and full non-plane atlas are included.
No `MixedSixth` certificate, monomial splitting, $N(S)$ argument, plane-tree
substitution, modified coefficient, or empirical asymptotic is used anywhere in
the general proof.

## Validation

Only `.ultramath/smx5utemd/m1/` was written. Production and its git/toolchain
configuration were read-only. `build.sh` runs the following focused checks,
sequentially and without a package build:

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true \
  -R "$HERE" -o "$HERE/.scratch/build/Defs.olean" "$HERE/Defs.lean"
lake env lean -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true \
  -R "$HERE" -o "$HERE/.scratch/build/Basic.olean" "$HERE/Basic.lean"
```

`LEAN_PATH` is prefixed only with the member's private build output so
`Basic.lean` can import `Defs`. The script captures the output in `logs/`. The
final run exits 0 for both modules. Their final `#print axioms` commands report
only `[propext, Classical.choice, Quot.sound]` for the general, transitive, and
canonical power-law generalized tree-graph theorems. There is no `sorry`,
`admit`, `native_decide`, custom axiom, or conclusion-shaped moment premise.


## Production integration

The files are integrated as `TreeExpansion/I416/Defs.lean` and `TreeExpansion/I416/Main.lean`; the latter imports the former by its production module name. Focused strict checks repeat the private ordered build and the ordinary package-target dependency build. The historical I.4.16 ledger material is retained beneath the new FULL statement only as development history.
