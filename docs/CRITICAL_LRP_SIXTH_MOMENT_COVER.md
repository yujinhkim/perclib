# Sixth mixed moment: the exact cover residual and a false shortcut

`Correlation/SixPoint/MixedK2/SixthMoment` independently checks computations
for Lemma I.4.16 at `p = 6`, `k = 2`, at the actual normalized cutoff law.

## Proved reductions

* `lintegral_cardFun_six_eq` expresses the sixth cluster moment as the exact
  sixfold sum of joint connection probabilities, using Tonelli alone.
* `tsum_slotK2Six_six` evaluates every two-hub slot at exactly
  `(E|K|²)² (E|K|)⁴`, using full translation invariance and root independence
  of the second moment. Since `E|K| ≥ 1`, each has bound
  `(E|K|²)² (E|K|)⁵`.
* `sixth_moment_of_sixCover` shows that a cover of the sixfold joint event by
  the `945` two-hub diagrams implies `E|K|⁶ ≤ 945 (E|K|²)²(E|K|)⁵`.
* `sixthMomentMixed_of_sixCover` instantiates this literally as
  `CaseTwo.SixthMomentMixed M`.
* `sixth_moment_of_eventCover` replaces the diagram-specific condition by an
  arbitrary `945`-event cover with the same bound on each shape, without
  assuming that the two-hub diagrams are the correct ones.

The Case-2 excluded-error consumer `p2ExclError_tendsto_zero_of_sixCover`
preserves `hP`, `Hydro`, `d = 3α` and eventual finiteness of the second moment.

## Refutation of the two-hub cover

`HubK2SixCounterexample.sixCover_false256` disproves `SixCover` on the
vertex-transitive six-cycle at opening probability `1/256`. At the collapsed
tuple `(0,3,3,3,3,3)`, the three-edge connection cylinder forces a lower bound
of `θ³`, while all hub pairs and all 945 labellings together have a smaller
upper bound of order `θ⁶`. Hence that collapsed two-hub cover cannot be used
for the proof of Lemma I.4.16 at `p = 6`.

This is a counterexample to a proof route, **not** to the generalized tree-graph
inequality. The latter stays true, with printed coefficient `945`. A source
proof needs the full tree/BK decomposition with degenerate configurations
handled per tree rather than after reducing them to two hubs.

The related source erratum from the audit is only about the printed
proof-sketch's `(2p−1)!!` terminology versus the statement's `(2p−3)!!`; this
package follows the statement and does not change its constant.

## Scope

`SixCover` is not unconditionally proved. The generalized event-cover residual
is also retained, not discharged, so this is **not** a completed proof of
`CaseTwo.SixthMomentMixed`. All seven modules rebuild with strict flags and all
reported proof axioms are standard. Their integration target passes
`lake build --wfail PercLib.CriticalLRP.Correlation.SixPoint.MixedK2.SixthMoment.Axioms`.

## Single-branch computation: a bounded auxiliary result

The subsequently reviewed `HubOne` package gives an exact single-branch
leaf/branch evaluation $(E|K|^2)^2(E|K|)^3$, and its conditional moment
assembly uses an explicit, unproved `SixCoverOne` premise. It proves the
fully collapsed tuple $c=x$ case with one appropriate root link. It does not
show that this cover holds at production's refuting tuple `(0,3,3,3,3,3)` or
at arbitrary collapsed configurations. Its conditional assembly must not be
confused with either real tree/BK realization or the actual sixth-moment input.
The subsequent compiled `SingleBranchObstruction` example settles this tuple in the other direction.
For every `pat : Fin 945 → Equiv.Perm (Fin 6)`, `sixCoverOne_false256` disproves the literal
`SixCoverOne` at the homogeneous six-cycle and θ = 1/256. Five arm estimates, together with the
root-placement calculation, give every branch-slot a bound of order θ⁶: the 945-shape aggregate is
at most `945·6·32·θ⁶`, below the three-edge event's forced θ³. The fully collapsed tuple is different,
so this is entirely consistent with `sixCoverOne_collapsed`.

This is a compiled refutation of the conditional **single-branch route**, as well as the earlier
collapsed two-hub route. It is not a counterexample to the source's moment inequality or its actual
long-range lattice law; a genuine tree/BK realization is still needed.

## A genuine residual-second attachment class

`Correlation/SixPoint/MixedSixth/ResidualSecond` proves the split `j = 2` followed by `i = 7` for
**every** `k : Fin 15`. The original nine walk certificates are reorganized into seven finite
edge-disjoint ones: the first two are genuine joint groups, while the other five are singleton
connections. This is not the failed collapsed two-hub or single-branch predicate, and no raw
two-point factor is substituted for a joint one.

The rooted and root-chain peels evaluate to `(E|K|²)²(E|K|)⁵` without moment finiteness. No old
comb centre is summed as an erroneous volume factor; only those obsolete centres are unioned
inside the probability event, with both attachment positions retained in the diagram. The empty
configuration realizes a fully collapsed instance. Other second-attachment positions still need
their own realization/evaluation, so the whole p = 6, k = 2 bound remains open.

## A second-spine attachment class

`Correlation/SixPoint/MixedSixth/SecondSpine` proves the separate split
`j = 2, i = 6` for every `k : Fin 15`. Its raw nine-walk realization becomes
seven finite certificates, again with two genuine joint groups and five
singleton connections. Both peel orders evaluate to `(E|K|²)²(E|K|)⁵` without
assuming finite moments. Repeated terminals and attachment positions are kept
explicit. This class adds to rather than replaces the `i = 7` result. No claim
is made that the remaining positions, the 945-shape cover or Lemma I.4.16 are
complete; see [the detailed review note](CRITICAL_LRP_SMX434DKV.md).

## A first-spine attachment class

`Correlation/SixPoint/MixedSixth/FirstSpine` proves the additional split
`j = 2, i = 5`, again for every terminal label. The comb reflection preserves
all nine walks and their edge disjointness, giving two joint groups and five
singletons. Its root-joint and residual-chain sums evaluate exactly to
`(E|K|²)²(E|K|)⁵` without moment finiteness. This still leaves other attachment
positions and the full mixed-sixth assembly open; it is not a complete 945-cover.

## A new first-split class at `j=0,i=1`

`Correlation/SixPoint/MixedSixth/SiblingArm`, independently rebuilt from
`smx55p1yd/m8`, treats the actual first split `j=0` with second attachment `i=1`.
The first landing point is on `p0` and the second on `p1`, so this is not a
repackaging of any completed `j=2` class. Two genuine joints are certified by
`p0,Q++(p0-suffix)` and `p1,Q'++(p1-suffix)` respectively; `p2,p3,p4,s1,s2` give
five pairwise-disjoint singleton links. All nine walks and the original joint
`Nodup` condition are preserved, including nil-walk collapses.

The evaluation gives $(E|K|^2)^2(E|K|)^5$ for all fifteen terminal labellings.
Separate root-on-root, root-chain and outer-root peels handle all root positions,
with no moment-finiteness premise or unwanted factor two. This proves only that
literal class, not other first splits, the global coefficient union, or Lemma
I.4.16.

## Completion of all eight attachment positions at `j=2`

The `ThirdArm`, `FourthArm`, `FirstSpine`, `SecondSpine`, `SecondArm` and
`ResidualSecond` modules respectively cover `i=3,4,5,6,2,7`. Two independently
reviewed packets from `smx54j170` now close the remainder:

* `RootArm` covers `i=0` by constructing two genuine joint certificates and five
  singleton certificates from all nine walks and splitting the root arm at the
  second landing point. Exact first-spine evaluation is applied after exchanging
  terminal roles; the realization geometry itself is a distinct proof.
* `FirstJointArm` covers `i=1` by a comb reflection into the fourth-arm
  certificate, preserving the joint edge `Nodup` and both literal landing
  conditions. A separate root-on-origin peel and a transported root-chain
  evaluation cover all terminal roles.

Every class includes all fifteen terminal labellings and permits arbitrary
coincidences without deleting arms. At `j=2`, this closes all eight attachment
positions, with the separately retained factor two for the two same-arm orders
at `i=2`. This does **not** assemble other first splits, absorb the constructive
840 shape count into the printed 945, or prove arbitrary Lemma I.4.16.
