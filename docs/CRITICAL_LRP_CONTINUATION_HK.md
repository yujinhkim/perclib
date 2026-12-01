# Finite-tree continuation/HK for Gladkov's Theorem 5.2

`Correlation/Gladkov/DecisionTree/HK/Continuation/{Basic,Fibres,Main,Dual}.lean`
was accepted and independently rebuilt from `smx51hdph/m4` at production base
`4f348f82`. The increasing source was read in Gladkov, arXiv:2408.08457v2;
both the pre-existing partial draft and the new decreasing dual were checked,
not merely imported as trusted input.

## Exact theorem interface

For arbitrary finite coordinate type, inhomogeneous unit-interval profile,
well-formed finite four-way trees `t₁,t₂`, `Continues t₁ t₂`, `AllS t₁`, and
leafwise complete-run `Decides` premises, the module proves
$$\mu(B)^2\le\mu(A)\,\mu_2(\operatorname{joint}(t_2,B,B)),$$
when `B=A∩D` and `D` is increasing. It proves the corresponding ratio
$$\mu(B)^2/\mu(A)\le\mu_2(\operatorname{joint}(t_2,B,B)).$$
`AllS` means every old node assigns its edge to `S`; `Continues` preserves all
old nodes and classes exactly. There is no monotonicity premise on `A` or `B`.
The actual adaptive `FiniteTree.joint` is used, not two independent copies.
Zero mass of `A` is treated directly, without requiring a positive history.

The old root is decomposed by its two answer fibres. Exact configuration-atom
products identify conditional tree and amalgamation masses, and finite weighted
Cauchy--Schwarz finishes the induction. This retains arbitrary inhomogeneous
probabilities and all finiteness measures only as genuine probability bounds,
not as new model inputs.

## Decreasing alternative

`continuation_hk_sq_of_isLowerSet` and `continuation_hk_of_isLowerSet` prove the
same forms for `IsLowerSet D`. Complementing only an event does not commute
with an adaptive tree, so `Basic.lean` also defines a tree that swaps its answer
branches and a path/config complement. The dual module proves exact identities
for evaluated `S`, `evalFirst`, complete paths, decidability and the adaptive
joint event. Under `q↦1-q`, it preserves the entire two-copy product mass, not
just its marginal. The combined interfaces
`continuation_hk_sq_of_isUpperSet_or_isLowerSet` and
`continuation_hk_of_isUpperSet_or_isLowerSet` cover either refinement alternative
present in the source.

Explicit one-coordinate open and closed examples give non-vacuity checks for
the actual inequality, rather than a universal or empty event only.

## Remaining gaps

This completes the abstract finite-tree formulation of Theorem 5.2 with the
above interfaces. It does **not** construct the concrete `dfsTree` facts required
at every Section 6.2 application: `Continues`, `AllS`, and complete-run
`Decides` for the actual route and connection events. The subsequent
`RouteAssembly` does combine the genuine numerator with the larger
`RouteGeometry` upper event and proves the finite-host constant-eight inequality,
but only under concrete preliminary `Continues`, `AllS` and route `Decides`
hypotheses that are still open. It does not discharge these adapter facts,
establish general `GladkovInput`, or pass to infinite volume. See
`CRITICAL_LRP_ROUTE_ASSEMBLY.md`. Gladkov Section 6.2 and Hutchcroft
I.2.7 therefore remain unfinished.


## Completed concrete finite reduction

`Continuation/Adapter` now discharges the formerly open concrete facts:
actual old-tree continuation, AllS and complete-run route decidability. The
native continuation handles arbitrary connection events because it reveals all
coordinates. Its route lower bounds are proved on the exact adaptive `dfsTree`
joint. The earlier separate `RouteAssembly` then combines these with the
`RouteGeometry` upper event. `Continuation/FullAssembly` produces the
finite-host constant-eight inequality under only distinct targets and a host-
supported Bernoulli profile; no preliminary adapter hypothesis remains there.
It does not close general `GladkovInput` or infinite-volume I.2.7, and leaves
the first unrefined `abc` application outside rather than conflating it with the
route-marginal assembly.
