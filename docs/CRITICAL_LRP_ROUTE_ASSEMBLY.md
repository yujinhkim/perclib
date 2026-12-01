# Finite-host Gladkov route and three-point assembly

`Correlation/Gladkov/FiniteDFS/RouteAssembly/Basic.lean` was accepted and
independently rebuilt from `smx52mqyn/m1` at production base `e2d8db9`.
It joins the finite-tree continuation/HK lower bound to the actual final-path
and off-path route vdBK estimate, without assuming the squared conclusion.

## One literal route

For a finite simple host `G`, root `a`, distinct targets `t≠z`, and an
inhomogeneous Bernoulli profile supported on the host, take
`A = routeAt … t`, `D = conn a t ∩ conn a z`, and `B = A∩D`. Applying the
proved abstract continuation/HK theorem to the actual `dfsTree` and
`nativeDfsContinuation` gives
$$\mu(B)^2\le\mu(A)\,\mu_2(\operatorname{joint}(T',B,B)),$$
**provided** the preliminary tree satisfies `Continues`, `AllS`, and complete-run
`Decides` for `routeAt … t`.

The arbitrary event `B` is genuinely decided by the native continuation: on
the same no-repeat branch it reveals every native coordinate, so two complete
runs have identical first configurations. This is proved inside the module,
not wrapped as a new decidability assumption.

The true joint event is then included in the connection-only event used by
`RouteGeometry.routeAt_joint_le_two_prod`. Measure monotonicity and the
factor-two upper estimate give
$$\mu(R_t\cap abc)^2\le 2\mu(az)\mu(tz)\mu(R_t).$$
It does not recover the discarded second-copy route restrictions or claim
equality with the upper superset; it deliberately uses inclusion.

## Constant eight at finite host size

The same theorem for both routes, with explicit pair commutation and symmetry
of the two-point connections, feeds the production route partition and
`three_point_sq_le_of_dfs_route_bounds`. It gives
$$\mu_1(a\leftrightarrow b,\ a\leftrightarrow c)^2\le
 8\mu_1(a\leftrightarrow b)\mu_1(b\leftrightarrow c)\mu_1(c\leftrightarrow a).$$
Here `b≠c`, the profile is host-supported, and the following preliminary facts
remain hypotheses: `Continues`, `AllS`, complete-run decidability of
`routeAt … b`, and complete-run decidability of `routeAt … c`. They are not
discharged by a typeclass alias.

## Concrete adapter and the completed finite part

`Continuation/Adapter` discharges the preliminary facts at last: `Continues`
preserves the actual old tree and its classes, `AllS` holds for every DFS query,
and a complete compiled response path determines the whole concrete final DFS
state. It yields complete-run decidability for actual first-hit routes and for
unions of first-hit routes. The native full-coordinate continuation also
decides arbitrary connection and three-point events; host-only continuation is
not falsely given arbitrary off-host coverage.

`Continuation/FullAssembly.three_point_sq_le_finite_dfs` combines this with the
route assembly and gives the exact finite-host inequality
$$\mu_1(a\leftrightarrow b,\ a\leftrightarrow c)^2\le
 8\mu_1(a\leftrightarrow b)\mu_1(b\leftrightarrow c)\mu_1(c\leftrightarrow a).$$
Its remaining assumptions are only `b≠c` and support of the inhomogeneous
Bernoulli profile on the finite simple host. There is no conjectural-decidability
or adapter input in this final statement.

The finite host part is therefore complete in this concrete inhomogeneous
finite-tree/DFS setting. The separate first unrefined `abc` application still
requires the supported-domain route-target assembly noted by the adapter; it
is not confused with the route refinement used for constant eight. Infinite
volume, general `GladkovInput`, Hutchcroft I.2.7, randomized PDFS and the
four-point problems remain outside this completed finite-bound argument.
