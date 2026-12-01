# Actual finite-DFS final path and complement-S vdBK

`Correlation/Gladkov/FiniteDFS/RouteGeometry/Basic.lean` was accepted and
independently rebuilt from `smx51hdph/m5` at production base `c3954b99`.
It repairs and checks the earlier unaccepted `smx46t47y/m2` draft rather than
promoting that draft directly. The primary source is Gladkov, arXiv:2408.08457v2,
Section 6.2 and the preceding final-path argument.

## What is proved

The concrete stack of the arbitrary finite-host `FiniteDFS.dfs` satisfies a
strengthened `RouteValid` invariant. Its reversed vertex list is simple, starts
at the root and, after hitting a target, ends at that target. An explicit
`SimpleGraph.Walk` has that list as support, and every edge is open and revealed
in the first DFS configuration.

`offPath = completed` identifies vertices backtracked off the final stack with
completed DFS frames. Every incident host edge of such a vertex was queried.
Starting at an unvisited target `z`, a connection to the root is followed until
first entering the stack. Entering a completed frame instead would contradict
freshness and revealment. This produces a host walk whose edges before the
first stack entry are all outside `S`.

Two such connectors and ordered initial/final segments of the simple final path
give `ForcesOn` connection certificates in the first copy and the actual
adaptive `evalFirst (dfsTree ...)`. Their certificate intersection is contained
in `Sᶜ`, matching the printed definition rather than the extraction that lost
an overbar. Both endpoint orders are handled, and membership in the two-term
`FiniteTree.vdbkEvent` union is proved on the concrete `dfsTree`.

For distinct targets `t` and `z`, and host-supported Bernoulli profiles, the
finite-tree vdBK theorem yields
`routeAt_joint_le_two_prod`, of the schematic form
$$\mu(J_{t,z})\le 2P(a\leftrightarrow z)P(t\leftrightarrow z).$$
For `a=a`, `targets={b,c}`, the instances `t=b,z=c` and `t=c,z=b` give the exact
upper terms $2P(ac)P(bc)$ and $2P(ab)P(bc)$. Host support of the adaptive second
copy follows edge by edge from host support of both original copies.

## Deliberate boundary

The left event uses the first-copy route and connection plus the second-copy
connection through `evalFirst`. The final path is open in both, so any further
second-copy route restriction would give an upper-bound superset, not an
asserted equality with the full source route event. This suffices for these
upper estimates, not for the full numerator assembly.

This file provides the upper estimate, not the complete numerator or Gladkov
Theorem 5.2. The independently rebuilt `RouteAssembly/Basic` supplies the
genuine continuation/HK numerator and proves the finite-host constant-eight
inequality. It maps the true joint into this upper superset, without claiming
equality. See `CRITICAL_LRP_ROUTE_ASSEMBLY.md`. Its concrete `Continues`,
`AllS`, and route `Decides` obligations remain explicit, as are general
`GladkovInput`, I.2.7, and the infinite-volume limit.
