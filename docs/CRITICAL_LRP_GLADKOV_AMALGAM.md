# Fixed-revealed-set amalgamation for the Gladkov route

`Correlation/Gladkov/Amalgam` proves the deterministic restriction of the
amalgamation lemma used in decision-tree percolation arguments. **It does not
prove Theorem I.2.7 or the random decision-tree version of the lemma.**

## Statement and model

Two independent inhomogeneous Bernoulli configurations are encoded by
`prodBernoulli (twoProfile q)` on `Set (ι × Bool)`. For a fixed `T : Set ι`,
`amalFirst T` agrees with the first copy on `T` and the second off `T`;
`amalSecond T` reverses those roles.

For measurable sets of configurations `A` and `B`, `amalgam_indep` proves
$$P(C_1\to_T C_2\in A,\ C_2\to_T C_1\in B)=P(A)P(B).$$
`map_amalFirst` proves that each amalgamated configuration has the original
law. The companion results `map_copy`, `flipConfig_map`, and `copy_indep`
prove the copy marginals, invariance under flipping copies off `T`, and
independence of events on the two disjoint copy-coordinate blocks. The flip
sends the amalgamated pair to the original pair, yielding the desired identity.
The choices $T=\varnothing$ and $T=\mathrm{univ}$ give explicit nondegenerate
identities.

## Remaining source ingredients

A random $S(C_1,C_2)$ constructed by a decision tree needs measurability and
cylindrical invariance of each $\{S=T\}$, followed by a countable partition
into the fixed-set result above. That induction, the decision-tree Harris and
van den Berg--Kahn--Reimer theorems, the influence-weighted Cauchy--Schwarz
step, and the DFS witness combinatorics remain unproved here. Consequently
`GladkovInput` must remain an explicit literature input rather than being
relabelled as proved.

The integrated module passes the project's strict elaboration and its five
audited main theorems use only `propext`, `Classical.choice`, and `Quot.sound`.
This establishes proof status for the fixed-set packet, not source coverage of
I.2.7.

## Countable self-determined random revealed sets

See [the random-amalgamation note](CRITICAL_LRP_RANDOM_AMALGAM.md) for the new
countable-family independence theorem, a genuinely random non-vacuity example,
and compiled counterexamples. This advances beyond fixed `T` while retaining
an explicit self-determination condition. The actual finite decision-tree
transcript formulation and the full Gladkov inequality remain unproved.

## General finite syntax, DFS and window limit

The later modules `DecisionTree/HK/FiniteTree/Basic`, `FiniteDFS/{Defs,Main,Audit}`
and `WindowLimit` respectively prove arbitrary well-formed finite four-way-tree
HK, concrete terminating DFS route partitions on every finite simple host, and
the finite-to-infinite induced-window passage. These are substantial but
separate inputs. The subsequent `FiniteDFS/Tree/Basic` adapter identifies the
finite-tree evaluation with actual DFS revealment, and
`DecisionTree/VDBK/FiniteTree/Basic` proves general complement-`S` vdBK on that
syntax. The subsequent `FiniteDFS/Continuation/Basic` supplies the actual old-leaf
continuation tree and its local second-copy behaviour. The independently
reviewed `DecisionTree/HK/Continuation` packet supplies abstract finite-tree
continuation/HK lower bounds for increasing and decreasing refinements, but not
the complete concrete DFS assertions needed to assemble those bounds. See
[that scope note](CRITICAL_LRP_CONTINUATION_HK.md). Independently reviewed
`FiniteDFS/RouteGeometry/Basic` now supplies the concrete final path,
off-path connectors and complement-`S` ordered forcing certificates, and proves
the exact-factor-two route upper estimates on every finite simple host. Its
left event retains only the second-copy connection needed in a valid superset;
it is not asserted equal to the source's full route event. Continuation/HK,
route-level numerator identification, `GladkovInput`, and the complete finite
and infinite theorem remain open. See [the route-geometry note](CRITICAL_LRP_DFS_ROUTE_GEOMETRY.md),
[the continuation note](CRITICAL_LRP_CONTINUATION.md) and
[the detailed scope ledger](CRITICAL_LRP_SMX434DKV.md).
Consequently `GladkovInput` is still not established generally and I.2.7 remains
PARTIAL.

A later `RandomRoutes` packet supplies exact finite-seed identity under a
combinatorial flip, not fixed-host PDFS or its pivot involution. `FiniteDFS/Influence`
similarly retains per-route continuation hypotheses explicitly.


## Finite constant-eight route assembly

The actual concrete adapter now proves `Continues`, `AllS` and complete-run
decidability for preliminary first-hit events. Native revelation of all
coordinates supplies arbitrary refined-event decidability without faking
host-only connection coverage. After the joint/HK numerator and route upper
bound are combined, `Continuation/FullAssembly.three_point_sq_le_finite_dfs`
proves the exact constant-eight inequality on every finite simple host with an
inhomogeneous host-supported Bernoulli law and distinct targets. The earlier
conditional route assembly was an intermediate interface, not this final
statement. General `GladkovInput` and infinite-volume I.2.7 remain open.
