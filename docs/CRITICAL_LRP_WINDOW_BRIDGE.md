# Finite edge boxes, canonical windows, and the exterior obstruction

The accepted `CriticalVolumeTail/Window/{CylinderLaw,ClusterLink,Bridge}` modules identify
exactly what a finite induced box does—and does not—identify at an ambient canonical law.
This is a productive boundary result, not a proof of the previously open `hwin`.

## Restricted probability and cluster identities

For an injective finite edge index set `emb : ι → Sym2 V`, `CylinderLaw` proves the ordinary
product-cylinder formula for every Boolean/Prop pattern. In particular,
`longRangeMeasure_fibSet` and `longRangeMeasure_biUnion_fibSet` compute the canonical measure
of finite edge fibres as the product `confWeight` sums. These are unconditional identities,
without integrability, graph transitivity, or exploration hypotheses.

`ClusterLink` defines `clusterIn`, the finite set of window vertices connected to the root,
and `boxCluster`, the corresponding root cluster using only the finite box's reachability.
`clusterVolIn_finset` identifies the numeric volume of the former with its finite cardinality.
At the special ambient configuration `openEdges σ`, whose only open edges come from the finite
box with bits `σ`, `reach_iff_connects` identifies finite-box reachability with canonical
connectivity. When box edges and the root are internal to the window,
`clusterVolIn_openEdges_eq_clusterF_card` identifies the corresponding `clusterF` cardinality
exactly.

Those equalities concern the configuration with **no open exterior edges** supplied outside the
box. They do not assert the same identity at an arbitrary `ω` under the canonical law.

## What transfers, and what does not

`Bridge.lintegral_edgeOf` proves the canonical integral of a function of finite edge data is its
finite-box `confWeight` sum. Consequently `finiteBox_expectation_le_window_integral` gives

$$E_{\text{finite box}}\;|K_{\text{box}}\cap F|\;\le\;
\int |K_0\cap F|\,dP_\beta.$$

On the other side, `boxCluster_event_subset` gives

$$\{|K_{\text{box}}\cap F|\ge n\}\subseteq\{|K_0\cap F|\ge n\}.$$

This is the wrong direction for promoting a finite-box upper tail bound to an ambient-window
upper bound. In particular it cannot fill the canonical `hEv` equality of
`MonotoneFiniteBox.window_le_of_box` just by working with induced edges.

The reason is not a missing optimization: relations to distant window vertices may go through
an exterior vertex. `wit_strict` formalizes a three-vertex concrete configuration with box
cardinality one and ambient-window cardinality two. `wit_window_mass_pos` shows that the
two-exterior-edge cylinder forces ambient-window volume at least two and has positive canonical
measure whenever both weights and the intensity are positive. `longRangeMeasure_pair_cylinder`
computes that cylinder's mass exactly.

No theorem here proves a strict *measure* inequality between the full window-tail event and its
box sub-event; that extra step is not implied by the configuration-level example. Nor is the
explicit `confWeight/patternSet` sum silently described as a completed `evProb` rewrite. Those
are distinct, smaller statements than the remaining canonical bridge.

## Corrected route

Use the finite restricted-law identities and expectation inequality directly when appropriate,
and keep the external edge set in every ambient-tail assertion. The missing canonical step is
the infinite-volume Borel decision-tree/revealment estimate, not a simpler proof that an
induced-box cluster equals the ambient cluster. Accordingly the `windowBox` assembly in
[the monotone box note](CRITICAL_LRP_MONOTONE_FINITE_BOX.md), the full canonical `hwin`,
`hEv`/`hChi`, `SusceptibilityBound`, and the critical volume tail remain open.
