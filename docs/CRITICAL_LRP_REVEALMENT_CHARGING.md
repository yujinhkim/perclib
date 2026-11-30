# Infinite-edge revealment charging and the truncated cluster bound

`DecisionTree/Revealment/Charge.lean` and `CriticalVolumeTail/ClusterDecides/RevealmentBound.lean`
complete the adaptive step↔edge charging layer on the whole canonical infinite edge set.

## Exact charging

`stepEvent T i e` consists of configurations where the tree queries `e` at step `i`. Halting
contributes zero. `mem_edges_iff`, `revSet_eq_iUnion` and the all-time union identity express
recorded queries in terms of those events, while `measurableSet_stepEvent` derives their
measurability from actual transcript cylinders.

For nonrepeating trees, `disjoint_stepEvent` proves the step events disjoint. Therefore:

* `measure_revSet_eq_sum` sums probabilities of steps into the revealment probability;
* `sum_optWeight_eq_revSet_indicator` identifies total queried weight with the weighted queried
  set, pointwise;
* `charging_identity_edgeMeasure` and the all-time counterpart identify it with the canonical
  weighted revealment sum;
* `revealment_sum_of_bkl` bounds one-step divergences summed over steps and edges, preserving
  $D(P_{\beta_1}\Vert P_{\beta_2})$, not the reverse budget.

The canonical replay trees are nonrepeating, and `revSet_replayTree` identifies the abstract
revealment event with the canonical `Inf.istate.quer` set.

## Measurability and discovered-set charging

For a fixed previous state, the next exploratory state depends on one fixed edge's bit. Induction
therefore proves `measurableSet_istate_eq` and measurable cardinality level sets of the discovered
set. This is explicit finite dependence, not compactness or halting assumed a priori.

`revealment_budget_template` charges incident queried edges to a discovered set. The canonical
cap bounds the discovered set, while `iquer_incident` supplies the required incidence. Hence the
infinite-edge budget is controlled by incident-weight normalization and discovered-size level
probabilities.

`RevealmentBound` proves pointwise that every discovered set has cardinality at most the actual
root cluster, via reachability. For countable infinite `V` with the canonical constructed
endpoints, `revealment_budget_clusterTail` therefore gives the sharper bound by
$$A\sum_{j=1}^{n}\mathbb P_\beta(\min(|K_{\mathrm{root}}|,n)\ge j).$$
Conditional on `∀ v, weightAtE lftSym rgtSym J v = A`, not as an automatically available
normalization. Measurability and the discovered/cluster comparison are now proved rather than left
as hypotheses. Unless one proves finite incident normalization, $A=\infty$ can of course make the
display uninformative.

## Finite-word conversion and what remains

The subsequent `BudgetFibre`, `KLRev`, and `BudgetHorizon` modules prove the finite-word conversion,
its finite canonical KL bound, and the cluster-replay instantiation. `KLRev` still assumes constant
incident-weight normalization. `BudgetHorizon` requires real summability for its all-time form;
this does not provide an unconditioned infinite-depth KL comparison.

`AdaptivePlan/KLRevLE.lean` weakens the exact normalization premise to `weightAtE ≤ A` at every
vertex, and gives the incident-supremum form without such a premise. The concrete long-range
normalization calculation remains separate. The replay-level positive-weight premise still includes
unused loops and excludes the paper's radial model.

Further infinite-time KL comparison, conditional halting-time law, ambient window
`hEv`/`hChi`/`hwin`, infinite-volume susceptibility bound, and critical $n^{-1/2}$ tail.
