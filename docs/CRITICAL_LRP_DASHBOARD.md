# Critical long-range percolation I — progress dashboard

> **THE PAPER IS NOT COMPLETELY FORMALIZED.** This dashboard separates proof checks, source coverage, model inputs and publication. Do not infer completion from an import-closure count or a clean axiom report.

Generated: `2026-12-01T02:22:45.006489+00:00`. Schema: `1`. Source digest: `8c3df7ca0479036870cf11d434087af3f120f3676b3e53f9b2a24166b533d77c`.

## Current snapshot

| Item | Current value |
|---|---|
| Production branch | `work/yujinhkim-critical-lrp-orchestration` |
| Committed production revision | `323efa60fe5f27bab73479e8f13bebedaf01b47f` |
| Local source-only mirror | `9958f3006af6aed5e8721286c53cc21aeb9d6201` |
| Fetched GitHub mirror tip | `2dfe7bbc897a4d102079d14afb5b8cf82a221ba2` (reflected remote, fetched through the connected repository) |
| Current integration batch | `complete eight-direction source snapshot validated; mirror update pending` |
| Current source validation | **passed_for_this_source_snapshot** |
| Current research run | `smx3yuze3`: `solved`, 0 working, 8 accepted, 0 awaiting verdict |
| Unowned workflow edit | **Excluded from every staging list and mirror patch.** |

## Source-result ledger

**20 FULL · 46 PARTIAL · 9 NOT FORMALIZED**, of 75 numbered items.
These are deliberately not percentages of completion. FULL entries include printed conditional claims whose intended canonical-model inputs may still be missing.

The item-by-item ledger is [CRITICAL_LRP_COVERAGE.md](CRITICAL_LRP_COVERAGE.md). The independent supporting checks are recorded in [CRITICAL_LRP_FIDELITY_AUDIT.md](CRITICAL_LRP_FIDELITY_AUDIT.md).

## Build and proof checks

* Import closure: exit **0**; ok: all 1657 modules of PercLib are in the import closure of PercLib.lean.
* Latest build log reports success: **True**.
* Latest axiom summary: `Production declarations: 27889 ; Nonstandard axioms: 0 ; Missing target declarations: [] ; LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_sum_nextWeight: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_budget_eq_tsum_revSet: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_replay_klStream_le_clusterTail: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_tsum_nextWeight: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_sum_range_nextWeight: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_replay_klStream_le_clusterTail_le: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_replay_klStream_le_clusterTail_iSup: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.ClusterReplay.RevealmentCharge.Budget.revealment_budget_template_pointwise: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.ClusterReplay.RevealmentCharge.IncidentSum.weightAtE_eq_tsum_mk: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.ClusterReplay.RevealmentCharge.IncidentSum.Model.kernel_self_eq_zero: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.ClusterReplay.AdaptiveSequence.StreamKL.klStream_le_budget_of_nonneg: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Orchestration.SourceModelData.kernel_clusterTail_nonneg: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Orchestration.Witness.NNComparison.witness_A_pos: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.ClusterReplay.AdaptiveSequence.StreamKL.sum_cap_clusterTail_eq_sum_range: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.ClusterReplay.AdaptiveSequence.StreamKL.summable_stepKL: ['Classical.choice', 'Quot.sound', 'propext'] ; SourceRevenue.revenue_bound_fails_longRange: ['Classical.choice', 'Quot.sound', 'propext'] ; SourceRevenue.MatchModel.weightAtE_matchJ: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Orchestration.SourceModelData.exists_incidentTotal_pos: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.ClusterReveal.BorelCompute.replayTree_borelComputes: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.ClusterReplay.AdaptiveSequence.StreamKLLimit.klDiv_streamLaw_le_iSup: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.KLBern.abs_sub_le_of_klDiv_le: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.AdaptivePlan.finite_depth_event_comparison: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.ClusterReplay.AdaptiveSequence.StreamKL.klDiv_streamLaw_le_revealedWeight: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.SourceComparison.source_event_comparison: ['Classical.choice', 'Quot.sound', 'propext'] ; SourceNormTransport.longRangeMeasure_div: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.ClusterTailNorm.theorem13_tail_comparison_at_source: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.NearCritical.susceptibility_bound_of_derivative_lower_bound: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.I510Degenerate.exists_ray_pairwise_distinct_counterexample: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Analysis.I32.proposition_I_3_1_nat_of_restoration_lrKernel: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Correlation.Gladkov.three_point_sq_le_of_dfs_route_bounds: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.I214.exists_sum_tau_lower_of_i214_lower: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Orchestration.SourceModelData.twoIntensityTailComparisonFinite_at_source: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.ExcursionMass.diracMassCarrierLaw_sigmaFinite: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Orchestration.SourceModelData.exists_criticalVolumeTail_at_source: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Orchestration.M8.radial_moment_expectation_lower: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.LevyAnalysis.expGaussianMixture_exists_density: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Orchestration.SourceModelData.lawSusceptibility_ne_top_of_mul_rowMass_lt_one: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Orchestration.I511.exists_radialNear_le_ofReal_case2: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.TreeExpansion.HubK2SixCounterexample.sixCoverOne_false256: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Correlation.Gladkov.Triangle.three_point_sq_le_of_triangle_route_bounds: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.ExcursionMass.diracMassCarrierLaw_laplace_exponent: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Orchestration.SourceModelData.tendsto_lawSusceptibility_toReal_real_nhdsLT_atTop: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.GladkovAmalgam.prodBernoulli_twoEdge_hk: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.GladkovAmalgam.prodBernoulli_queryAt_inter_pair: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.GladkovAmalgam.prodBernoulli_mem_treeSet_inter_pair: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.GladkovAmalgam.prodBernoulli_twoEdge_vdbk: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.GladkovAmalgam.prodBernoulli_twoEdge_vdbk_exact_example_eq_product: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.GladkovAmalgam.prodBernoulli_branchList_hk: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.PowerLawTriangle.cutMass_ODE_at_of_flux: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.PowerLawTriangle.cutMass_flux_triangle_bounds: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.PowerLawTriangle.sourceModelWitness_triangle_differential_bounds: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Orchestration.I511.exists_case2_radial_moment_expectation_lower_of_eventual: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Orchestration.I511.exists_case3_radial_moment_expectation_lower_of_eventual: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Correlation.Gladkov.DFSFive.three_point_sq_le: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.SixPoint.MixedSixth.cert_of_walks: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.SixPoint.MixedSixth.residualSecondSlot_tsum_root_chain: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.SixPoint.MixedSixth.residualSecondEventK_tsum_le: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.I213Case2.spatialTwoPointAverage_of_caseTwo: ['Classical.choice', 'Quot.sound', 'propext'] ; sorryAx: 0`.
* Latest Python summary: `Ran 71 tests in 44.151s ; OK`.
* These log lines are historical unless `matches_current_source` is true in the JSON.
* The old source-only cold build timed out after one hour; it is **not** a passing verification and is not being retried unchanged.

## Next genuine inputs

- Finite lower-intensity susceptibility at the near-critical parameters, including the layer-cake and Markov inputs needed to turn the newly proved two-intensity comparison into a near-critical volume-tail estimate. Zero infinite-cluster probability alone does not imply finite mean.
- Canonical high-dimensional sharpness and critical two-point estimates needed for Theorem I.1.15, rather than only high-temperature or conditional first-moment interfaces.
- Case-specific moment asymptotics and their jointly satisfiable model inputs for I.4.15; the new two-intensity component does not supply these inputs.
- General labelled-tree/BK and event-cover work for the remaining mixed moments in I.4.16, especially the incomplete k=2 and general-p cases.
- The stated Gladkov inequality I.2.7, and the superprocess, canonical excursion-measure and weak-limit constructions in I.1.9 and I.1.17.
- A complete review of the remaining source statements and model hypotheses. The ledger classifications and clean compilation do not themselves establish coverage of all 104 pages.

## Research activity

Previous run `smx3wh6u3`: 8 accepted reports, solved. Its older delayed wake notices carry no new pending submission.

Current participant directions (not accepted results):

- Adaptive-list HK and arbitrary finite-tree freshness
- Complement-S adaptive vdBK
- Canonical off-corner differential/triangle bounds
- I.2.13 HD spatial estimate
- I.4.2 rate at the cutoff law
- Literal I.5.11 radii and lower spatial moments
- Five-vertex ordered DFS
- Residual-second mixed-sixth attachment class

Only a reviewed, independently rebuilt and integrated submission counts as a result.
A swarm remaining within its own time/step budget is not a weekly-quota signal.
Quota status: No weekly quota meter is exposed by the available session tools. Do not interpret a swarm's fixed run limits as the weekly quota.

## Delivery and maintenance

Adaptive/spatial snapshot 9958f3006af6aed5e8721286c53cc21aeb9d6201 was pushed and independently fetched with source digest 4a3fa99ab29e21ee629da904ff35a3b6865e6896e93ddc6e8d6f52b5c8017697. The eight-direction snapshot 323efa60fe5f27bab73479e8f13bebedaf01b47f is fully validated and awaiting mirror publication. Publication remains source/document-only with no .github change and no GitHub CI claim.

The `docs/` and `results/` copies are generated together. The JSON is the machine-readable record; Markdown has no live background service privilege.
Refresh it after each accepted packet, validation, commit/push, stalled run or quota signal:

1. Refresh .scratch/dashboard/activity.json from Ultramath direction/report/verdict records.
1. Run the full validation suite and write current-validated-state.json with its source digest.
1. Refresh the connected GitHub mirror through the authorized connector before reading its tip.
1. From the production worktree, run python3 scripts/update_critical_lrp_dashboard.py.
1. Commit dashboard state with its corresponding proof/integration batch.

```sh
cd .scratch/critical-lrp-orchestration
python3 scripts/update_critical_lrp_dashboard.py
python3 scripts/update_critical_lrp_dashboard.py --check
```

For the project-overview copy see [results/critical-lrp-dashboard.md](../../results/critical-lrp-dashboard.md). The project-root Markdown links have been normalized separately; this note does not override a source-ledger status.

The current full-validation log paths are under `.scratch/verification/` in this production worktree. Use the committed source itself as the reproducible proof artifact.
