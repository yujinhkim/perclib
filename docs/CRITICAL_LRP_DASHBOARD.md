# Critical long-range percolation I — progress dashboard

> **THE PAPER IS NOT COMPLETELY FORMALIZED.** This dashboard separates proof checks, source coverage, model inputs and publication. Do not infer completion from an import-closure count or a clean axiom report.

Generated: `2026-12-01T03:27:46.311992+00:00`. Schema: `1`. Source digest: `20581fa8adc3ff031251adc3be3034685ed4a7155d28f6d4f49b470bdbca36e8`.

## Current snapshot

| Item | Current value |
|---|---|
| Production branch | `critical-lrp-1-formalization` |
| Committed production revision | `2f30b0cf29e0f2fc1c677394ace3bd2ca33870b3` |
| Local source-only mirror | `2f30b0cf29e0f2fc1c677394ace3bd2ca33870b3` |
| Fetched GitHub mirror tip | `2dfe7bbc897a4d102079d14afb5b8cf82a221ba2` (reflected remote, fetched through the connected repository) |
| Current integration batch | `proof source and tracker published through the validated source-only mirror; publication independently fetched` |
| Current source validation | **passed_for_this_source_snapshot** |
| Current research run | `smx434dkv`: `solved`, 0 working, 8 accepted, 0 awaiting verdict |
| Unowned workflow edit | **Excluded from every staging list and mirror patch.** |

## Source-result ledger

**20 FULL · 47 PARTIAL · 8 NOT FORMALIZED**, of 75 numbered items.
These are deliberately not percentages of completion. FULL entries include printed conditional claims whose intended canonical-model inputs may still be missing.

The item-by-item ledger is [CRITICAL_LRP_COVERAGE.md](CRITICAL_LRP_COVERAGE.md). The independent supporting checks are recorded in [CRITICAL_LRP_FIDELITY_AUDIT.md](CRITICAL_LRP_FIDELITY_AUDIT.md).

## Build and proof checks

* Import closure: exit **0**; ok: all 1667 modules of PercLib are in the import closure of PercLib.lean.
* Latest build log reports success: **True**.
* Latest axiom summary: `Production declarations: 28403 ; Nonstandard axioms: 0 ; Missing target declarations: [] ; LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_sum_nextWeight: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_budget_eq_tsum_revSet: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_replay_klStream_le_clusterTail: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_tsum_nextWeight: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_sum_range_nextWeight: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_replay_klStream_le_clusterTail_le: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_replay_klStream_le_clusterTail_iSup: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.ClusterReplay.RevealmentCharge.Budget.revealment_budget_template_pointwise: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.ClusterReplay.RevealmentCharge.IncidentSum.weightAtE_eq_tsum_mk: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.ClusterReplay.RevealmentCharge.IncidentSum.Model.kernel_self_eq_zero: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.ClusterReplay.AdaptiveSequence.StreamKL.klStream_le_budget_of_nonneg: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Orchestration.SourceModelData.kernel_clusterTail_nonneg: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Orchestration.Witness.NNComparison.witness_A_pos: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.ClusterReplay.AdaptiveSequence.StreamKL.sum_cap_clusterTail_eq_sum_range: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.ClusterReplay.AdaptiveSequence.StreamKL.summable_stepKL: ['Classical.choice', 'Quot.sound', 'propext'] ; SourceRevenue.revenue_bound_fails_longRange: ['Classical.choice', 'Quot.sound', 'propext'] ; SourceRevenue.MatchModel.weightAtE_matchJ: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Orchestration.SourceModelData.exists_incidentTotal_pos: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.ClusterReveal.BorelCompute.replayTree_borelComputes: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.ClusterReplay.AdaptiveSequence.StreamKLLimit.klDiv_streamLaw_le_iSup: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.KLBern.abs_sub_le_of_klDiv_le: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.AdaptivePlan.finite_depth_event_comparison: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.ClusterReplay.AdaptiveSequence.StreamKL.klDiv_streamLaw_le_revealedWeight: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.SourceComparison.source_event_comparison: ['Classical.choice', 'Quot.sound', 'propext'] ; SourceNormTransport.longRangeMeasure_div: ['Classical.choice', 'Quot.sound', 'propext'] ; LRP.ClusterTailNorm.theorem13_tail_comparison_at_source: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.NearCritical.susceptibility_bound_of_derivative_lower_bound: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.I510Degenerate.exists_ray_pairwise_distinct_counterexample: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Analysis.I32.proposition_I_3_1_nat_of_restoration_lrKernel: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Correlation.Gladkov.three_point_sq_le_of_dfs_route_bounds: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.I214.exists_sum_tau_lower_of_i214_lower: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Orchestration.SourceModelData.twoIntensityTailComparisonFinite_at_source: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.ExcursionMass.diracMassCarrierLaw_sigmaFinite: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Orchestration.SourceModelData.exists_criticalVolumeTail_at_source: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Orchestration.M8.radial_moment_expectation_lower: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.LevyAnalysis.expGaussianMixture_exists_density: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Orchestration.SourceModelData.lawSusceptibility_ne_top_of_mul_rowMass_lt_one: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Orchestration.I511.exists_radialNear_le_ofReal_case2: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.TreeExpansion.HubK2SixCounterexample.sixCoverOne_false256: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Correlation.Gladkov.Triangle.three_point_sq_le_of_triangle_route_bounds: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.ExcursionMass.diracMassCarrierLaw_laplace_exponent: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Orchestration.SourceModelData.tendsto_lawSusceptibility_toReal_real_nhdsLT_atTop: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.GladkovAmalgam.prodBernoulli_twoEdge_hk: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.GladkovAmalgam.prodBernoulli_queryAt_inter_pair: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.GladkovAmalgam.prodBernoulli_mem_treeSet_inter_pair: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.GladkovAmalgam.prodBernoulli_twoEdge_vdbk: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.GladkovAmalgam.prodBernoulli_twoEdge_vdbk_exact_example_eq_product: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.GladkovAmalgam.prodBernoulli_branchList_hk: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.PowerLawTriangle.cutMass_ODE_at_of_flux: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.PowerLawTriangle.cutMass_flux_triangle_bounds: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.PowerLawTriangle.sourceModelWitness_triangle_differential_bounds: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Orchestration.I511.exists_case2_radial_moment_expectation_lower_of_eventual: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Orchestration.I511.exists_case3_radial_moment_expectation_lower_of_eventual: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Correlation.Gladkov.DFSFive.three_point_sq_le: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.SixPoint.MixedSixth.cert_of_walks: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.SixPoint.MixedSixth.residualSecondSlot_tsum_root_chain: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.SixPoint.MixedSixth.residualSecondEventK_tsum_le: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.PowerLawI42.sourceModelWitness_first_moment_asymptotic_of_sharpness_triangle: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.PowerLawI42.sourceModelWitness_cutMassReal_ac_tail: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.I213Case2.spatialTwoPointAverage_of_caseTwo: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.RandomBoxExit.twoPointFunction_average_translatedBox1_le_critical: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.SixPoint.MixedSixth.secondSpineEventK_tsum_le: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Correlation.Gladkov.three_point_sq_le_of_finite_exhaustion: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Correlation.Gladkov.gladkovInput_of_finite_exhaustion: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.valid_dfs: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.fresh_dfs: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.measure_two_routeAt: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.measure_threePoint_two_routeAt: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.GladkovAmalgam.FiniteTree.prodBernoulli_finiteTree_hk: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.BoundedSharpness.exists_strictly_subcritical_bounded_intensity_infinite_mean: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Orchestration.I511SmallRadius.sourceModelWitness_no_uniform_case2_radial_lower_bound: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Orchestration.I511SmallRadius.sourceModelWitness_no_uniform_case3_radial_lower_bound: ['Classical.choice', 'Quot.sound', 'propext'] ; PercLib.CriticalLRP.Orchestration.I511SmallRadius.sourceModelWitness_radial_moment_expectation_pos_of_two_lt: ['Classical.choice', 'Quot.sound', 'propext'] ; sorryAx: 0`.
* Latest Python summary: `Ran 71 tests in 51.303s`.
* These log lines are historical unless `matches_current_source` is true in the JSON.
* The old source-only cold build timed out after one hour; it is **not** a passing verification and is not being retried unchanged.

## Next genuine inputs

- Connect the general finite DFS and finite four-way decision-tree interfaces, then prove the source complement-S vdBK and route estimates needed for finite Gladkov; the established window limit only consumes complete finite-domain GladkovInputs.
- Prove the arbitrary-dimensional random-box geometry and subsequent critical two-point induction rather than extrapolating from Fin 1.
- Complete further genuine labelled-tree/BK shapes and exact evaluations in I.4.16 without reviving collapsed covers or identifying 840 constructive shapes with 945 terms.
- Resolve the literal small-radius normalization obstruction without discarding the source cutoff or assuming positivity; preserve all HD+ premises and the proved eventual bounds.
- Canonical translation-invariant subcritical first-moment sharpness; the new bounded-intensity example has unbounded rows and is not a lattice result.
- Canonical high-dimensional critical two-point inputs, superprocess/excursion/weak-limit constructions, and the remaining statement-by-statement proof obligations. The counts are not completion percentages.

## Research activity

Previous run `smx3yuze3`: 8 accepted reports, solved. Its older delayed wake notices carry no new pending submission.

Current participant directions (not accepted results):

- One-dimensional random-box exit geometry
- Second-spine mixed-sixth BK realization and evaluation
- Finite-to-infinite Gladkov induced-window passage
- General finite-host ordered DFS
- General finite four-way decision-tree HK
- Bounded-intensity strict-threshold sharpness obstruction
- Literal small-radius cutoff normalization obstruction
- Normalized canonical first-moment asymptotic (reviewed in the preceding cycle)

Only a reviewed, independently rebuilt and integrated submission counts as a result.
A swarm remaining within its own time/step budget is not a weekly-quota signal.
Quota status: No weekly quota meter is exposed by the available session tools. Do not interpret a swarm's fixed run limits as the weekly quota.

## Delivery and maintenance

The validated publication snapshot is GitHub commit 2f30b0cf29e0f2fc1c677394ace3bd2ca33870b3 on critical-lrp-1-formalization, fetched successfully and independently verified against the raw statement tracker. Proof-source revision b11ca7b33b9ca3bcf72e4dcec12d8b5ed5b7ca2b and mirror validation revision 4f0c07ef10b97a87644e8af80604a7fd8bc32867 share source digest 20581fa8adc3ff031251adc3be3034685ed4a7155d28f6d4f49b470bdbca36e8. Subsequent generated-publication metadata may have a descendant commit; verify the actual fetched tip separately. No workflow artifact or GitHub CI claim is included.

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
