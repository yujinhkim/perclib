# Critical long-range percolation I — progress dashboard

> **THE PAPER IS NOT COMPLETELY FORMALIZED.** This dashboard separates proof checks, source coverage, model inputs and publication. Do not infer completion from an import-closure count or a clean axiom report.

Generated: `2026-11-30T23:26:11.554744+00:00`. Schema: `1`. Source digest: `3efa4e49dcbd825dafd69f0eb2df4147e3c4be2647026a5839886dafd9e87e18`.

## Current snapshot

| Item | Current value |
|---|---|
| Production branch | `critical-lrp-1-formalization` |
| Committed production revision | `babc8bb1f27a4522a7865d5a2c5f4f7153bd3d9b` |
| Local source-only mirror | `babc8bb1f27a4522a7865d5a2c5f4f7153bd3d9b` |
| Fetched GitHub mirror tip | `2dfe7bbc897a4d102079d14afb5b8cf82a221ba2` (reflected remote, fetched through the connected repository) |
| Current integration batch | `committed locally at 152980b132fea1c2aff5b6236703dd8e04ed8797; mirror update pending` |
| Current source validation | **passed_for_this_source_snapshot** |
| Current research run | `smx3u4abc`: `solved`, 0 working, 8 accepted, 0 awaiting verdict |
| Unowned workflow edit | **Excluded from every staging list and mirror patch.** |

## Source-result ledger

**20 FULL · 43 PARTIAL · 12 NOT FORMALIZED**, of 75 numbered items.
These are deliberately not percentages of completion. FULL entries include printed conditional claims whose intended canonical-model inputs may still be missing.

The item-by-item ledger is [CRITICAL_LRP_COVERAGE.md](CRITICAL_LRP_COVERAGE.md). The independent supporting checks are recorded in [CRITICAL_LRP_FIDELITY_AUDIT.md](CRITICAL_LRP_FIDELITY_AUDIT.md).

## Build and proof checks

* Import closure: exit **0**; ok: all 1631 modules of PercLib are in the import closure of PercLib.lean.
* Latest build log reports success: **True**.
* Latest axiom summary: `Source-only declarations: 27400 ; Nonstandard axioms: 0 ; sorryAx: 0`.
* Latest Python summary: `Ran 70 tests in 47.577s`.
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

Previous run `smx3cyraz`: 3 accepted reports, solved. Its older delayed wake notices carry no new pending submission.

Current participant directions (not accepted results):


Only a reviewed, independently rebuilt and integrated submission counts as a result.
A swarm remaining within its own time/step budget is not a weekly-quota signal.
Quota status: No weekly quota meter is exposed by the available session tools. Do not interpret a swarm's fixed run limits as the weekly quota.

## Delivery and maintenance

The 75-statement HTML page is published on the source-only branch critical-lrp-1-formalization at babc8bb1f27a4522a7865d5a2c5f4f7153bd3d9b, independently fetched at the same hash. Subsequent proof inputs are being reviewed/validated locally before the next mirror update. Production GitHub publication via the workflow-containing branch was rejected; publication uses the established source-only route with no .github material.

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
