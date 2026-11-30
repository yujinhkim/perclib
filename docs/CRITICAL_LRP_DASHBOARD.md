# Critical long-range percolation I — progress dashboard

> **THE PAPER IS NOT COMPLETELY FORMALIZED.** This dashboard separates proof checks, source coverage, model inputs and publication. Do not infer completion from an import-closure count or a clean axiom report.

Generated: `2026-11-30T22:34:07.205010+00:00`. Schema: `1`. Source digest: `b4b686eef090d337f015f1c6dd387fab6244a95e3480fd6290a1254fc266c02a`.

## Current snapshot

| Item | Current value |
|---|---|
| Production branch | `work/yujinhkim-critical-lrp-orchestration` |
| Committed production revision | `4e13b88363d3e7a1c9bbe36ca56c068c8340aa9d` |
| Local source-only mirror | `2dfe7bbc897a4d102079d14afb5b8cf82a221ba2` |
| Fetched GitHub mirror tip | `2dfe7bbc897a4d102079d14afb5b8cf82a221ba2` (reflected remote, fetched through the connected repository) |
| Current integration batch | `committed locally at 4e13b88363d3e7a1c9bbe36ca56c068c8340aa9d` |
| Current source validation | **passed_for_this_source_snapshot** |
| Current research run | `smx3u4abc`: `running`, 3 working, 0 accepted, 5 awaiting verdict |
| Unowned workflow edit | **Excluded from every staging list and mirror patch.** |

## Source-result ledger

**20 FULL · 43 PARTIAL · 12 NOT FORMALIZED**, of 75 numbered items.
These are deliberately not percentages of completion. FULL entries include printed conditional claims whose intended canonical-model inputs may still be missing.

The item-by-item ledger is [CRITICAL_LRP_COVERAGE.md](CRITICAL_LRP_COVERAGE.md). The independent supporting checks are recorded in [CRITICAL_LRP_FIDELITY_AUDIT.md](CRITICAL_LRP_FIDELITY_AUDIT.md).

## Build and proof checks

* Import closure: exit **0**; ok: all 1623 modules of PercLib are in the import closure of PercLib.lean.
* Latest build log reports success: **True**.
* Latest axiom summary: `Production declarations: 27303 ; Nonstandard axioms: 0 ; sorryAx: 0`.
* Latest Python summary: `Ran 70 tests in 41.948s ; OK`.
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

- Near-critical finite susceptibility
- I.2.7 Gladkov inequality
- Mixed-moment and spatial estimates
- Canonical critical two-point estimates
- Superprocess and excursion foundations
- Near-critical comparison adapter

Only a reviewed, independently rebuilt and integrated submission counts as a result.
A swarm remaining within its own time/step budget is not a weekly-quota signal.
Quota status: No weekly quota meter is exposed by the available session tools. Do not interpret a swarm's fixed run limits as the weekly quota.

## Delivery and maintenance

Production comparison commit 4e13b88363d3e7a1c9bbe36ca56c068c8340aa9d is local. Fetching that branch repeatedly reports branch_not_found; the subsequent ordinary, non-force push timed out without confirmation. The connection lists the commit on a branch but its tracking ref remains older, so GitHub delivery is UNVERIFIED. The older source-only mirror is not the latest checkpoint. No PR, main merge, force push or history rewrite was performed.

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
