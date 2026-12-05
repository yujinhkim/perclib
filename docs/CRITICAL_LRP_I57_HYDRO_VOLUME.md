# Lemma I.5.7, Hydro alternative: volume-window reduction

## Integration and scope

`smx7yr2o8/m1` was accepted after independent source review, strict compilation,
and an axiom audit. Production now contains
`Analysis/GyrationMoments/I57HydroVolume/{Main,ODE,Zero,Audit}.lean`, all four
registered in `PercLib/CriticalLRP.lean`. The five axiom reports contain only
`propext`, `Classical.choice`, and `Quot.sound`.

**This is a conditional reduction, not the completed Hydro alternative.**
The source ledger remains **43 FULL / 27 PARTIAL / 5 NOT FORMALIZED** and
I.5.7 remains PARTIAL. The explicit overall target is still **70 FULL**, i.e.
30 additional FULL results from the baseline of 40.

The paper's Case 2 in the local proof of I.5.7 is `d = 3α` with hydrodynamics
(I.1.14). Later discussion of Proposition I.5.3 calls the related hydrodynamic
argument Case 4. `HydroVolume` is deliberately not a numeric case namespace.
No `Case2HD` or `Case3HD` conclusion is claimed.

## Proved statements

### First remainder

`i57FirstVolumeWindowError_tendsto_zero_of_hydro` proves

$$r^2 E[|K|^2 |K\cap B_r|] / (r^{d+2}\chi(r)^2) \longrightarrow 0$$

from `SubcriticalFiniteMean`, a normalized first-moment limit, `d = 3α`,
and `Hydro M`. The `_of_sharpness` wrapper derives the first-moment limit from
`PropositionI42Source.caseTwo` under the visible uncut critical-mean divergence
assumption.

The majorant uses `LemmaI410Model.connMass_toReal_le`: the fourth ordinary tree
moment, Cauchy–Schwarz and universal tightness. It is proportional to
`χ^4 sqrt(M_r)`. This avoids invoking Proposition I.4.20 at the fourth moment;
that would feed the joint-moment decorrelation argument back into itself.
No logarithmic integrability or power-saving rate is inferred from Hydro.

### Coefficients and normalized derivative

`hydroODEError_tendsto_zero` discharges the first remainder and both
source-leading coefficient errors using generic `I513.CoefficientAssembly`
limits. Case-1 log-error/rate results are **not** used. The only remaining
asymptotic input is exactly

```lean
hG : Tendsto
  (I57Case1Mixed.Orchestration.SourceModelData.mixedSpatialRatio M u)
  atTop (𝓝 0)
```

This is the literal cutoff mixed remainder

$$E\!\left[|K||K\cap B_r|\sum_{x\in K}\langle x,u\rangle^2\right]
/(r^d\chi(r)\max\{F_u(r),r^2\chi(r)\}).$$

`exists_hydro_normalized_secondDisplacementMoment_ode` supplies the genuine
compact-tail almost-everywhere I.5.8 derivative and normalized source-leading
error bound **conditional on `hG`**. Arbitrary vertex/edge exhaustions,
right-bound majorization and compact-window inputs remain visible. The zero
direction is separately proved in `Zero.lean`, without `hG`.

`i57CaseOneODEError` is only the existing algebraic five-channel expression in
this use; no Case-1 convergence theorem is invoked.

## Remaining obligation

Direction B (`smx7yr2o8/m2`) was independently reviewed, accepted at partial
scope and integrated as `I57HydroMixed`. It proves the exact Cauchy/four-point
reduction, the three missing-weight families and the second-window-to-ratio
wrapper. Six partitions retaining an unrestricted weighted vertex and diagonal
tuples remain open; see `CRITICAL_LRP_I57_HYDRO_MIXED.md`. The completed partial
reduction above must not be quoted as the full mixed limit, a completed Hydro
case, whole I.5.7, or an I.5.2 promotion.

## Validation

Production base: `02feb43807cc159ad3ae2fb37bae8b8dfab7a480`;
Lean `4.35.0`. Independent staged compile log:
`.scratch/ongoing-validation/i57-hydro-review.log`.
Migrated strict focused compile and axiom log:
`.scratch/ongoing-validation/i57-hydro-integrated-focused.log`.
The focused invocation uses `-DwarningAsError=true -DautoImplicit=false
-Dweak.linter.mathlibStandardSet=true`; the staged path invokes the pinned
compiler directly with `LEAN_PATH` after `lake env` resolved its package paths.
The subsequent full `lake build --wfail PercLib` succeeded, and
`python3 scripts/check_import_closure.py PercLib --exclude-quarantined`
passed with **2,090 modules**; output:
`.scratch/ongoing-validation/i57-hydro-parent-build.log`. The four new modules
explains the increase by four, not the total number of package jobs.
