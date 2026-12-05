# I.5.18 conditional finite-error assembly — swarm smx9str8d/m4

## Ledger recommendation

**Recommend conditional FULL only at the explicit restored-Russo/residual scope below; retain PARTIAL for an unconditional or canonical-model reading.** This packet proves the actual `Lemma_I_5_18_statement`, for arbitrary `p` and a fixed nonzero direction, from separately named restoration hypotheses. It is not a relabelled target: the new proof performs the finite trinomial coefficient/error assembly and proves the exact source-denominator positivity needed for that assembly. The strict-Case-1 adapter additionally consumes the production I.4.2 and arbitrary-order I.5.9 packages to obtain critical regularity and the normalized residual limit from a source-window comparison.

No theorem here proves the ordinary canonical-model hypotheses, the restored I.5.21 bracket, the deferred-regime error estimates, or any lower-moment asymptotic. Conditional FULL therefore does **not** mean unconditional FULL.

## Exact target and normalization

The general export is

`ConditionalAssembly.lemma_I_5_18_of_restoredRusso`.

Its conclusion is literally `Lemma_I_5_18_statement M p u`: after `1 ≤ p`, `HDplus M`, and `u ≠ 0`,

`deriv (fun s => higherMoment M p s u) r / higherODERhs M p r u → 1`.

The denominator is decomposed into

* `mainTerm = (2α/r) higherMoment M p r u`;
* `trinomialTerm M p a b r u`, with `βc r^(-α-1)`, the exact `triCoeff p a b (p-a-b)`, both directional moments, `r^(2(p-a-b))`, and `sourceBallPow`;
* the same two exclusions `a = p` and `b = p` as production `higherTrinomialSum`.

`higherODERhs_eq_components` proves that these are exactly the components of the existing source definition. All four literals of `HDplus M` remain in the target. The proof does not enlarge the fourth regime and does not confuse the deferred Cases 2/3 analysis with strict Case 1.

## What is newly compiled

1. **Finite coefficient assembly.** `tendsto_ratio_one_of_finite_restoration` handles one main coefficient error and a separate error at every nested trinomial index. Every source component is nonnegative and bounded by their sum, so the absolute relative error is bounded by the finite sum of absolute coefficient errors plus the absolute normalized residual. All the latter tend to zero, hence the restored sum has ratio one. There is no interchange of an infinite sum and limit.
2. **Source algebra and positivity.** `higherODERhs_eq_components`, `trinomialTerm_nonneg`, and `higherODERhs_pos` preserve the trinomial normalization and use the surviving `(0,0,p)` term and strict source-ball positivity for `u ≠ 0`.
3. **Actual strict-Case-1 windows.** `windowProfile` sums both genuine infinite-cutoff mixed spatial and volume ratios at every order `q ≤ p`. `tendsto_windowProfile_caseOne` applies the existing `tendsto_higherMixedSpatialRatio_of_caseOne` and `tendsto_higherVolumeWindowRatio_of_caseOne` to every index in this fixed finite family.
4. **Residual adapter.** `tendsto_residual_div_higherODERhs_caseOne` turns an eventual bound `|residual/higherODERhs| ≤ C * windowProfile` into `residual/higherODERhs → 0`. The comparison is not inferred merely from probability tightness or from the individual window limits.
5. **Target capstones.** The general theorem performs the complete final limit proof. `lemma_I_5_18_caseOne_of_restoredRusso` also derives `βc > 0` and eventual first-moment finiteness from `d > 3α`, `SubcriticalFiniteMean`, and uncut critical-mean divergence, and uses the preceding adapter.

Constants, errors, and the residual may depend on `M,p,u`. The argument requires no uniformity in `p`, exactly as in the source. No I.5.27 analogue, I.5.14 lower-moment estimate, critical-volume-tail premise, unsafe family substitution, or totalized-ENNReal cancellation is used.

## Every remaining input (not proved or instantiated here)

### General all-regime capstone

The caller must provide these theorem arguments:

* `hβ : 0 < (M.betaCrit : ℝ)` and eventual `h1 : M.cutMoment 1 r ≠ ⊤` (ordinary critical regularity inputs, separately supplied in the strict-Case-1 adapter).
* `hRusso`: eventually the ordinary `deriv` of the actual directional moment equals `βc |deriv M.K r| * raw r`. To instantiate the source, `raw` must be the genuine arbitrary-order restored I.5.21 bracket, including oriented mass transport, the exclusion indicator, the two excluded even terms, and the signed odd remainder. The packet deliberately leaves that percolation identity open.
* `hRestored`: the exact finite expansion of that scaled bracket into `mainTerm * (1+e0)` and every `trinomialTerm * (1+e a b)`, plus `residual`. This records the restoration/covariance comparison and kernel/volume/weighted-ball coefficient normalization; it is not asserted as a completed Riemann or mass-transport proof.
* `he0` and every `he a b`: those coefficient errors tend to zero. The existing weighted lattice-ball Riemann asymptotic can be used in a later instantiation, but this packet does not claim to have built that instantiation.
* `hResidual : residual / higherODERhs → 0`. This is only the normalized restoration error, not the derivative/target ratio. In the equality-critical Hydro boundary and deferred Cases 2/3 it still requires their genuine distinct-window/four-point and spatial-convolution inputs. Strict Case 1 has the separate adapter below.

These premises are each preceding proof steps, not the final ratio-one ODE. In particular, no premise contains `deriv (...) / higherODERhs → 1` or an equivalent normalized estimate for the derivative.

### Strict-Case-1 capstone

The remaining percolation/analytic arguments are `h3α`, `hsub`, `htop`, `hRusso`, `hRestored`, `he0`, `he`, and the explicitly named residual comparison

`|residual / higherODERhs| ≤ C * windowProfile` eventually.

Only this last comparison and the Russo/coefficient interfaces remain; the window-profile limit and critical regularity are proved inside the module. The inequality-critical `d = 3α` Hydro boundary is not covered by this adapter.

### Scope not claimed

There is no zero-direction ratio statement (`u = 0` remains excluded, as in the existing target), no proof of I.5.21 itself, no unconditional discharge of any named premise, no canonical superprocess construction, and no promotion of I.5.14/I.5.27/I.5.28/I.5.29.

## Files and validation

* `I518M4/Defs.lean`: definitions of source components and mixed-window profile.
* `I518M4/Core.lean`: finite error proof, exact component identity, positivity, and strict-Case-1 profile limit.
* `I518M4/Main.lean`: general and strict-Case-1 target assemblies and residual adapter.
* `I518M4/Audit.lean`: eight principal axiom audits.
* `build.sh`: focused, import-matched rebuild; `logs/rebuild.log`: exact successful end-to-end run.

Run `bash build.sh` from this directory, optionally setting `CRITICAL_LRP_PRODUCTION`. The run used production Lean 4.35.0 and, for every module,

```
lake env lean -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true <file>
```

(the script invokes the same `lean` flags inside `lake env`, with own `-R` and import-matched `.olean`/`.ilean` outputs). All four modules passed. `logs/rebuild.log` records every axiom report; each is exactly `propext`, `Classical.choice`, and `Quot.sound`. No package-wide build was run and no production file was changed. `logs/source-sha256.txt` records the final Lean source hashes.
