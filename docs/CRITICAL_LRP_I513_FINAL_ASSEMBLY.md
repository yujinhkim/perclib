# I.5.13 final conditional/corrected assembly

## Recommendation

**FULL only at the explicitly corrected, conditional multiplicative-log-error / compact-tail-a.e.-derivative scope stated below.** This is not an unconditional canonical-model instantiation and does not prove the literal printed additive squared-logarithm estimate. If the ledger's `PARTIAL` caveat denotes that stronger literal estimate, retain that caveat verbatim; the surviving obstacle is stated in the final section.

## Source fidelity and normalization correction

I read PDF pp. 66--67 and the current production source. The PDF statement has

```
(2α/r) F_u(r) + (α²/βc) r ∫_B〈y,u〉²dy .
```

The displayed `r` in the second term is a normalization misprint. If `Q_u=∫_B〈y,u〉²dy`, the actual raw terms and normalizations give

```
βc |J'| (2 |B_r| χ) = (2α/r)(1-E0)(1+H),
βc |J'| χ² Σ_{y∈B_r}〈y,u〉²
  = (α²/βc) r^(α+1) Q_u (1+δ)(1+H)²(1+η_u).
```

Production uses the exact identities `1-E0 = |J'| |B_r| r^(α+1)` and `χ/((α/βc)r^α) = 1+H`; the complete compiled coefficient derivations are `first_rawCoefficient_factorization` and `second_rawCoefficient_factorization`, with the kernel and lattice-Riemann factorizations included in the latter. Thus the corrected second leading term is

```
D_u(r) = (α²/βc) r^(α+1) Q_u,
L_u(r) = (2α/r) F_u(r) + D_u(r).
```

This is independently confirmed by PDF p.67: summing over an orthonormal basis produces `(1/r)(α²/βc) r^(2+α) ∫_B‖y‖²dy`, whose directional counterpart is exactly `r^(α+1)`. Production's `sourceLeading` already has this corrected power; this packet does not reintroduce the printed power.

## What is proved

Let `E1=firstCoefficientError M` and `E2=secondCoefficientError M u`. For every nonzero `u`, the theorem `exists_i513_multiplicative_logError_of_ne_zero` returns `K≥0`, proves

```
ε_u(r) := |E1(r)| + |E2(r)| + K (log r)^(-2)
```

is an `Analysis.IsLogErrorFunction`, and proves eventually

```
|βc |J'| fourTermBracket - L_u| ≤ ε_u L_u.
```

The theorem `exists_compact_tail_ae_hasDerivAt_i513_multiplicative_of_ne_zero` gives one positive tail threshold and the same explicit logarithmic error on arbitrary compact positive tail windows, with arbitrary finite vertex/edge exhaustions and arbitrary right majorization. At almost every point it supplies the genuine normalized four-term `HasDerivAt` coefficient and the bound

```
|deriv F_u - L_u| ≤ ε_u L_u.
```

`exists_i513_multiplicative_logError` and `exists_compact_tail_ae_hasDerivAt_i513_multiplicative` extend both results to every `u`. The zero direction is proved directly: `F_0`, `Q_0`, `L_0`, and the `‖u‖²`-weighted source error all vanish, so its relative error is zero. No degenerate Riemann denominator and no directional lower comparison at zero are used.

The non-vacuous mechanism is the accepted `I57Uniform.exists_hd_sourceLeading_log_bound`, itself assembled from `I513.LogErrorCorrection`, `I513.CoefficientAssembly`, and the static `DirectionalGyrationLower`. The new compact-window proof combines its eventual explicit bound with the genuine derivative/remainder window theorem `LogErrorCorrection.exists_compact_tail_ae_hasDerivAt_multiplicativeLeading`; it does not merely rename a scale statement or totalized derivative.

## All additional premises and scope

For arbitrary normalized `SourceModelData M`, all capstones expose:

* `hreg : M.Case2HD ∨ M.Case3HD`;
* `hsub : M.SubcriticalFiniteMean`;
* `htop : M.uncutMean M.betaCrit = ⊤`;
* for nonzero directions, `DirectionalGyrationLower M u` (or the pointwise family of these inputs in the all-direction wrapper). By definition this is only `∃c>0, ∀ᶠr, c G(r) ≤ F_u(r)`, the eventual static comparison in the source display. The constant may depend on the fixed model and direction; no uniformity in direction is asserted.

The compact capstones additionally accept arbitrary monotone exhaustive vertex and edge families. They assert positive-tail almost-everywhere differentiability only, not two-sided differentiation at every attained cutoff corner. No canonical model satisfying `hLower`, `hsub`, and `htop` is constructed here.

## What remains unproved (do not erase this caveat)

This packet does **not** claim

```
E1 = O((log r)^(-2)),
r^(2-α) E2 = O((log r)^(-2)).
```

Those are exactly the inputs needed by the earlier stronger additive, radial-gyration-error route. The phase factor `r^(2-α)` is not dropped when `α<2`; it remains explicit in the existing `CoefficientAssembly`/`LogRate` theorems. The new multiplicative form instead charges `E2` to its own nonnegative summand `D_u`, so it does not need that stronger radial-gyration absorption and does not silently assert its rate.

The five-arm remainder alone is absorbed at squared-log scale using `DirectionalGyrationLower`. Both normalization defects remain visible as logarithmic errors. Consequently the source's literal displayed additive remainder and its suggested coefficient-rate inference are still unsupported. The retained `exists_logError_factors_with_slow_coefficient_products` obstruction and all earlier counterexamples/corrections remain applicable. For the literal additive reading, the remaining task is genuine percolation-level control of the coefficient products (or another noncircular proof), not more assembly.

## Files, integration mapping, and validation

Sources:

* `I513Final/Main.lean` — theorems only, no new global definition or input structure.
* `I513Final/Audit.lean` — five `#print axioms` reports.
* `build.sh` — focused rebuild against read-only current production.

The production mathematical target path is `PercLib/CriticalLRP/Analysis/GyrationMoments/I513/FinalAssembly/{Main,Audit}.lean`. The out-of-tree audit imports `I513Final.Main` to avoid Lean's same-package artifact shadowing; after placing the packet at that production path, change only this audit import to `PercLib.CriticalLRP.Analysis.GyrationMoments.I513.FinalAssembly.Main`. The theorem namespace already is `PercLib.CriticalLRP.Orchestration.I513.FinalAssembly`.

Run `bash build.sh`. It uses the required strict flags, own `-R`, import-matched own artifacts, and no package-wide build. `logs/build.log` is the exact final successful run; `logs/Main.log` and `logs/Audit.log` are the corresponding focused outputs. The run succeeded under Lean 4.35.0 with no warnings. All five principal exports (`isLogErrorFunction_zero`, both eventual assemblies, and both compact derivative assemblies) depend only on `propext`, `Classical.choice`, and `Quot.sound`. There is no `sorry`, `admit`, `native_decide`, custom axiom, target-shaped wrapper hypothesis, toolchain change, or production write.
