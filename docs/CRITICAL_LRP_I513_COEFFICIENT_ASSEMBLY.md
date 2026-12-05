# I.5.13 explicit coefficient replacement and a.e. source error

Production checkout: `.scratch/critical-lrp-orchestration`, base
`02feb43807cc159ad3ae2fb37bae8b8dfab7a480`, Lean `4.35.0`.
All files in this packet are confined to `.ultramath/smx7gofj5/m1`.

## Reviewed production integration

The coordinator accepted `.ultramath/smx7gofj5/m1` after semantic review and
an independent strict rebuild at base
`02feb43807cc159ad3ae2fb37bae8b8dfab7a480`. Production now contains
`Analysis/GyrationMoments/I513/CoefficientAssembly/{Basic,Main,Audit}.lean`,
imported from `PercLib/CriticalLRP.lean`. The namespace below is the production
namespace; local `Basic`/`Main` imports have been replaced by these durable
module paths. All **18** principal axiom reports use only `propext`,
`Classical.choice` and `Quot.sound`; no forbidden proof construct was found.
The independent source and migrated focused logs are
`.scratch/ongoing-validation/i513-coefficient-assembly-review-focused-build.log`
and `.scratch/ongoing-validation/i513-coefficient-assembly-production-focused-build.log`.
No printed log-squared ODE or FULL promotion follows. An initial strict
migration audit additionally required a module docstring in `Audit.lean`; that
was added, and the rerun succeeded. The previous failed audit log is retained
at `.scratch/ongoing-validation/i513-coefficient-assembly-production-focused-build.log.previous`.
The subsequent full parent `lake build --wfail PercLib` and import closure
passed for 2,047 modules, recorded in
`.scratch/ongoing-validation/i513-coefficient-assembly-parent-build.log`.

## Achieved scope — PARTIAL, not the printed log-squared rate

`Basic.lean` defines the literal four-term bracket, raw and source leading sums,
and three transparent errors:

* `firstCoefficientError` is `(1-E0)(1+H)-1`, where `E0 = PivotFlux.cutE0`
  and `H = M.p2H`;
* `secondCoefficientError` is `(1+δ)(1+H)^2(1+η)-1`, where `δ` is an actual
  representative of `M.exists_error` and `η = riemannRatioError` is the relative
  quadratic lattice-ball/Riemann error;
* `sourceError C D` is the sum of the five-arm and two coefficient channels.

The distinction between `E0` and `δ` is necessary: the first coefficient
contains the lattice-ball count and the second does not.

`Main.lean` proves, in the namespace
`PercLib.CriticalLRP.Orchestration.I513.CoefficientAssembly.SourceModelData`:

1. `displacementMoment_one_le_uNormSq_mul_gyrationMoment` proves
   `F_u ≤ ofReal ‖u‖₂² G` directly in `ℝ≥0∞`, before any real conversion.
   `displacementMoment_one_toReal_le` is the finite-real consequence.
   `exists_sourceBallMoment_le` proves `∫_B〈y,u〉²dy ≤ C ‖u‖₂²` from
   Cauchy–Schwarz, compactness, and the normalized source-ball volume.

2. `first_rawCoefficient_factorization` and
   `second_rawCoefficient_factorization` prove the exact identities
   ```text
   βc |K'| (2 B χ) = (2α/r) (1+E1),
   βc |K'| (χ² Q) = ((α²/βc) r^(α+1) I_u) (1+E2).
   ```
   The second is conditional on `u ≠ 0`, with the nonzero Riemann denominator
   made explicit.  `exists_riemannRatioError_bound` proves the actual
   polynomial rate `|η_r| ≤ C/r`; it is not inferred from `η_r → 0`.

3. `abs_firstCoefficient_replacement_le` bounds the first replacement by
   ```text
   (2α/r) (‖u‖₂² G) |E1|.
   ```
   `abs_secondCoefficient_replacement_le` bounds the second by
   ```text
   D (‖u‖₂² (G r^(1-α))) |E2|
   = D ‖u‖₂² G (r⁻¹ r^(2-α)) |E2|.
   ```
   The proof uses the completed I.5.11 lower bound `G ≥ b r^(2α)`.
   It deliberately retains `r^(2-α)` instead of assuming `2 ≤ α`.

4. `exists_coefficient_replacement_bound` combines both estimates under exactly
   `Case2HD ∨ Case3HD`, `SubcriticalFiniteMean`, and
   `uncutMean M.betaCrit = ⊤`, for `u ≠ 0`.
   `tendsto_firstCoefficientError`, `tendsto_riemannRatioError`, and
   `tendsto_secondCoefficientError` also prove the honest zero limits.
   These latter results assert no rate.

5. `exists_sourceLeading_explicit_error_of_ne_zero` composes these bounds with
   the integrated genuine five-arm remainder.  Writing `B` for the literal
   four-term bracket, `S` for the exact source leading sum, and `κ = βc |K'|`,
   it gives constants `C > 0`, `D ≥ 0` and the eventual bound
   ```text
   |κ B - S| ≤ C ‖u‖² G (r⁻¹(log r)⁻²)
      + (2α/r)(‖u‖²G)|E1| + D ‖u‖²(G r^(1-α))|E2|.
   ```
   `exists_sourceLeading_explicit_error` extends this to arbitrary `u`.
   The `u = 0` branch separately proves that the raw and source leading sums
   vanish; no degenerate nonzero-direction denominator is used.

6. `exists_compact_tail_ae_hasDerivAt_sourceError` transports the same bound
   through `I58FinalReview`.  For fixed monotone exhaustive vertex/edge data and
   fixed `u`, it supplies `R,C,D` such that on every allowed compact tail window,
   almost everywhere,
   ```text
   HasDerivAt F (κ * fourTermBracket) x
   ```
   and `|deriv F x - sourceLeading x| ≤ sourceError C D x`.
   This is a genuine a.e. derivative theorem on positive compact tail windows.
   It asserts neither every-radius differentiability nor attained-corner
   derivatives.  The existing AC/FTC package is consumed, not redefined.

## Exact remaining gap

This packet does **not** prove Lemma I.5.13 with the printed uniform error
`O(‖u‖² G / (r(log r)²))`, and does not assemble a final log-squared ODE.
Ratio convergence to `1` (equivalently `E1,E2 → 0`) does not supply any such
rate.  In the exact decomposition proved here, a sufficient additional input
for that printed conclusion is precisely the pair of eventual bounds

```text
E1 = O((log r)⁻²),       r^(2-α) E2 = O((log r)⁻²).
```

No weaker logarithmic-integrability statement is promoted to these bounds.
The second channel is not innocuous: `Case2HD` contains `6 < d` and the
power-law two-point bound, but no `2 ≤ α` hypothesis.  Consequently
`r^(2-α)` can grow.  Even the proved Riemann bound `|η| ≤ C/r`, when inserted
in this channel, leaves the factor `r^(1-α)` rather than an automatic
log-squared error.  The package reports this obstruction instead of inventing
a rate or claiming that the source theorem is false.

## Validation and dependency policy

Run `bash build.sh` from this directory, or inspect `final-build-output.txt`.
The script uses the production `lake env` only for focused checks with
`-DwarningAsError=true -DautoImplicit=false
-Dweak.linter.mathlibStandardSet=true`, a member-local module root, and
member-local `.olean` outputs.  It performs no package-wide build.
`Audit.lean` prints axioms for every principal result; `audit-output.txt`
contains only `propext`, `Classical.choice`, and `Quot.sound`.

No `sorry`, `admit`, `native_decide`, custom axiom, replacement cutoff, direct
resolvent model, attained-radius corner derivative, or renamed theorem used as
an input premise is present.  Production, siblings, dependencies, and history
were read only.
