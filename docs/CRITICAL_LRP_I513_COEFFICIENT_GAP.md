# I.5.13 coefficient-normalization audit (Direction B)

## Reviewed production integration

The coordinator accepted `.ultramath/smx7gofj5/m2/CoefficientGap` after source
comparison and independent strict rebuild at base
`02feb43807cc159ad3ae2fb37bae8b8dfab7a480`. Production contains this packet
at `Analysis/GyrationMoments/I513/CoefficientGap/{Basic,Main,Audit}.lean`,
imported from `PercLib/CriticalLRP.lean`. All 11 audited declarations use only
`propext`, `Classical.choice` and `Quot.sound`; no forbidden proof construct
was found. The source and production logs are
`.scratch/ongoing-validation/i513-coefficient-gap-review-focused-build.log` and
`.scratch/ongoing-validation/i513-coefficient-gap-production-focused-build.log`.
The subsequent full parent build/import closure passed for 2,044 modules:
`.scratch/ongoing-validation/i513-coefficient-gap-parent-build.log`.
This is a conditional coefficient-error and source-semantics packet, **not**
an I.5.13 ODE or FULL promotion.

## Achieved scope

All results are proved in `Main.lean`, with no `sorry`, `admit`, `native_decide`, or new axioms.
There are no new definitions. The development does **not** assemble the I.5.13 derivative equation
or an ODE.

* `normalized_three_mul_sub_one` and `normalized_second_sub_one` give exact finite error formulas;
their absolute-value and `IsBigO` consequences treat every factor separately.
* `SourceModelData.kernel_ball_standardizationFactor` is the exact kernel/ball power identity.
* `SourceModelData.firstCoefficient_sub_source_normalized` proves
  `rawFirst − 2α/r = (2α/r) * ((1 + δ) N P − 1)`, where `N = |B_r|/r^d` and
  `P = χ_r / ((α/βc) r^α)`.
* `SourceModelData.secondCoefficient_sub_source_exact` proves the analogous exact formula for
  `rawSecond − sourceSecond`, with product `(1 + δ) P^2 R − 1` and the literal directional
  Riemann ratio `R`.
* `SourceModelData.exists_riemann_relative_error_bound` proves `|R − 1| ≤ C/r` eventually for
  `u ≠ 0`, using the actual `O(r^(d+1))` Riemann discrepancy. This is stronger than the previously
  available ratio-to-one statement.
* `inv_isBigO_log_rpow_neg_two` proves `r⁻¹ = O((log r)⁻²)`.
* `first/secondCoefficient_sub_source_isBigO` prove replacement at order `L` assuming
  `δ = O(L)`, `P − 1 = O(L)`, and `r⁻¹ = O(L)`. Ball-count and Riemann discrepancies, and all
  factor boundedness, are discharged internally. The `_log_sq_of_rates` corollaries specialize to
  `L = (log r)⁻²` and have only the kernel and first-moment rates as rate hypotheses.

The second coefficient theorem deliberately leaves absorption of its source-scale output by the
lower gyration moment separate. No lower-gyration or final-remainder claim is hidden in it.

## Exact remaining gap

Definition I.1.3 and `SourceModelData.exists_error` require only that `δ` be measurable,
`δ → 0`, and `∫ |δ(r)| dr/r < ∞`. Formally, `LogarithmicallyIntegrable δ` has an existential tail
`r₀ > 0` and integrability on `Ioi r₀`; `IsLogErrorFunction` adds only `Tendsto δ atTop (𝓝 0)`.
There is no uniform tail radius, modulus, or pointwise logarithmic-rate field. The kernel identity
itself holds for every `r > 0`.

`PivotFlux.tendsto_oneSubE0` uses only the limit part of this package, and the I.5.12 first-moment
interface proves ratio convergence. The full integral part would still give no bounded-log decay.
None of these statements gives an `O((log r)⁻²)` pointwise normalization error.

A generic scalar counterexample to the proposed inference (not a percolation counterexample) is

```
δ(r) = 1 / (log r * (log log r)^2),    r ≥ exp (exp 1).
```

Then `δ → 0` and `∫ δ(r) dr/r < ∞` by substitution (`∫ dt/(t (log t)^2)`), but
`δ(r)/(log r)⁻² = log r/(log log r)² → ∞`. Setting the other normalization factors to one gives
raw/source `= 1 + δ → 1`, while the coefficient replacement is not `O((log r)⁻²)`.

For the first coefficient, the exact unrelaxed defect is `(1 + δ) N P − 1`; multiplying by the
source term and using `F_u ≤ ‖u‖² G` still requires control of this product. Ratio convergence
alone is insufficient. A sufficient coefficient-closure route is to assume `δ = O((log r)⁻²)` (or a
matching effective-product rate) and prove `P − 1 = O((log r)⁻²)`. The former is an additional
rate beyond Definition I.1.3; the latter is not supplied by current production
ratio/log-integrability theorems.

There is a separate phase-scale obstruction to converting even square-log coefficient errors into
the final display using only I.5.11. The lower-gyration estimate makes the second replacement
bounded by `G r^(1−α) |E₂|`, i.e. `(G/r) r^(2−α) |E₂|`. `Case2HD` imposes `d > 6` but no
`2 ≤ α`, so this factor cannot silently be removed. Case 3 has `α = 2` and a logarithmically
stronger lower gyration bound. Later asymptotics of the actual gyration moment may permit other
absorptions, but using them to complete the printed I.5.13 proof requires a non-circular argument.
The conditional second coefficient theorem above therefore stops at its exact `sourceSecond * L`
scale and does not claim the final I.5.13 remainder.

The Case 2 polynomial and Case 3 square-log triangle bounds are stronger at the `cutE1` level.
Together with a square-log kernel defect, the first-moment Hardy-tail formula is expected to yield
the needed square-log `P − 1` rate. Existing production retains logarithmic integrability, not that
rate. Thus one should distinguish the genuinely absent kernel premise from a presently unproved
but mathematically plausible first-moment deduction. The conditional theorems above make that
separation explicit and avoid declaring either one necessary in the presence of possible
cancellations.

The printed I.5.13 proof controls the bracket/factorization errors but does not justify this
coefficient normalization at its displayed square-log accuracy under the stated kernel convention.
This is a proof/rate gap, **not** a demonstration that Hutchcroft's lemma is false and not an
erratum affecting the downstream need for mere logarithmic integrability without further analysis.

## Verification

Focused Lean 4.35.0 checks used the production `LEAN_PATH` and outputs only in this directory:

```
lean -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true -o CoefficientGap/Basic.olean CoefficientGap/Basic.lean
lean -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true -o CoefficientGap/Main.olean CoefficientGap/Main.lean
lean -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true CoefficientGap/Audit.lean
```

`Audit.lean` prints axioms for the main identities, the Riemann bound, and both conditional
squared-log coefficient bounds. No package-wide build is used.
