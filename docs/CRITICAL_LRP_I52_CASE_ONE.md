# Case 1 of Proposition I.5.2: directional, covariance and gyration limits

## Integration and source boundary

Reviewed packet `.ultramath/smx7w3hjd/m3/I52CaseOne` is integrated as
`Analysis/GyrationMoments/I52CaseOne/{Positivity,Regularity,Interface,ShortRange,
 LongRange,Critical,Assembly,Main,Audit}.lean`. The complete nine-module chain
was independently rebuilt under strict Lean 4.35 flags:
`.scratch/ongoing-validation/i52-case-one-review-focused-build.log`. All 17
principal exported results use standard foundational axioms only. Both modules
`Main.lean` and `Audit.lean` are registered in `PercLib/CriticalLRP.lean`, along
with their full supporting modules.

This is the complete **Case 1 (`d > 3α`) directional, covariance and gyration
statement with hsub/htop**, not Full Proposition I.5.2 at every HD+ alternative.
The main row remains PARTIAL, since Cases 2--4 remain open. The long-range
statement uses the source-compatible exponent for its limiting second spatial
radius, not the printed inconsistent `r^(2α)` display. The zero-direction case is
handled separately and the ordinary derivative is not silently lifted across
cutoff corners. No final mirror or later-regime schema is claimed.

## Status and completed scope
## Status and completed scope

This packet proves the **Case-1 (`d > 3α`) directional, covariance and gyration conclusions** of Proposition I.5.2 on arbitrary normalized `SourceModelData`, under exactly the visible phase inputs `SubcriticalFiniteMean` and `uncutMean β_c = ⊤`. It is not a FULL Proposition I.5.2 result: Cases 2--4 of HD+ are not addressed, so the numbered row remains PARTIAL. No other numbered row is promoted.

The public entry is [`I52CaseOne/Main.lean`](I52CaseOne/Main.lean). All arguments use the actual `M2.displacementMoment`, `M2.normalizedCutoffCovariance`, `M2.gyrationMoment`, and `M2.xi2sq`, not a replacement model.

* **A common corrected ODE interface.** `Regularity.lean` retains compact absolute continuity and glues the compact-tail capstone to one positive tail. `Interface.lean` produces a measurable displayed derivative `f'` and a measurable logarithmic error `δ` with `f' = (1 - δ) sourceLeading`, `f'/sourceLeading → 1`, tail AC, and a.e. genuine `HasDerivAt`. Off the good derivative set the displayed derivative is the leading term itself; almost everywhere it is the real derivative. No every-attained-radius differentiability is asserted. Where an older analytic theorem asks for positivity on the whole positive real line, a scalar constant-below-threshold extension is used; it is definitionally equal to `F_u` on the entire ODE tail and disappears from every conclusion. This is an analytic extension, not a replacement percolation model.
* **Actual open-edge positivity.** `Positivity.lean` proves eventual `F_u > 0` for every nonzero `u`, using a far integer coordinate multiple, eventual positivity of `|K'|`, the actual cutoff open-edge probability, and a positive two-point summand. It does not use future I.5.11 lower moments.
* **`α < 2`.** `ShortRange.lean` proves regular variation with index `max{2α,2+α} = 2+α`, the literal coefficient `F_u/r^(2+α) → (α²/β_c) I_u/(2-α)`, and `F_u/(r²χ) → α I_u/(2-α)`. Here `I_u = ∫_B ⟨y,u⟩²dy`.
* **`α = 2`.** `Critical.lean` proves regular variation with index 4, `F_u/(r⁴ log r) → (4/β_c) I_u`, and `F_u/(r² log r · χ) → 2 I_u`. The proof uses the positive power-normalized integrating-weight limit and logarithmic Cesàro convergence. It uses the actual log-error `δ`; it does not rely on the false unconstrained-`δ₂` reading of I.5.6.
* **`α > 2`.** `LongRange.lean` produces `A(u) > 0`, regular variation with index `2α`, `F_u/r^(2α) → A(u)`, and `F_u/(r^αχ) → A(u) β_c/α`. Its new a.e. subdominant-driver argument derives the negligible-driver conclusion, then logarithmic integrability gives the positive power limit; it is not an exact-ODE assumption.
* **Covariance and radius in all three phases.** `Assembly.lean` proves actual matrix convergence. In the short and critical phases the limit is `normalizedSourceBallMatrix`, with `PosDef` and `trace = 1`. In the long phase the directional limits are polarized into a matrix `S`, with actual matrix convergence, `S.PosDef` and `S.trace = 1`; the public capstone also exposes `F_u/(ξ₂²χ) → A(u)/B` using `gyrationMoment = ξ₂²χ`. It gives the radial power coefficient and regular variation of both `ξ₂²` and its real square root. Short-range and critical ξ indices are both 1; the long-range ξ index is `α/2`.

`caseOne_directional_regularlyVarying` unifies regular variation for every **nonzero** direction. `caseOne_zero_direction_asymptotics` separately proves that every displayed zero-direction asymptotic is zero, with no finiteness input. The identically zero function is not claimed to be regularly varying.

## Source differences and non-claims

1. Proposition I.5.2's regular-variation assertion must be read for `u ≠ 0`: the project's definition requires eventual nonvanishing, so it cannot include the identically zero zero-direction moment. The zero direction is handled explicitly, not silently discarded.
2. The printed `α > 2` statement has the known inconsistent `ξ₂² ∼ A r^(2α)` display. The compatible conclusions proved here are `F_u/(r^αχ) → A(u)β_c/α`, `ξ₂² ∼ (Bβ_c/α) r^α`, and `ξ₂` regularly varying with index `α/2`. The false printed exponent is not asserted.
3. The new I.5.7 input is corrected compact-tail AC/a.e. analysis. No attained-corner derivative theorem or global differentiability model is manufactured.
4. The general a.e. subdominant-driver theorem is only the needed analytic component, not a reclassification of I.5.5 or I.5.6. No I.5.7 Case 2--4, I.5.2 Case 2--4, I.5.11, or future superprocess statement is claimed.

## Verification and outputs

Production (read-only throughout) was used at `02feb43807cc159ad3ae2fb37bae8b8dfab7a480`, Lean 4.35.0. No package-wide build, pin, workflow, history, or production-file edit was made.

Run `./build.sh` from this directory. It performs an ordered focused rebuild with own root and outputs under `out-check/I52CaseOne/` using exactly:

```text
lake env lean -R <own> -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true \
  -o <own>/out-check/I52CaseOne/<Module>.olean <own>/I52CaseOne/<Module>.lean
```

`Audit.lean` prints axioms for the positivity, interface, all three directional regimes, zero direction, and all covariance/radius capstones. Every reported result used only `propext`, `Classical.choice`, and `Quot.sound`; there is no `sorry`, `admit`, `native_decide`, or custom axiom. A complete clean run succeeded and is captured in [`build.log`](build.log); compiled modules are in `out-check/I52CaseOne/`.

## Remaining gaps

Only the Case-1 packet above is complete. A FULL I.5.2 row still needs the independent HD+ alternatives, and I.5.7 remains partial for the same reason. The source's external criticality/sharpness framework is kept explicit through `SubcriticalFiniteMean` and critical-mean divergence; no automatic compiled witness is asserted.
