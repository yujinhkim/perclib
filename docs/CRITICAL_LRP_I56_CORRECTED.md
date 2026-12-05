# Hutchcroft Lemma I.5.6 — corrected source semantics

## Integration checkpoint

The coordinator accepted `.ultramath/smx7hw8ok/m1/I56Corrected` after
independent semantic review and strict focused compilation at base
`02feb43807cc159ad3ae2fb37bae8b8dfab7a480`. Production now contains
`Analysis/Lemma_I_5_6_Corrected/{Basic,Main,Audit}.lean`; these are imported
from the analysis barrel and `PercLib/CriticalLRP.lean`. The local member names
below refer to those production modules. All seven wrapper/driver axiom reports
use only `propext`, `Classical.choice` and `Quot.sound`. The independent rebuild
log is `.scratch/ongoing-validation/i56-corrected-review-focused-build.log`.
The production focused log
`.scratch/ongoing-validation/i56-corrected-production-focused-build.log` and
subsequent parent log
`.scratch/ongoing-validation/i56-corrected-parent-build.log` also passed;
the full import closure contains 2,050 modules.
This is checked **corrected-scope** mathematics. The literal ledger status is
still under the independent counterexample review; no FULL promotion is being
made from the wrapper alone.

## Outcome and ledger recommendation

The existing checked driver development is sufficient. This packet adds two small source-facing wrappers rather than reproving the ODE asymptotics:

- `lemma_I_5_6_corrected` retains the literal `f`, `h`, `δ₁`, `δ₂` ODE and proves both the divergent-integral branch and the integrable positive-power branch under the explicit repair `Measurable δ₂` and `δ₂ → 0`.
- `lemma_I_5_6_log_corrected` proves the `h(r) ∼ A r^a ⇒ f(r) ∼ A r^a log r` specialization. It derives `0 < A` from eventual positivity of `h` and `h r / (A r^a) → 1`, so positivity of `A` is not an avoidable extra premise.

**Historical recommendation (before the later erratum-qualified promotion):** the mathematics is **FULL for the explicitly documented corrected theorem**. At that stage, maintainers preferred to keep the printed-source ledger entry **PARTIAL**, with the missing second-error hypothesis recorded as a source erratum/source gap. The literal false statement was not to be advertised as a verbatim FULL export. If maintainers decided that the intended vanishing-error convention was part of the source text, an erratum-qualified promotion could be made; there was no remaining analytical gap in that reading.

**Current erratum-qualified completion:** the subsequently accepted
`Analysis/Lemma_I_5_6_Corrected/{SourceAssembly,SourceAudit}.lean` assembles
both source alternatives at a common radius and the logarithmic application,
without taking a replacement-driver or target asymptotic as input. The literal
statement and both counterexamples remain separately identified. Under the
explicit conditional/corrected-scope policy, this now supports FULL **for the
repaired statement only**, not the unrestricted printed version and not model
instantiation.

The [official arXiv abstract page](https://arxiv.org/abs/2508.18807) currently lists only v1 (submitted 26 August 2025), with no revised statement on that page. Thus this packet documents an inferred and mathematically necessary correction, not an externally published author erratum.

## Source audit

The supplied source is arXiv:2508.18807v1. In `paper-tex.txt`:

- L1640–1644 states `a > 0`, positive measurable regularly varying `h` of index `a`, positive differentiable `f`, the exact two-error ODE, and only the hypothesis that `δ₁` is a logarithmically integrable error function.
- L1646–1650 states both asymptotic branches and the logarithmic specialization.
- L1654 reduces to `δ₂ ≡ 0`, asserting only that `H = (1 - δ₂)h` has the same regular-variation index and logarithmic-integrability class as `h`.
- L1691 subsequently invokes I.5.6 “when the errors are logarithmically integrable”. That usage is consistent with, and stronger than, the proposed vanishing-`δ₂` repair, but it does not add the omitted hypothesis to the lemma itself.

The I.2.2 convention at L587–591 defines *logarithmically integrable error function*: measurability and local/improper logarithmic integrability, followed by convergence to zero. It does **not** define a bare “error function” or globally declare every symbol `δ₂` to tend to zero. Therefore the printed omission cannot be discharged by quoting that convention.

There are also independent exponent slips in supporting proof displays, not in the theorem statement used here: the final `a+1` powers at L1665 must be `a`, consistently with the exact Duhamel display L1661 and theorem statement L1646; the finite-branch coefficient `r₀^{-a-1}` at L1669 must be `r₀^{-a}`. The existing formal theorem proves the correct statement, not these misprinted intermediate displays.

## Why the correction is this one

Put `H(r) = (1 - δ₂(r))h(r)`. Where `h(r) ≠ 0`,

`H(r)/h(r) - 1 = -δ₂(r)`.

Thus, under eventual nonvanishing of `h`, the unit-ratio condition `H/h → 1` is exactly `δ₂ → 0`. With measurability of `δ₂` and `δ₂ → 0`, the checked driver development proves all of the following:

1. `H` is measurable and eventually positive;
2. `H` is regularly varying with the same index `a`;
3. `H/r^a` and `h/r^a` have the same logarithmic-integrability class;
4. in the divergent case, their accumulated integrals have ratio tending to one.

Item 4 is essential for the conclusion normalized by the integral of `h`; it does not follow merely from items 2 and 3. The existing `I56Driver.lemma_I_5_6_of_driver` isolates the more general and precise product condition `Measurable H` plus `H/h → 1`. The wrapper here specializes it to the literal second error. Vanishing of `δ₂` is enough; logarithmic integrability of `δ₂` is not needed for the lemma, although it is available in the later application.

The printed unconstrained statement is not an alternative valid reading. Direction B's direct example (also visible analytically from the existing driver obstruction) is

`a = 1`, `δ₁ = 0`, `h(r) = r`, `δ₂(r) = -1 + 3/r`, and `f(r) = 2r log r + 3`.

Then `δ₂` is measurable but tends to `-1`, `H(r) = 2r - 3`, and `f'(r) = 2 log r + 2 = (f(r)+H(r))/r`. All the remaining positive/RV hypotheses hold and both drivers are logarithmically divergent, while for every `r₀ > 0`,

`f(r) / (r ∫_{r₀}^r s/s² ds) = f(r) / (r(log r - log r₀)) → 2`,

not `1`. This is a counterexample to the analytic lemma as printed, not a claim about percolation.

## Statement-fidelity details

- The wrapper's only added substantive premises are the explicitly documented measurable vanishing second error. It does not quantify over a substitute driver or assume the desired asymptotic as a premise.
- `IsLogErrorFunction δ₁` is the source convention, including measurability, logarithmic integrability, and convergence to zero.
- Eventual positivity of `h` is weaker than the paper's global positivity on `(0,∞)`, hence not a narrowing. Positive `f` and `HasDerivAt` on every positive radius encode the differentiable positive source function; the supplied derivative values are unique at those points.
- The positive initial radius is existentially chosen sufficiently large, as in the paper. Interval integrability above it makes the displayed improper/interval integrals well-defined; the paper's locally bounded radius is a sufficient way to obtain this, not an extra asymptotic conclusion. No fixed initial radius, finite-time behavior, or global bound is silently imposed.
- The non-log-integrable conclusion uses `r^a`, not the misprinted intermediate `r^(a+1)`. The log conclusion retains the literal coefficient `A`, and positivity of `A` is derived in `pos_of_tendsto_div_mul_rpow`.

## Files and verification

- `Basic.lean`: corrected arbitrary-`f,h,δ₁,δ₂` theorem, directly using the checked driver result.
- `Main.lean`: logarithmic specialization and the proof that `A > 0` is forced.
- `Audit.lean`: axiom reports for both wrappers, the positivity lemma, and the underlying public errors/driver theorems.
- `Basic.log`, `Main.log`, `Audit.log`: output of the final focused checks.

Validation used production base `02feb43807cc159ad3ae2fb37bae8b8dfab7a480`, Lean `4.35.0`, and no package build. From production, with `MY` set to this packet's absolute parent directory and its path prepended to `LEAN_PATH`, each check had the form:

```bash
lake env lean -R "$MY" \
  -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true \
  -o "$MY/I56Corrected/Main.olean" "$MY/I56Corrected/Main.lean"
```

`Basic.lean`, `Main.lean`, and `Audit.lean` all passed in that order. Every axiom report in `Audit.log` contains only `propext`, `Classical.choice`, and `Quot.sound`. No definitions, custom axioms, `sorry`, `admit`, or `native_decide` are used.
