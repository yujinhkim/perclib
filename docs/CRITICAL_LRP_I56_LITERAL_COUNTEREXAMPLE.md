# Hutchcroft I.5.6: adversarial audit of the literal second-error reading

## Reviewed production integration

The coordinator independently inspected the direct analytic witnesses and
source hypotheses, and rebuilt `Basic.lean`, `Main.lean` and `Audit.lean`
from `.ultramath/smx7hw8ok/m2/Counterexample` at base
`02feb43807cc159ad3ae2fb37bae8b8dfab7a480`. All seven counterexample/wrapper
axiom reports use only `propext`, `Classical.choice` and `Quot.sound`; no
forbidden proof construct was found.
`.ultramath/smx7hw8ok/m2` was accepted and `smx7hw8ok` has ended with two
accepted solutions. The official arXiv abstract page was also fetched by the
coordinator and currently lists only v1 (submitted 26 August 2025); this
verifies the source version, not an author-issued erratum. The separate search of the author's publication page reported below also
remains member-reported, not a coordinator audit.
Production contains `Analysis/Lemma_I_5_6_Counterexample/{Basic,Main,Audit}.lean`,
registered in the analysis barrel and root. Independent source log:
`.scratch/ongoing-validation/i56-counterexample-review-focused-build.log`.
Production focused check passed in
`.scratch/ongoing-validation/i56-counterexample-production-focused-build.log`;
full parent build and import closure passed for 2,053 modules in
`.scratch/ongoing-validation/i56-counterexample-parent-build.log`.
The literal ledger remains PARTIAL; the corrected theorem is complete only at
its explicitly documented δ₂-vanishing scope.

## Verdict

This is an audit of an **analytic ODE lemma**, not a percolation counterexample.

* **The literal statement with unrestricted `δ₂` is false.** An unqualified
  source-literal `FULL` claim is therefore impossible.
* **The corrected statement is mathematically complete** with the explicit
  assumptions `Measurable δ₂` and `Tendsto δ₂ atTop (𝓝 0)`, equivalently (using
  eventual nonvanishing of `h`) with `(1-δ₂)h / h → 1`. The existing production
  theorems `lemma_I_5_6_of_errors` and `lemma_I_5_6_log_of_errors`, and their
  driver-interface counterparts, prove both asymptotic branches and the
  logarithmic specialization under this correction. In the specialization,
  positivity of `A` follows from eventual positivity of `h` and the unit-ratio
  hypothesis; it is not an additional qualitative restriction (and the
  counterexamples below use `A = 1 > 0`).
* **Recommendation:** mathematical `FULL` is justified **only with a documented
  erratum** adding measurability and vanishing of `δ₂` (or the equivalent
  driver-ratio hypothesis). Without an accepted project erratum, retain
  source-fidelity `PARTIAL`; do not silently relabel the corrected theorem as
  the literal source theorem. Logarithmic integrability of `δ₂` itself is not
  needed for the corrected theorem.

The source file is arXiv:2508.18807v1. The current
[arXiv abstract page](https://arxiv.org/abs/2508.18807) lists only v1 in its
submission history. I did not locate a published author erratum on that page or
on the [author's publication page](https://www.its.caltech.edu/~thutch/).
Thus the erratum described here is a documented project correction, not a claim
that the author has issued one.

## Why the proposed counterexample works

Set `a = 1`, `δ₁ = 0`, constant `δ₂ = -1`,

```
h(r) = r - 3/2,    H(r) = (1-δ₂(r))h(r) = 2r - 3,
f(r) = 2r log r + 3.
```

For every `r > 0`, elementary differentiation gives

```
HasDerivAt f (2 log r + 2) r,
```

and direct substitution gives `f' = (f + H)/r`. The inequality
`log r ≥ 1 - 1/r` gives `2r log r + 3 ≥ 2r + 1 > 0`, so `f` is globally positive
on `(0,∞)`. Both `h` and `H` are eventually positive and regularly varying of
index `1`. Moreover

```
h(r)/r → 1,   H(r)/r → 2,
```

so neither is logarithmically integrable after division by `r^a = r`.
Finally,

```
f(r)/(r log r) = 2 + 3/(r log r) → 2, not 1.
```

This exactly refutes the stated logarithmic specialization with `A = 1`.
Since the general divergent-integral asymptotic implies that specialization,
it also refutes the divergent branch analytically. The checked theorem
`proposed_shifted_constant_delta_two_log_false` contains all these facts.

There are two semantic qualifications:

1. The shifted `h` is positive only for `r > 3/2`, not on all of `(0,∞)`.
   It therefore fits the production API's `∀ᶠ x in atTop, 0 < h x`, but not a
   possible reading of the paper's adjective “positive” as global positivity.
   The next section supplies a globally positive witness.
2. `log r₀ = 3/2` means `r₀ = exp(3/2)`, not `r₀ > exp(3/2)`. No special base
   radius is needed for the limiting contradiction.

## A globally positive, direct refutation of the divergent branch

To remove every positivity ambiguity, use instead

```
a = 1,  h(r) = r,  δ₁(r) = 0,  δ₂(r) = -1 + 3/r,
f(r) = 2r log r + 3,  H(r) = (1-δ₂(r))h(r) = 2r - 3.
```

Now `h` and `f` are positive at every `r > 0`, `δ₂` is measurable, and
`δ₂(r) → -1`. The same derivative and ODE identities hold. `H` is eventually
positive, regularly varying of index `1`, and has exactly the same
(false) logarithmic-integrability status as `h/r`.

For **every** `r₀ > 0`,

```
∫_{r₀}^r h(s)/s^(a+1) ds = log(r/r₀),
```

and hence

```
f(r) / (r^a ∫_{r₀}^r h(s)/s^(a+1) ds)
  = (2 log r + 3/r)/(log r - log r₀) → 2, not 1.
```

Thus no sufficiently large choice of initial radius repairs the assertion.
The checked theorem `literal_unconstrained_delta_two_false` states this direct
failure, and `literal_unconstrained_delta_two_log_false` also proves
`f/(r log r) → 2` for the same globally positive data.

These examples show that positivity, differentiability, regular variation of
`h`, and even regular variation plus matching logarithmic-integrability class
of `(1-δ₂)h`, do **not** force `δ₂ → 0` or the claimed normalization relative
to `h`. The missing comparison is precisely `(1-δ₂)h / h → 1`; matching
regular-variation index and integrability class only permit a different
multiplicative asymptotic constant.

## Source-convention assessment

* I.2.2 (source lines 587–591) defines a logarithmically integrable error
  function to be logarithmically integrable **and tending to zero**.
* I.5.6 (lines 1640–1644) applies that term only to `δ₁`; there is no separate
  hypothesis on `δ₂`.
* The reduction at line 1654 needs more than equal RV index and integrability
  class: to replace the integral of `(1-δ₂)h` by the integral of `h` with
  asymptotic ratio `1`, it needs the driver ratio to tend to `1`. Under
  eventual nonvanishing of `h`, this is exactly `δ₂ → 0`.
* The later I.5.7 statement (line 1681) says that all relevant errors are
  logarithmically integrable, and its application at lines 1691–1693 explicitly
  restricts to the case when the errors are logarithmically integrable. Under
  the paper's convention this includes vanishing. It supports the corrected
  theorem in the intended downstream use, but does not validate the unrestricted
  general lemma as printed.

## Files and verification

* `Basic.lean` — globally positive direct divergent-branch counterexample.
* `Main.lean` — logarithmic-counterexample version and the exact shifted,
  constant-`δ₂` model.
* `Audit.lean`, `Audit.log` — axiom reports for all three counterexamples and
  the four existing corrected public wrappers.

All three source files passed focused Lean 4.35.0 checks from production base
`02feb43807cc159ad3ae2fb37bae8b8dfab7a480`, with
`-DwarningAsError=true -DautoImplicit=false` and
`-Dweak.linter.mathlibStandardSet=true`. No package build was run and no
production file was modified. The counterexamples introduce no definitions,
`custom axioms`, `sorry`, `admit`, or `native_decide`.

`Audit.log` reports exactly `propext`, `Classical.choice`, and `Quot.sound` for
all seven declarations checked. The counterexamples reuse the already checked
calculus in `Lemma_I_5_6_Obstruction.lean` rather than duplicating those proofs.
