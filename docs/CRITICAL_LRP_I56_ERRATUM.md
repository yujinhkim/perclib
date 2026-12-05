# Erratum register: Hutchcroft Lemma I.5.6, second-driver replacement

## Status

This is an **erratum note for an analytic lemma**, not a counterexample to the
percolation model or the main paper. It separates three things:

1. the **literal arXiv:2508.18807v1 statement with unconstrained second error**,
  which is false;
2. the **corrected statement** with a measurable second error that tends to
  zero, which is proved in `Analysis/Lemma_I_5_6_Corrected`;
3. the **ledger status**, which remains **PARTIAL**. The corrected wrapper is
  not represented as a proof of the unmodified printed statement, and no FULL
  promotion is claimed merely for identifying and proving the repair.

The source snapshot in this project is Tom Hutchcroft,
*Critical long-range percolation I: High effective dimension*,
[arXiv:2508.18807v1](https://arxiv.org/abs/2508.18807), PDF pp. 56--57.
The project's SHA-256 for that supplied PDF is recorded in the source-coverage
ledger. The official abstract page currently lists only v1, submitted 26 August
2025. That verifies the version being discussed; it does **not** assert an
author-issued erratum or a revision by the author.

## What the printed lemma misses

The statement assumes positive continuously differentiable function data, a
positive measurable regularly varying driver `h` of index `a>0`, and
$$f'(r)=\frac{(1-\delta_{1,r})a f(r)+(1-\delta_{2,r})h(r)}{r},$$
with only **δ₁** explicitly described as a logarithmically integrable error
function. Its proof replaces the second driver by
`H(r)=(1-\delta_{2,r})h(r)`, asserting that `H` has the same index and
logarithmic-integrability class as `h`. It then makes `δ₂ ≡ 0` by replacing
one driver with the other.

Matching regular-variation index and logarithmic-integrability class is not
enough for this replacement. The divergent integral `∫ H(s)/s^(a+1) ds` may
have a different multiplicative leading constant from the corresponding
integral of `h`, so the normalized solution can have a different limit.

The source convention in Section I.2.2 defines a **logarithmically integrable
error function** to be logarithmically integrable and tending to zero. It does
not define a bare "error function" or declare every future `δ₂` to vanish.
Thus the missing condition cannot be discharged by quoting that convention.

## Direct counterexample to the literal statement

Production `Analysis/Lemma_I_5_6_Counterexample.Basic` proves
`literal_unconstrained_delta_two_false`. It takes
$$a=1,\qquad h(r)=r,\qquad \delta_1=0,\qquad
  \delta_2(r)=-1+\frac{3}{r},$$
so `δ₂(r)→-1` as `r→∞`. With
$$f(r)=2r\log r+3,\qquad f'(r)=2\log r+2,\qquad
  H(r)=(1-\delta_2(r))h(r)=2r-3,$$
the ODE becomes the elementary exact identity
$$\frac{f(r)+H(r)}{r}
 =\frac{2r\log r+3+2r-3}{r}=2\log r+2=f'(r).$$

The remaining hypotheses are genuinely satisfied:

- both `h(r)=r` and `f(r)` are positive at **every** `r>0`;
- `h` is measurable and regularly varying of index one;
- `δ₁=0` satisfies the full logarithmic-error package, while `δ₂` is
  measurable and has the finite limit `-1`;
- `(1-δ₂)h=H` is eventually positive and regularly varying of index one;
- `h(r)/r→1` and `H(r)/r→2`, so neither has the claimed finite logarithmic
  integral. Equal divergent-integral class is nevertheless compatible with a
  different asymptotic constant.

For every positive starting radius `r₀`, the asserted normalization is
$$\frac{f(r)}{r\int_{r₀}^{r}s/s^2\,ds}
 =\frac{2r\log r+3}{r(\log r-\log r₀)}
 =\frac{2\log r+3/r}{\log r-\log r₀}\longrightarrow 2,$$
**not 1**. Hence no sufficiently large choice of initial radius repairs the
literal divergent branch.

The same module's `Main.lean` proves
`literal_unconstrained_delta_two_log_false`. With `A=1`, `h(r)/(Ar)→1` but
`f(r)/(Ar\log r)→2`, so the printed logarithmic specialization fails as well.
A separate shifted constant-`δ₂` example is included too. Its eventual
positivity is distinguished from global positivity; the global witness above
makes that restriction unnecessary to the source contradiction.

These are checked analytic lemmas about arbitrary positive functions, not
inferences from an inhomogeneous percolation model.

## Recorded correction

The precise sufficient repair is

```text
Measurable δ₂       and       δ₂(r) → 0 as r→∞.
```

Write `H(r)=(1-δ₂(r))h(r)`. Where `h` is eventually nonzero,
`H(r)/h(r)-1=-δ₂(r)`, so vanishing of `δ₂` is exactly the source-relevant
driver comparison `H/h→1`. It gives actual replacement-driver asymptotics,
not merely an unchanged regular-variation index. Logarithmic integrability of
`δ₂` itself is **not required** for the corrected theorem; measurability and
vanishing are sufficient.

Production `Analysis/Lemma_I_5_6_Corrected` proves:

- `lemma_I_5_6_corrected`, both the divergent-integral and integrable-power
  asymptotic branches, by invoking the checked driver-theorem interface;
- `lemma_I_5_6_log_corrected`, the `h(r)∼A r^a` logarithmic specialization;
- `pos_of_tendsto_div_mul_rpow`, deriving `0<A` from eventual positivity of `h`
  and `h(r)/(Ar^a)→1`, rather than appending an unnecessary positivity premise.

Those results do not have any replacement-driver comparison left unstated:
the comparison is discharged by the explicit second-error hypotheses. The
`Analysis/Lemma_I_5_6_Driver` package documents why the more general positive
replacement-driver condition matters as well.

## Consequence for later uses

The subsequent source discussion invokes Lemma I.5.6 when its errors are
logarithmically integrable. By the source convention, those errors also tend
to zero. Thus the repaired theorem is sufficient for the intended
logarithmic-error usage. This observation is not permission to claim the
printed unrestricted lemma in Lean, nor does it automatically solve any
percolation normalization, finite-moment, phase, or ODE input elsewhere.

The same proof also contains auxiliary exponent slips in the last Duhamel
real-analysis displays: the positive powers should be `r^a` and
`r₀^(-a)`, not `r^(a+1)` and `r₀^(-a-1)`. The corrected public theorem uses the
correct powers. These secondary slips do not enter the counterexample above.

## Classification and source-audit discipline

The literal unrestricted theorem **cannot** be FULL. The repaired theorem is
analytically complete at its explicit corrected scope, but replacing a false
printed statement by a theorem with additional hypotheses is a source
correction, not a verbatim promotion. `I.5.6` therefore remains **PARTIAL**
in `docs/CRITICAL_LRP_COVERAGE.md`; its row records the false literal form,
the counterexample, the corrected wrappers and the downstream qualification.

This is a documented project erratum, not an assertion of an author correction.
Any future revision supplied by the author should be diffed against this source
snapshot and reviewed independently rather than retroactively used to change
this note's meaning.

## Verification and checked modules

Production modules are:

- `PercLib/CriticalLRP/Analysis/Lemma_I_5_6_Counterexample/{Basic,Main,Audit}.lean`;
- `PercLib/CriticalLRP/Analysis/Lemma_I_5_6_Corrected/{Basic,Main,Audit}.lean`.

They are registered in both `PercLib/CriticalLRP/Analysis.lean` and
`PercLib/CriticalLRP.lean`. Independently checked counterexample declarations
are `literal_unconstrained_delta_two_false`,
`literal_unconstrained_delta_two_log_false`, and
`proposed_shifted_constant_delta_two_log_false`. Counterexample and corrected
wrapper/driver axiom reports contain only `propext`, `Classical.choice`, and
`Quot.sound`.

Checks already run in production:

```bash
lake env lean -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true \
  PercLib/CriticalLRP/Analysis/Lemma_I_5_6_Corrected/Audit.lean
lake env lean -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true \
  PercLib/CriticalLRP/Analysis/Lemma_I_5_6_Counterexample/Audit.lean
lake build --wfail PercLib
python3 scripts/check_import_closure.py PercLib --exclude-quarantined
```

The parent check passed for the recorded base
`02feb43807cc159ad3ae2fb37bae8b8dfab7a480` and the then-current uncommitted
production tree, with all **2,053** modules in import closure. Logs:
`.scratch/ongoing-validation/i56-corrected-production-focused-build.log`,
`.scratch/ongoing-validation/i56-counterexample-production-focused-build.log`,
`.scratch/ongoing-validation/i56-corrected-parent-build.log`, and
`.scratch/ongoing-validation/i56-counterexample-parent-build.log`.
