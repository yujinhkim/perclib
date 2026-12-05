# Lemma I.2.10: corrected Karamata theorem and literal obstruction

## Classification

`Analysis/Lemma_I_2_10_Corrected/Main.lean` integrates the independently reviewed
`smx7zfs3x/m1` source-fidelity packet. It contains two complete repaired
branches, the needed nonintegrability lemma, and two literal-source
counterexamples. Every one of the five axiom reports is standard-only.

**I.2.10 is promoted to FULL only at its explicitly corrected reading.**
This is the fifth new FULL row under the explicit 40-to-70 campaign target.
The old literal coefficient and the omission of early local integrability are
recorded mathematically, not silently repaired by reusing the name `lemma_I_2_10`
as a pretend verbatim export. No author-issued erratum is inferred: the PDF and
the official arXiv version check identifies v1; these are project-verified
mathematical corrections.

## Correct primitive branch

`corrected_primitive_from_one` assumes a measurable
`RegularlyVaryingAtTop f α` with `α > -1`, plus interval integrability of `f`
on compact intervals in `[1,∞)`. It concludes

$$\left(\int_1^R f(s)\,ds\right)/(R f(R))\longrightarrow 1/(\alpha+1).$$

The extra interval-integrability premise applies precisely to the fixed
starting endpoint `1`; whole-axis local integrability is unnecessary here.
Late sign and tail-local integrability follow from measurable regular variation
and Potter estimates. No separate positivity or Potter assumption remains.
The existing `KaramataSourceAudit` theorems also prove both eventual-negative
and eventual-positive cases rather than imposing positivity on all source
functions.

## Correct negative-index branch and coefficient

`corrected_tail` assumes `α < -1`, `Measurable f`,
`LocallyIntegrableOn f (Ioi 0)` and `RegularlyVaryingAtTop f α`. It proves
integrability on every tail `Ioi R` with `R>0`, and

$$\left(\int_R^{\infty}f(s)\,ds\right)/(R f(R))
 \longrightarrow -1/(\alpha+1).$$

**The correct coefficient is \(-1/(\alpha+1)\), not the PDF's \(1/(1-\alpha)\).**
For `f(s)=s^(-2)` (so `α=-2`), integrand and `s f(s)` both equal `1/s`, so the
ratio is `1`; the corrected coefficient is `1`, whereas the source's printed
denominator supplies `1/3`. The global positive-axis local-integrability
premise is retained only for the source's **every positive R** integrability
clause. A threshold-tail limit needing less early regularity is separately
available as `exists_integrable_tail_and_karamata_limit`; the two scopes are
not conflated.

## Why RV alone cannot remove the early premise

The source's RV definition and production's definition have eventual
nonvanishing and scale-ratio limits, with measurability separate. They do
not enforce local integrability near `1`.

`not_intervalIntegrable_one_two_of_eq_singular` proves that an
`(x-1)^(-2)` singularity on `(1,2]` prevents interval integrability there,
by comparison with `(x-1)⁻¹` and `intervalIntegrable_sub_inv_iff`.

`primitive_counterexample` constructs a measurable function equal to `1` for
`x>2`, hence RV(0), with that early singularity. Its from-one primitive
integral is nonintegrable for every `R≥2`; under Lean's totalized convention
for an undefined interval integral the displayed quotient is eventually `0`,
not `1`. This exposes the missing regularity rather than converting an
infinite integral to zero.

`tail_integrability_counterexample` has the same early singularity, exact late
`x^(-2)` tail and RV index `-2`, but is not integrable on `Ioi 1`. This refutes
the every-positive-radius clause. It does not falsify the repaired late-tail
ratio limit.

Both functions remain counterexamples on the paper's domain `(0,∞)`;
extensions to `ℝ` merely fit the production API.

## Scope of promotion and checks

The classification is exactly the source-faithful **corrected** full theorem
at both branches, with its necessary local-integrability clauses. The literal
published display is not advertised as true. This does not produce a blanket
policy that other false printed results are FULL, turn external cited
percolation inputs into unconditional producers, or change any other row.

Source: arXiv:2508.18807v1, Lemma I.2.10 (paper text lines 565--575), plus its
preceding RV definition at lines 561--563. Production base
`02feb43807cc159ad3ae2fb37bae8b8dfab7a480`, Lean 4.35.0. The independent
original staged build is in
`.scratch/ongoing-validation/i210-corrected-review.log`, the migrated strict
build and five axiom reports in
`.scratch/ongoing-validation/i210-corrected-integrated-focused.log`.
The migration added only the module docstring and parent import. Subsequent
`lake build --wfail PercLib` and import-closure passed with **2,105 modules**;
see `.scratch/ongoing-validation/i210-corrected-parent-build.log`.
No production-wide final mirror/axiom dump, dashboard, release, commit, push,
PR or CI action is claimed.
