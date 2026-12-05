# I.5.8: fixed-radius normalization and the T3 coefficient issue

## Fixed-radius separated estimate

`Analysis/GyrationMoments/I58NormalizationAudit/Basic.lean` proves
`abs_separated_fourTerm_sub_twoLeading_le_lintegrals` on arbitrary normalized
source models at the actual `M.cutLaw r`, for `0 ≤ r` and finite
`M.cutMoment 1 r`. In the natural notation,

$$\left|R_1+2R_2-2T_3-4T_4-(L_1+2L_2)\right|
 \le 3H+6G,$$

with literal source expectations

$$H = \int_\omega |K|^2 \sum_{y\in K\cap B_r}\langle y,u\rangle^2,$$
$$G = \int_\omega |K|\,|K\cap B_r|\sum_{x\in K}\langle x,u\rangle^2.$$

The companion version uses the exactly corresponding `firstConnectedError` and
`secondConnectedError`. Proofs instantiate precisely the accepted inputs

```text
|L₁ − R₁| ≤ H
|L₂ − R₂| ≤ G
|T3| ≤ G
|T4| ≤ (G+H)/2
```

and prove all required finiteness before real addition/subtraction. This is not
an unbounded-infinite estimate. The `2C` coefficient belongs to Aggregation's
four-term formula, not to `secondLeading` itself; after substitution the leading
terms are `L₁ + 2L₂`, as in the source display.

## T3 intermediate display audit

The PDF's T3 display claims a `G/2` bound. Its preceding AM–GM calculation has
two factor-1/2 quadratics, and the subsequent mass-transport sentence writes
both sums in terms of the same root variable. Each of those sums is `G`, so the
displayed reasoning yields `(G+G)/2 = G`. The accepted Lean connected transport
also proves `T3 ≤ G`, not `G/2`.

Consequently the actual bound used here is `3H+6G`. A separate optional theorem
shows that hypothesis `|T3| ≤ G/2` would instead give `3H+5G`; it is not used to
strengthen the accepted result. This is an intermediate factor issue in the
PDF's argument, not a counterexample to the normalized big-O proposition. The
final target can use the constant factors above without changing big-O classes.
The intermediate defect is recorded rather than silently patched or hidden.

## Normalization and differentiability hygiene

`betaCrit_mul_abs_deriv` shows `β_c |deriv K| = β_c (-deriv K)` on positive
radii. Normalizing the derivative coefficient to `(β_c|J'|)⁻¹`
requires a nonzero denominator, so
`normalized_deriv_eq_of_hasDerivAt_source` retains that exact hypothesis.
Independently, `exists_one_le_forall_deriv_K_neg` derives an eventual negative
derivative from `M.exists_error`, supplying this denominator on a tail without
adding an unsupported global strictly-decreasing assertion.

The audit does **not** turn Aggregation's corner-free compact-window
almost-everywhere derivative into an every-`r≥1` theorem. Constructive
subcritical first-moment sharpness is a genuine independent input for proving
cutoff moment finiteness and is not manufactured from HD or zero percolation.

The remaining normalized assembly must identify Aggregation's real A/C sums
with the separated factoring terms and combine this bound with the a.e.
derivative and denominator. A global derivative assertion beyond the current
window would require separate work. No FULL I.5.8, normalized capstone or new
row is claimed by this audit/helper packet.

## Verification

The member's Bash-invoked fresh build passes: the provided `build.sh` is not
executable, so it was run as `bash build.sh` rather than by executable path.
The migrated Basic/Audit modules also build in production. All eight principal
axiom reports use exactly `propext`, `Classical.choice`, and `Quot.sound`.
