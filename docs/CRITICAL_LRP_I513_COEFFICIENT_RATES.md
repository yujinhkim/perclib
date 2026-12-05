# I.5.13 coefficient-rate audit and conditional closure

New work in `smx9fpg1a/m6`, direction 6, against read-only production base
`02feb43807cc159ad3ae2fb37bae8b8dfab7a480` (Lean 4.35.0).

## Scope

The supplied proof of Lemma I.5.13 (paper lines 1972--2013) establishes the
five-arm and cross-term estimates and then ends.  The existing reviewed
production packets have already discharged those probabilistic terms.  What
they do not establish is replacement of the two raw coefficients at the printed
uniform squared-logarithm accuracy.

This packet proves the exact closure once the two remaining scalar rates are
named, and gives machine-checked obstructions to inferring them from the
standing model assumptions.  It is a **PARTIAL helper**, not a FULL I.5.13
formalization.

## Proved exports

Namespace: `PercLib.CriticalLRP.Orchestration.I513.LogRate`.

* `isLogErrorFunction_log_rpow_neg_three_halves` proves that
  `δ(r) = (log r)^(-3/2)` is measurable, tends to zero, and has finite improper
  logarithmic tail integral.
* `not_isBigO_log_rpow_neg_three_halves_log_sq` proves that this same `δ` is
  not `O((log r)^(-2))`; its ratio to the requested profile is
  `(log r)^(1/2) → ∞`.
  `exists_isLogErrorFunction_not_isBigO_log_sq` packages the counterexample.
* `not_isBigO_rpow_two_sub_alpha_mul_log_sq_of_alpha_lt_two` proves a second,
  independent scalar obstruction: for `α < 2`, even the exact profile
  `(log r)^(-2)` cannot be multiplied by `r^(2-α)` without leaving the
  squared-logarithm scale.
* `isBigO_rpow_two_sub_alpha_mul_of_two_le_alpha` proves the complementary
  phase fact: for `2 ≤ α`, scaling by `r^(2-α)` preserves any big-O estimate.

In nested namespace `SourceModelData`:

* `exists_sourceError_le_log_sq_of_rates` bounds the full three-channel
  `sourceError` by the printed gyration scale, assuming exactly
  `firstCoefficientError = O((log r)^(-2))` and
  `r^(2-α) * secondCoefficientError = O((log r)^(-2))`.
* `exists_sourceLeading_log_sq_of_rates` combines this with the reviewed
  five-arm estimate under literal `Case2HD ∨ Case3HD`,
  `SubcriticalFiniteMean`, and uncut critical-mean divergence.
* `exists_sourceLeading_log_sq_of_rates_of_two_le_alpha` is the unscaled-rate
  specialization for `2 ≤ α`.
* `exists_compact_tail_ae_hasDerivAt_log_sq_of_rates` transports the same bound
  through the reviewed compact-tail a.e. derivative interface.  It asserts
  neither every-radius differentiability nor derivatives at attained cutoff
  corners.

## Exact remaining gap

Writing `E1 = firstCoefficientError` and `E2 = secondCoefficientError`, the
existing explicit decomposition leaves

```
E1 = O((log r)^(-2)),
r^(2-α) E2 = O((log r)^(-2))
```

as a sufficient pair for the displayed conclusion.  These are additional
quantitative inputs, not consequences of ratio convergence or logarithmic
integrability.  The model's kernel error and normalized first-moment error are
currently available only with the weaker convergence/log-integrability
properties at this coefficient step.  The Riemann ratio has the genuine
stronger bound `O(1/r)`.

The second channel also needs care: I.5.11 alone converts its source
coefficient to `G r^(1-α) |E2|`, equivalently
`(G/r) r^(2-α) |E2|`.  For `α < 2`, the phase factor grows, so even bare
squared-log rates on all normalization factors would not suffice through this
estimate.  A stronger scaled estimate or a non-circular stronger gyration
comparison would be needed.  Using the later I.5.7 asymptotics here would be
circular.

The scalar examples are not percolation counterexamples and do not show that
the paper's theorem is false.  They identify precisely why the current generic
 hypotheses cannot justify the printed coefficient-replacement step.

## Verification

Run `bash build.sh` from this directory.  It executes only focused strict
checks with member-local `-R`, `LEAN_PATH`, and artifact paths.  No package-wide
build is performed.

`I513LogRate/Audit.lean` prints axioms for all nine principal exports.  The
captured run in `../.scratch/audit-output.txt` contains only `propext`,
`Classical.choice`, and `Quot.sound`.  There is no `sorry`, `admit`,
`native_decide`, custom axiom, or model replacement in the source.
