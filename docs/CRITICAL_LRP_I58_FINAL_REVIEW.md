# I.5.8 final corrected-tail normalized capstone and source semantics

## Completed global normalized statement

`Analysis/GyrationMoments/I58FinalReview/Basic.lean` proves
`exists_ac_and_ae_normalized_secondDisplacementMoment_i58_of_subcritical_first`.
Under only positive `M.betaCrit` and constructive strictly subcritical first-
moment finiteness, it starts from one explicit tail `R ≥ 1` with

```text
∀ r ≥ R, deriv M.K r < 0
```

and therefore positive `β_c |J'|`. On each ambient set `I` and compact interval
`[a,b]` with `a ≤ b < c`, with every point of `I` below `c` and every point
≥ `R`, and arbitrary monotone exhaustive vertex and edge families, it proves:

1. `AbsolutelyContinuousOnInterval` of the actual real second directional
   displacement moment on `[a,b]`;
2. interval integrability of the canonical full second-moment flux and exact
   endpoint FTC;
3. a nonnegative directional comparison `C`;
4. positivity of `β_c |deriv K|` at the same almost-everywhere points in the
   interior;
5. a genuine four-term `HasDerivAt` with coefficients `1,2,-2,-4`;
6. **exact equality** of `deriv` divided by `β_c |J'|` with the actual bracket;
7. sharp `3Gq+6G` and source-shaped `3(Cx²)H+6G` bracket estimates.

There is no `R+1` upper unit window and no off-corner premise. `c` is only an
arbitrary finite moment-majorization endpoint and can always be enlarged.
Only hβ/hsub appear: all both ordinary and second directional moment-finiteness
inputs at that endpoint follow from the genuine cutoff dominance and the new
geometric range bound, not merely a change of names.

## What the reviewer checked

The proof takes the maximum of the GlobalAC tail and the eventual negative-J'
tail from `exists_one_le_forall_deriv_K_neg`. At GlobalAC's genuine normalized
a.e. derivative points, it applies scalar cancellation and the already checked
fixed-radius normalized estimates. It does not re-prove GlobalAC or silently
replace the right bound by its old unit version.

The mechanism audit confirms:

* `hRI` and `hIc` derive positive `c` and monotonicity toward `c`;
* first and full second directional moment-finiteness at `c` are proved, not
  assumed;
* truncated FTC identities are first obtained and their interval integrability
  established before joining over `M.cornerRadii ∩ Icc a b`;
* continuity comes from real two-point sums, not from a corner derivative;
* monotone untruncation happens only after the corner-spanning truncated
  identity exists;
* the integral representation gives compact AC, so corners need not be
  differentiable points.

This is why the corrected tail theorem is meaningful at jumps: AC and
continuity can hold there, while the derivative holds only almost everywhere.

## Exact source-interpretation boundaries

The PDF prints its normalized estimate for all `r ≥ 1`, but supplies only
eventual strict negativity of `J'` through the listed error asymptotic. This
capstone does not assert nonzero `J'` everywhere or two-sided differentiability
at an attained radius. The core normalized formula is proved exactly at
almost-every radius on the common constructive tail, with a separate algebraic
every-radius bracket theorem and `IsBigO (𝓟 (Ici 1))` available.

Lean's `deriv` conventional value at a nondifferentiable point must not be
read as the source's two-sided derivative. Every-radius algebra certainly does
not turn that convention into a normalized differential identity.

`I41Counterexample` shows unequal left/right first-moment derivatives at a
positive attained radius in the actual normalized power-law witness. It is a
first-moment derivative-jump illustration, not a fabricated directional
second-moment counterexample. It shows that the literal every-attained-radius
closed-cutoff Russo interpretation is unavailable; compact AC plus a.e.
differentiation is a valid compatible regularity class.

After two independent semantic reviews and coordinator inspection of the
source, theorem and counterexample, the ledger adopts **FULL in this corrected
compact-AC / almost-everywhere, common-tail reading**. The literal printed
claim of a normalized two-sided derivative at every attained radius is not
asserted. The eventual-negativity tail supplies the source denominator and
GlobalAC supplies the actual differentiability, integral and error statements;
neither an additional nonzero-`J'` hypothesis nor a specific replacing model
was introduced.

The printed every-attained-radius reading therefore remains a documented
source correction, not a theorem silently hidden in the word FULL. Subcritical
finite first-moment inputs are still explicit rather than claimed proved from
HD. No unqualified downstream promotion of I.5.2, I.5.7 or the main paper
follows. The campaign target remains open: after the row parser was rerun,
the ledger is **40 FULL / 30 PARTIAL / 5 NOT FORMALIZED**, so 27 additional
genuine FULL results are still needed before the requested dashboard refresh.

## Verification

The member source was rebuilt independently under strict Lean 4.35.0 flags.
The migrated Basic/Audit also compiles. All six included reports—final capstone,
GlobalAC, eventual derivative sign, normalized fixed-radius estimate, raw
bracket big-O and the attained counterexample—use exactly `propext`,
`Classical.choice`, and `Quot.sound`.
