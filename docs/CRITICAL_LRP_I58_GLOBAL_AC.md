# I.5.8 global compact AC and FTC

## Global extension actually proved

`Analysis/GyrationMoments/I58GlobalAC/Basic.lean` proves
`exists_ac_and_ae_hasDerivAt_secondDisplacementMoment_i58_of_subcritical_first`.
For arbitrary normalized source data, with only positive `β_c` and
constructive strictly subcritical first-moment finiteness, it gives a tail
threshold `R ≥ 1` such that on **every arbitrary corner-spanning compact
interval** `[a,b]` with right majorization `c` (`a ≤ b < c`), it proves:

* `AbsolutelyContinuousOnInterval` of the actual real second directional
  displacement moment;
* `IntervalIntegrable` of the genuine canonical second-moment flux;
* exact interval FTC for that flux;
* the actual normalized four-term `HasDerivAt` with coefficient `β_c |J'|`,
  almost everywhere in `Ioo a b`, with coefficients `1,2,-2,-4`; and
* the sharp `3Gq+6G` bound at those same points, with the literal A/C leading
  terms.

Both exhaustion families are arbitrary as before, and `R ≤ r` for every
point of the supplied ambient set `I` and `r ≤ c` for its points. This is not a
unit-window rename, an off-corner-only hypothesis, or a finite-window law.

## Dependency order and why the corners are handled correctly

`exists_pivotalRate_bound_of_rightBound` replaces the fixed-unit-window right
bound by every `R ≤ r ≤ c`, with the source asymptotic controlling derivative
amplitude and actual ball cardinalities. `continuousAt_secondDisplacementMoment_of_subcritical_first`
and the `ContinuousOn` variants give genuine continuity at every positive
radius using the real two-point series, summable larger-radius dominators, and
monotone cutoff comparisons.

For finite truncation, `integral_sMomentTrunc_eq_sum_cutTwoPoint` identifies
the expectation exactly. Integrability of its flux over arbitrary right bounds
is then established before
`SmwywszgoM5.integral_eq_sub_of_offCorner` stitches truncated FTC identities
across the finite `cornerRadii ∩ Icc a b`, using genuine continuity. The
accepted nonnegativity-monotone untruncation argument subsequently gives the
full spatial flux FTC/derivative, and its integrated representation gives
compact AC. This avoids inferred attained-radius differentiability and also
keeps the corner gluing from being a vacuous proof by names alone.

Both ordinary and spatial moment-finiteness obligations at `c` are discharged
from hβ/hsub, with no new critical-cluster or finite-moment premise. A normalized
four-term derivative uses the actual beta_c|J'| positivity/nonnegativity where
relevant, not an invented convergence or zero-denominator inference.

## What remains for the final source interpretation

The every-`r ≥ 1` bracket bound and its genuine `IsBigO (𝓟 (Ici 1))` remain
algebraic results rather than an attained-radius differentiability proof.
Similarly, normalized division for the displayed normalized theorem must use
nonzero `β_c |J'|`, with the separate eventual negative derivative supplied
by the earlier normalization audit. These denominators cannot be ignored
merely because the derivative now exists a.e. globally.

The concrete first-moment counterexample at attained radii holds unequal
left/right derivatives. It does not itself show a new directional-second-moment
counterexample, but it makes the printed every-attained-radius assertion
unavailable. This package instead gives globally meaningful compact
**continuity** and **absolute continuity**, with derivative at almost every
radius.

Source-domain comparison is therefore still required before a FULL
classification: whether the paper's normalized statement needs a further sign
or model premise, and how its printed every-radius display should be read under
this actual jump-counterexample. GLOBAL AC/FTC is now proved; that
source-semantic judgement is deliberately not fabricated from the build alone.

## Verification

The full 526-line source was independently rebuilt with required strict flags,
and its migrated primary Audit also builds. All eight principal axiom reports
use exactly `propext`, `Classical.choice`, and `Quot.sound`, with no forbidden
proof constructs. There is no separate member Audit.lean; the principal audit
commands are appended to Main.lean.
