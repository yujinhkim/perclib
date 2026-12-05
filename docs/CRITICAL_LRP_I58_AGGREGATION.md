# I.5.8: global aggregation and the bare four-term derivative

## Completed capstone

`Analysis/GyrationMoments/I58Aggregation/Basic.lean` proves
`exists_ae_hasDerivAt_secondDisplacementMoment_sourceBall_four_of_subcritical_first`.
For every arbitrary normalized model with positive `β_c` and constructive
strictly subcritical first-moment finiteness, it proves interval integrability
of the canonical limiting flux and its integrated identity, plus the
almost-everywhere off-corner compact-window derivative

$$\frac{d}{dr}E_r\!\left[\sum_{x\in K}\langle x,u\rangle^2\right]
 =\beta_c(-J'(r))\Bigl(A(r)+2C(r)-2T_3(r)-4T_4(r)\Bigr).$$

Here `A` and `C` are sums of `sixTermA` and `sixTermC` means respectively,
over the actual finite closed source ball; `T3` and `T4` are sums of the
genuine separated-minus-independent covariance terms. The display has exactly
coefficients `1, 2, -2, -4`. This is not a derivative claim at every attained
radius. All window, compact-cover, exhaustion, off-corner and a.e. hypotheses
from the canonical flux package remain visible.

## What had to be proved before the cancellation

* Finite weighted two-point row moments are derived using the accepted
  range-supported displacement bound, giving absolute summability of both
  independent-product double families. Raw families are then decomposed as
  covariance plus independent product, and only **after** those summability
  arguments are the independent zero `tsum` values used.
* E/F expectations are identified with the actual cross terms through
  `integral_tsum_of_summable_integral_norm`, with separately proved Bochner
  integrability of each raw per-site integrand.
* The A and BC halves have finite means, proved from rooted cutoff second and
  fourth moments, source-norm bounding and displacement majorants. Actual
  reflection invariance of `M.cutLaw` transfers those integrability results and
  equality of means. Only then is `bcFirst − bcSecond` set to zero.
* `integral_rawFluxTermB_one_eq_four_of_one` substitutes E=crossT3/F=crossT4
  and zero mean BC defect into the exact four-plus-BC algebra, yielding the
  bare per-site four terms. Finite finite-source-ball integral sums commute
  under their separately proved component integrability.

The same finite raw source-ball sum is identified with the actual `fluxB`.
`lintegral_fluxB_ne_top_of_one` proves its mean finite from those raw
component domains, and `integral_sourceBall_rawFluxTermB_eq_toReal_fluxB_of_one`
converts it to a real integral before substituting the four-term expectation.
This solves the separate BC aggregation problem without the forbidden
`toReal ⊤` shortcut and without a finite-window replacement law.

## Scope and remaining normalization

The two leading source terms are not asserted by this derivative alone.
They must now be replaced using the global first-two factoring comparisons
(`I58Factoring`), combined with the raw covariance bounds, and normalized by
`β_c |J'(r)|`. The source's big-O constants and sharp/non-negative separated-
product error bounds must be used, not just crude component-integrability
bounds. A compact-AC a.e. derivative interval can be used for the derivative
proof, but the final I.5.2 inequality itself still needs an impeccable
fixed-radius statement.

Accordingly this is complete bare-four-term aggregation, not the normalized
I.5.2 estimate and not a FULL row promotion. The first-two factoring bounds are
now available separately; their substitution and the exact constant/error
assembly remain outstanding. The dashboard is unchanged.

## Verification

Both the member source and its appended axiom audit were independently rebuilt
with strict Lean 4.35.0 flags. The migrated Basic/Audit also passes under the
package rules. All thirteen principal reports use exactly `propext`,
`Classical.choice`, and `Quot.sound`. No new definitions or forbidden
proof constructs are used.
