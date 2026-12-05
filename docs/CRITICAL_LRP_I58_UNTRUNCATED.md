# Untruncated spatial moment and Russo derivative

## Closes the truncation handoff

`Analysis/GyrationMoments/I58Untruncated` addresses the previously open
`A ↑ M.V` step on the actual arbitrary normalized loop-safe `M.cutLaw`.
Finite vertex sets truncate the observation only; finite edge families continue
to be windows in the already established infinite-volume Russo approximation.
No finite law substitutes for the infinite cutoff law.

The truncation algebra first proves monotonicity of nonnegative spatial flips
from `A ⊆ B`. The extra increment is the flip of the finite observation on
`B \ A`, so nonnegative truncated pivotal and infinite fluxes increase.
This is the input that makes genuine Tonelli integrals available.

`Convergence.lean` proves exact weighted two-point identities for the full and
complementary spatial moments and the identity
`full_expectation = truncated_expectation + outside_tail_expectation`.
Tail expectations are monotone under stochastic domination. With one finite
full spatial moment at a dominating law, real complementary-tail expectations
go to zero. `tendstoUniformlyOn_integral_sMomentTrunc` gives uniform
convergence of the real truncated expectations on every radius family whose
laws are dominated by that one finite-moment law.

No `toReal ⊤ = 0` shortcut occurs: all relevant full and tail moments are shown
finite before converting. Ordinary `cutMoment 1` is not used to infer a full
finite displacement moment.

## Derivative and integrated identity

`ae_hasDerivAt_toReal_spatialMomentENN_of_monotone_flux` combines nonnegative
monotone truncated fluxes with their integrated Russo identities. Tonelli
bounds the extended supremum `spatialFluxLimitENN` by the finite moment
increment; after that bound, its real part is integrable. The theorem proves
both:

* the integral of the limiting flux equals the untruncated moment increment;
* almost everywhere, the untruncated moment's derivative equals that limiting
  flux's real part.

This is a genuine FTC/Tonelli construction, not bounded convergence of signed
weighted observables and not a pointwise derivative at each attained radius.

## Arbitrary normalized source directions

`exists_ae_hasDerivAt_spatialFluxLimitENN_of_source` supplies all truncated
input requirements from the actual source law (including the bounded dominant,
nonnegative cut-edge weights and corner-free Russo identity).
`exists_ae_hasDerivAt_displacementMoment_of_source` applies to every even
directional power `p`, and the direct specialization is the `p=1` second
moment used in I.5.7. Two separate right-endpoint inputs are retained:

* a finite ordinary first cutoff moment `M.cutMoment 1 (R+1) ≠ ⊤`;
* the finite displacement moment at that endpoint.

The source files also derive uniform convergence on each positive radius family
with such a finite right bound, plus exact Bochner-integral conversion from
finite moments. Compactness supplies a cover but no claim is made that this
moment is automatic. Tail/off-corner conditions and a.e.-only differentiation
are retained.

## What remains

The later `I58Cancellation` supplies signed DF cancellation and independent-
product parity, with its own explicit finite-domain inputs. `I58MomentInputs`
then proves a geometric range-support bridge from finite ordinary cutoff
moments to full second-displacement moments, and assembles this untruncated
package from positive `β_c` plus strictly subcritical first-moment sharpness.
The older generic interface above is intentionally unchanged: it does not
silently identify ordinary and displacement moments. See
`docs/CRITICAL_LRP_I58_DF_CANCELLATION.md` and
`docs/CRITICAL_LRP_I58_MOMENT_INPUTS.md`.

Still unresolved are the remaining signed/covariance/factoring estimates,
complete BC assembly, identification of the canonical limiting flux with the
expanded source terms, final derivative asymptotic and logarithmic error
control. Sharpness and the complete I.5.2/I.5.7 statements are not proved. No
FULL promotion or dashboard change follows.

## Validation

The supplied ordered `check.sh` was run independently under Lean 4.35.0 with
strict flags. All seven mathematical files compile; the eight audited capstones
use only `propext`, `Classical.choice` and `Quot.sound`. Production adds all
these modules and their separate `Audit.lean`, whose dependency-chain build and
axiom report pass independently as well.

`smx6wyh45` is now closed with two accepted contributions: the general finite
monomial/Russo package and this untruncated handoff. They were not counted as
FULL source rows.
