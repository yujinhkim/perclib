# Stable stopped-kernel scaling and moment inputs

## Completed successor

The work recorded below is the historical partial scaling/MGF packet. Its missing
mixed-product derivatives, common integrable local dominants and final canonical
all-tree recurrence are now proved by
`LevyAnalysis/I530/StableTreeRecurrence/Basic.lean`, in particular by
`hasDerivAt_parametricIntegral_stable_tree` and `stable_tree_recurrence`.
See `docs/CRITICAL_LRP_I530_STABLE_TREE.md`.

The old `StableRecurrence/Basic.lean` module now forwards to the combined module,
preserving its public API without duplicating declarations. The normalization
restriction and the arbitrary-norm/percolation-instantiation gaps were **not**
removed: the canonical theorem retains `volume (closedBall 0 1) = 1`, and
Proposition I.5.30 remains PARTIAL.

## Historical partial packet

At the time of this earlier packet, it supplied genuine stable-kernel input for
the remaining I.5.39 work, not the final stable recurrence or a full I.5.30
promotion. The technical record below is preserved with that scope.

## Fixed-time and stopped-kernel scaling

`LevyAnalysis/I530/StableRecurrence/Basic.lean` proves
`piLamFourierDensity_scaling`: the canonical fixed-time Fourier density
rescales as `λ^(-d)` with the canonical time map `λ^(-α)t`. Two genuine
probability measures are compared through their transformation, then continuity
of the real representatives upgrades the a.e. equality to a pointwise one.
No direct resolvent/Fourier integral identity is required.

`piLamStoppedFourierDensity_scaling` then uses the actual positive-time stopped
kernel and the production time substitution to prove
`K^1(x) = λ^(d-α) K^λ(λx)`. A positive-time extension by zero handles the
nonpositive parameter region without inventing a transition kernel there.

`spatialIntegral_plainStableStoppedFourier_scaling` applies this to every finite
ordered tree on the production `toLp` carrier and every coordinate-monomial
family of total degree `p`: the scale exponent is exactly `-(p+αk)`, with the
root fixed and all non-root coordinates integrated against product Lebesgue
measure. This is a real kernel/product-Haar scaling input, not a monomial-free
scalar reduction.

## Moment and derivative calculations

Weighted exponential integrability of the actual stopped density is proved when
`levyCoshPsi ... (λ • u) < 1`, and its value is `λ^α (1-C(λu))⁻¹`.
The later Laplace-series norm gives the correct unit-cutoff MGF derivative
`α(1+B)/(1-C)^2`, where `B` is the odd-even symmetrized ball exponential
defect. Analytic series summability and derivative control are proved, not
assumed by formal differentiation.

`integral_stableReplacement_exp` evaluates the actual
`κ * 1_B * κ` exponential moment as `(1+B)/(1-C)^2`. Here the separate hypothesis
is explicitly `volume (closedBall 0 1) = 1`. This is not transported to an
arbitrary norm: the indicator/mass/symmetry calculation really uses that unit
Lebesgue-ball normalization. Slope and ratio identifiers, including the strict
nonnegative sign of the cutoff ratio a.e., preserve the actual density and do
not replace it with a formal-resolvent representative.

## Product interfaces

`prod_sub_eq_sum_repl` is a general ordered finite-product telescoping identity
and is now available in production for mixed product differentiation.
`tendstoInMeasure_of_integral_norm_sub_tendsto` is the corresponding L1
convergence-to-measure utility. The standalone `GenericProduct.lean` member
artifact was independently compiled too, but is not imported into production:
its declarations already appear inline in the integrated stable module and
would otherwise be duplicated.

## Historical remaining obligations and current status

At this packet's checkpoint, the accepted result had not established the complete
mixed spatial polynomial cutoff derivative, a common integrable local dominant
for all tree products, or the final `p+αk` all-tree recurrence. Those canonical
obligations are now closed by the successor module described above. General norm
transport and a canonical percolation instantiation remain open. A scale identity
for the kernel alone was not treated as the recurrence, and no failed earlier
weighted cutoff or direct-resolvent route was repackaged as a success.

The completed Brownian and canonical stable branches remain parts of Proposition
I.5.30, rather than a proof of its entire percolation statement. No FULL row is
added.

## Verification

Both the main module and the independent product module were independently
rebuilt with the required strict flags under Lean 4.35.0. All reported axioms for
scaling, MGF, replacement, ratio and product theorems are exactly `propext`,
`Classical.choice` and `Quot.sound`. Production migrated the same source and
nine audit commands, with the namespace qualifications needed by the audit only;
module and audit checks pass. `smx6x3df6` is now closed with two accepted
packets: arbitrary-covariance Brownian recurrence and this stable scaling/MGF
package. Neither established a FULL row alone.
