# Stable α < 2 even-moment induction

## What is newly proved

`Analysis/GyrationMoments/LaplaceAE/StableMoment/Basic.lean` constructs the
`α < 2` coefficient sequence by well-founded recursion. `stableTriSum` excludes
exactly the two indices `(p,0,0)` and `(0,p,0)` used in the source recurrence.
`stableCoeff` at index `p` corresponds to the paper's `A_{2p}`, with
`stableCoeff_recurrence` proving

`A_{2p} = α / (2p−α) * stableTriSum(A_{2a}A_{2b}, B_c)` for every `p ≥ 1`.

This is not an assumption that some sequence satisfies the recurrence.
`stableCoeff_pos` proves positivity for every `0 < α < 2`, by making the
surviving `(0,0,p)` summand strictly positive and all others nonnegative.

`stableMoment_laplace_induction_ae` substitutes all lower-moment asymptotics
into the finite trinomial/driver. The step uses `driven_ode_ae` with `a = 2α`,
`b = 2p+α`, so `b−a = 2p−α` and the resulting constant agrees exactly with the
coefficient recurrence. It proves for every `p ≥ 0` that
`F p r / (stableCoeff α B p * r^(2p) * G r) → 1`; the `p = 0` normalization is
proved separately rather than divided by a zero coefficient.

There is no every-attained-radius differentiability input. The retained
analytic hypotheses are compact absolute continuity, the exact driven ODE
almost everywhere, regular variation and eventual positivity of `G`, and the
normalization `β r^(−α) G r → α`.

## Arbitrary normalized source interface

The source wrappers use actual `SourceModelData.higherMoment`,
`higherODERhs`, `higherTrinomialSum`, `cutMoment`, and the arbitrary source
norm's `sourceBallPow`. Positivity of these ball weights follows from
`sourceBallPow_pos` when `u ≠ 0`; it is not assumed. Moment measurability is
derived from cutoff monotonicity, with zero-order moment equality proved
through `higherMoment_zero`. `driven_stable_eq_higherODERhs` verifies the exact
scalar conversion, including `r^(−α−1) = r^(−α)/r` on the positive ray.

The `_of_ac` variants prove absolute continuity of the complete trinomial driver
from AC of all moments, then obtain its compact bound from Mathlib's compact-AC
bound. At source level the separate `hGac` input covers the zeroth moment.
No finite-window law, Euclidean-ball substitution or exact-power-law canonical
model is used. Ordinary volume moments are not used to infer spatial-moment
finiteness.

## Exact remaining gaps

The exact spatial ODE and its percolation-side I.5.18 proof and HD+ inputs are
still unproved. First-moment regular variation, eventual positivity,
normalization and AC remain hypotheses where required. The source only gives
an asymptotic driving relation in this part; this packet does not prove an
asymptotic-ODE signed-solver extension. The subsequent exponential generating
function identity `1+A(t) = (1−C(t))⁻¹` is not supplied. Consequently **I.5.14
remains PARTIAL**, as do I.5.18, I.5.27 and I.5.30.

## Verification

The supplied `build.sh` was run independently against production Lean 4.35.0
using the required strict flags. It passed and all seven capstone axiom reports
use only `propext`, `Classical.choice` and `Quot.sound`. The migrated production
module preserves the definitions and proofs, with the seven `#print` statements
separated into `Audit.lean`.
