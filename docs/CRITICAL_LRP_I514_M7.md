# Proposition I.5.14 — checked conditional moment assembly (m7)

## Recommendation

**PARTIAL.** This packet proves substantive all-regime moment packages, but not
all of Proposition I.5.14. In particular it does **not** prove the stable
zero-neighbourhood analytic EGF identity, and it does not derive the Gaussian
simplified I.5.22 ODE from the full I.5.18 trinomial ODE. No FULL-row promotion
is recommended.

## Source fidelity

The statement and proof were checked against the supplied PDF Proposition
I.5.14 (p. 68) and the proof on pp. 72–76, using the current production
`paper-tex.txt`, the accepted I.5.7/I.5.18 packages, and the current ledger.
The representative-valued tail interface avoids a possible attained-corner
obstruction in the older global `deriv` ratio target; no counterexample to the
printed proposition is asserted. The order-zero and zero-direction clauses are
proved at their literal scopes, and `B₀=1` is derived from `unitBall_volume`.

## What is proved

1. `I514M7/WholeRatioAE.lean` proves a general driven-ODE theorem for
   `f' / ((a f + h)/r) → 1`, with compact absolute continuity and a measurable
   derivative representative almost everywhere on a positive tail. The signed
   shared-error integrating weight and Karamata step are retained. There is no
   every-attained-corner differentiability premise. The three principal
   declarations are `normalized_increment_of_driving_ode_ae`,
   `tendsto_div_of_shared_error_ae`, and `tendsto_div_of_whole_ratio_ae`.
2. `AsymptoticMoments.lean` and `GaussianMoments.lean` use that solver to prove
   all-`p` stable and Gaussian inductions from genuine whole-ratio ODEs. The
   source's full trinomial recurrence, the positive stable coefficients, and
   `(2p)!/2^p` Gaussian coefficients are used, not replaced by a moment-shaped
   hypothesis.
3. `SourceMoments.lean` instantiates the actual `higherMoment`, `sourceBallPow`
   and first cutoff moment. It separately handles order zero and the zero
   direction. In particular, no false claim that the order-zero moment vanishes
   is made.
4. `RegimeAssembly.lean` derives the normalized first-moment limit, its RV and
   positivity, in **all four HD+ alternatives**, and obtains one common compact
   AC tail for every spatial moment from the accepted I.5.18 spatial-moment
   package. Case 1 supplies the Gaussian second directional RV input from the
   accepted I.5.2 package; marginal Hydro is incompatible with `2 ≤ α`.
5. `Main.lean` exports source-shaped capstones. For fixed `u ≠ 0`, stable
   `stable_moment_package_ac_of_HDplus` gives an actual positive sequence `A`
   with `F_p / (A p * r^(2p) * E|K|) → 1` at every `p`. Gaussian
   `gaussian_source_normalized_ac_of_HDplus` gives every order in the literal
   `(F₁/G)^p G` normalization, with coefficient `dispCoeff p=(2p)!/2^p`.
   `zero_direction_gaussian_source_normalized_of_HDplus` gives ratio one at
   `p=0` and zero at `p≥1`. `sourceBallPow_zero` checks exactly `B₀=1`.

## Exact conditional inputs remaining

The stable capstone assumes the usual named `hsub` and `htop` phase inputs and a
fixed-direction, representative-valued corrected I.5.18 interface: for every
`p≥1`, an a.e. `HasDerivAt` with derivative `f' p`, measurability of each `f' p`,
and `f' p / higherODERhs p → 1`. Compact AC is proved, not assumed. This avoids relying on
the globally totalized `deriv` ratio in the older target definition: at an
unbounded attained cutoff corner a zero totalized derivative must not silently
be divided by a positive source right-hand side. The packet does not assert a
new percolation counterexample to that older target definition.

The Gaussian capstone uses, in addition to `hsub` and `htop`:

* only for **HD(2)/HD(3)**, `hSecond`: fixed-direction second displacement
  moment RV of index `2α`. Case 1 proves this with index
  `max(2α,2+α)=2α` when `2≤α`; marginal Hydro cannot occur at `α≥2`. This is a
  one-direction second-moment predecessor of I.5.2, not an all-`p` I.5.14 or
  distribution hypothesis;
* the simplified I.5.22 whole-ratio ODE for every `p≥2`. Eliminating the
  positive-`c` terms of full I.5.18 for `α≥2` is a real induction step still to
  be assembled. This input is not represented as full I.5.18.

No I.5.27 conclusion, weighted truncation, tightness, canonical `N`, generic
Dirac projection, or unconditional canonical-model instance is used or claimed.
The I.5.27-style upper bound is not confused with this proposition's moment
asymptotics.

## Exact remaining obstacles to FULL

1. Prove the stable recurrence-to-`seriesODE` bridge and the positive-radius
   convergence estimate for both EGFs, then obtain the source's actual
   zero-neighbourhood inverse identity. Production has the coefficient
   recursion and a formal even-EGF inversion theorem, but this packet does not
   connect them or turn formal equality into convergent real sums.
2. Derive the Gaussian simplified I.5.22 ODE from full I.5.18 by showing all
   positive-`c` terms are negligible when `α≥2`. Until then the Gaussian capstone
   has that documented intermediate ODE as an explicit premise.
3. Discharge `hSecond` canonically in HD(2)/HD(3), including the distinct
   logarithmic `α=2` and homogeneous `α>2` analyses. This is not inferred from
   the new `a<b` whole-ratio solver.

## Validation

Run `bash build.sh`. It uses the current production Lake environment, own `-R`,
and import-matched `.olean`/`.ilean` outputs only, with Lean 4.35.0 and exactly

```
-DwarningAsError=true -DautoImplicit=false -Dweak.linter.mathlibStandardSet=true
```

`logs/rebuild.log` is the exact successful ordered rebuild. Every substantive
new export has `#print axioms`; all reports contain only `propext`,
`Classical.choice`, and `Quot.sound`. No package-wide build, `sorry`, `admit`,
`native_decide`, `sorryAx`, custom/global axiom, dependency edit, production
write, commit, push, or PR is used.
