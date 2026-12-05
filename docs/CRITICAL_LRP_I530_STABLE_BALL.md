# Direction C — stopped-stable kernel identity for I.5.30 (PARTIAL)

## Integration note

Production modules: `LevyAnalysis/I530/StableBall/{Defs,Basic,Audit}.lean`. All five audited capstones use only propext/Classical.choice/Quot.sound. This is a genuine Gamma-clock/measure-density derivation with literal unit-volume-ball normalization and almost-everywhere derivative equality, not a general norm transport, common dominant or FULL recurrence.


## Scope and source reading

The target is the stable half of (I.5.43) in Hutchcroft,
arXiv:2508.18807v1. The full source statement and proof of Proposition I.5.30,
together with Definition I.5.16, Lemma I.5.17 and Remark I.5.15, were read in
`.scratch/critical-lrp-orchestration/.scratch/source/paper-tex.txt` before coding
(principally lines 2100–2160 and 2621–2713). The existing production definitions
and proofs in `LevyAnalysis/I530/Brownian/Defs.lean`,
`LevyTransition/{Basic,Scaling,StoppedKernel}`, and `ReplacedIntegrability` were
then checked against that argument.

This packet proves a genuine measure-theoretic and almost-everywhere middle
piece. It does **not** claim FULL I.5.30, a pointwise spatial derivative, a
neighbourhood differentiation theorem, or the final tree recurrence.

## Proved objects

Write `S = piOneStoppedMeasure μ hα hα2` and `B = μ.restrict (closedBall 0 1)`.

1. `piOneBallTransitionKernel` is built as the addition map of the product of
   the unit-ball law and the actual `piOneKernel`. Its evaluation theorem is
   literally `B * piOneTransition(t)`, not a fixed-time axiom or a conditional
   wrapper.
2. `piOneGammaTwoBallMeasure` is the genuine `gammaTwoTime` mixture of that
   kernel. Its characteristic function is
   `charFun B * (1 + ψ)^(-2)`. Characteristic-function uniqueness identifies it
   with both `B * (S * S)` and the source-ordered `(S * B) * S`.
3. `withDensity_piOneStoppedFourierDerivative_eq_source_measure` proves
   `withDensity D = ofReal α • ((S * B) * S)` for the actual time-integrated
   production derivative `D = piOneStoppedFourierDerivative`. The proof uses the
   positive-time formula `D_t = α t exp(-t) (1_B*p_t)`, the joint time-space `L¹`
   theorem, and the actual Gamma(2,1) measure. No exceptional-time choice is
   hidden in a pointwise-everywhere assertion.
4. `withDensity_stoppedKernel_convBall` proves that the literal real kernel
   `R = conv volume (conv volume κ unitBallIndicator) κ` is a Haar density of
   `(S * B) * S` when `μ = volume`. The nonnegative `L¹` Tonelli conversion is
   generic and also exposes the harmless order reversal between real
   `TreeRecurrence.conv` and `lconvolution`; measure-convolution commutativity
   restores the source order.
5. Under the paper's normalization `volume (closedBall 0 1) = 1`,
   `piOneStoppedFourierDerivative_eq_convBall_ae` concludes
   `D x = α * R x` for almost every `x`.
6. `tendsto_integral_norm_piLamStoppedFourierDensity_ratio_sub_convBall` rewrites
   the existing actual global `L¹` cutoff-derivative limit with limit `α * R`
   instead of the auxiliary `D`.

All result files are in this supplementary member directory. New definitions
are confined to `Defs.lean`. No production, dependency, or toolchain file was
modified.

## Deliberate boundaries

- The final spatial identity is **almost everywhere**, not pointwise at every
  nonzero point. Pointwise off-diagonal time integrability/continuity remains
  an analytic input for the tree recurrence.
- The packet supplies no common locally integrable or Lipschitz spatial
  dominant for cutoff parameters near one. Thus it does not discharge the
  remaining neighbourhood differentiation input and does not imply the final
  I.5.30 recurrence.
- The last kernel theorem specializes to the canonical inner-product-family
  carrier with `μ = volume` and assumes exactly the paper's unit-Lebesgue-ball
  convention. A differently scaled Haar measure cannot be substituted silently:
  it changes the middle convolution factor. Transport from an arbitrary
  `SourceModelData` source norm to this canonical family is not proved here.
- No Brownian recurrence, arbitrary-monomial tree estimate, stopped-process
  path construction, or scaling-limit theorem is inferred.

## Checks run

With the member directory as `M`, no package-wide build was run. The used
checks were:

```bash
cd .scratch/critical-lrp-orchestration
export LEAN_PATH="$M${LEAN_PATH:+:$LEAN_PATH}"
lake env lean -R "$M" -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true \
  -o "$M/Supplementary/I530/Defs.olean" \
  "$M/Supplementary/I530/Defs.lean"
lake env lean -R "$M" -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true \
  -o "$M/Supplementary/I530/Basic.olean" \
  "$M/Supplementary/I530/Basic.lean"
lake env lean -R "$M" -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true \
  "$M/Supplementary/I530/Audit.lean"
```

All three commands passed. The independent import audit succeeds using the
emitted `.olean` artifacts. Every printed axiom list contains only `propext`,
`Classical.choice`, and `Quot.sound`. There are no `sorry`, `admit`,
`native_decide`, custom axioms, finite-window substitutes, or top-to-real-zero
conventions in the packet.
