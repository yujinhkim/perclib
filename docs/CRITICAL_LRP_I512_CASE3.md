# A scoped Case-3 near/far construction for Lemma I.5.12

`Analysis/GyrationMoments/WeightedTriangle/Case3/{Basic,Main,Near}.lean` was
accepted and independently rebuilt from `smx51hdph/m7` at production base
`7cb7e74e`. It is an additional component toward Lemma I.5.12, **not a proof of
that lemma's final Case-3 display**. All target axiom reports use only the
standard foundational axioms.

## Source-HD convolution

The module derives the Case-3 shell two-point estimate from actual source-norm
HD(3) using the existing `HD3_to_supNorm` transfer, retaining `case3SrcConst`.
It then uses the production Case-3 convolution machinery to prove
`uncutConvE_le_case3`, with profile `Wt 2 2`. Cutoff domination and exact
translation reindexing give `cutoffInnerE_le_case3`; no first-moment or
threefold-independent-convolution surrogate is used.

Squaring the positive Euclidean weight reduces the near profiles to `Wt 2 1`
and `Wt 2 2`. These square in turn to `Wt 4 2` and `Wt 4 4`, so the weighted
ball-shell bounds give the exact finite Case-3 estimate and its `ENNReal`
indicator-sum form. The power part cancels exactly in the far majorant, leaving
`log(1+R)` to the power `-2` times the literal cutoff first moment.

There is no finite-first-moment assumption: the far tail is enlarged to the full
cutoff first moment, and that extended-real factor remains visible.

## Explicit bound and source window

Write `C' = case3SrcConst M.d C M.S`, `q = (2 srcLowerUnit M.S)⁻¹`,
`Λ(R) = log(2+R)`, and `K₁,K₂` for the two ball-shell constants. Under `M.d=6`,
source-norm HD(3), `r≥2`, `R≥2r` and `z∈M.ball r`, the final wrapper has form
$$
W \le \operatorname{ofReal}(\mathrm{case3NearConst}(M,C'))\;
  \operatorname{ofReal}\!\left(2(1+K_1K_2)(q+2)R^2\Lambda(R)^{-3}\right)
 + \operatorname{ofReal}(\mathrm{case3FarConst}(M,C',q,R))\,
   M.\mathrm{cutMoment}(1,r).
$$
The existence of this bound does not depend on optimizing `R` or on finiteness
of the cutoff moment.

**The formal `case3Near` restricts by `1+‖z-x‖≤R`. The paper restricts its
near sum by `‖x‖≤R`.** These regions are not silently identified. The present
construction is selected because the power cancellation holds exactly in its
complement, consistently producing the logarithmic far factor.

## What the subsequent comparison proves

`Case3/Comparison` proves an exact three-way near/annulus/far split. The
literal source window `‖x‖≤R` is enlarged to `1+‖z‖+R`, while the complementary
annulus before entering production near is bounded by the original `case3Near`.
Neither contribution is discarded, and the genuine far tail retains its exact
logarithmic coefficient times the cutoff first moment.

The radius work subsequently required `exp 4≤r` for the literal choice. The
present `Case3/Unification` supersedes these remaining intermediate obligations.
## Subsequent radius optimization

The separate `Case3/Radius` packet does not optimize `R` by a claim that its
side condition is automatic. It proves `2r≤r√log r` exactly when `4≤log r`, so
the literal radius is used on `exp 4≤r`. It proves `2r≤3r√log r` on the whole
paper range `r≥2`, with an explicit factor nine in the near upper bound. Its
far term keeps the exact first moment and its moment-free form. The independent
`Case3/Unification` packet then combines both near pieces with this radius
optimization. The actual source-window/annulus estimate has constant
`(1+(q+2)^2)` times the previous near constant, and it retains an exact factor 9
in the all-`r≥2` compatible variant. The moment-comparison and eventual forms
use `r^α(log r)^(-2)` with their declared first-moment inputs.
`eventually_shiftedWeightedTriangleX_le_case3SourceWindowCompatible_of_firstMoment_asymptotic`
covers the second literal triangle by the existing translation-invariance
identity. This is a conditional Case-3 comparison, not a proof of the canonical
HD or Proposition I.4.2 input, and not a completion of Lemma I.5.12.
