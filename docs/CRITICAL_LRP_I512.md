# Lemma I.5.12: the Case-2 near/far component

`Analysis/GyrationMoments/WeightedTriangle/Basic.lean` is an independently
reviewed contribution from `smx44ymlk/m5`.

For a `SourceModelData M`, `weightedTriangleX M r z` is literally
$$\sum_{x,y}\operatorname{ofReal}\!\left(\sum_i(x_i:\mathbb R)^2\right)
\tau_r(0,x)\tau_r(x,y)\tau_r(y,z).$$
The HD hypothesis is stated on the actual normalized source norm with constant
at least one. The theorem derives the uncut twofold-convolution majorant using
the existing Case-2 summability machinery, uses cutoff domination and translates
the inner sum to a convolution at `z-x`; the convolution bound is not an assumed
conclusion.

With `case2NearConst` and `case2FarConst` defined in that module, the main
`weightedTriangleX_le_case2Near_add_far_sourceBall` theorem says
$$W\le \operatorname{ofReal}(\mathrm{case2NearConst})\,
 \mathrm{case2Near}(z,R)
 + \operatorname{ofReal}(\mathrm{case2FarConst})\,M.\mathrm{cutMoment}(1,r),$$
with the literal source side conditions `r ≥ 2`, `z ∈ M.ball r`, and `R ≥ 2r`.
The near sum has two `(d-4)` kernels, with the Euclidean/supremum-norm comparison
accounted for by an explicit dimension factor. The far constant retains the
`(1+(2 srcLowerUnit)⁻¹)^2 R^(6-d)` dependence. The cutoff first moment is not
assumed finite, and there is no `toReal ∞ = 0` shortcut.

## Remaining obligations

This does not complete Lemma I.5.12. Open items are the near `Wt(d-4)` estimates
in the `d>8`, `d=8`, and `d=7` regimes, optimization of `R`, the first-moment
comparison, Case 3 with its logarithmic factors, and the second sum with weight
`‖y-x‖₂²`. The HD two-point bound remains a source hypothesis rather than a
canonical lattice theorem. Accordingly I.5.12 is PARTIAL, not FULL.
