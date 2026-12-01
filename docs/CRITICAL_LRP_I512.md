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

## Dimension-regime estimates

`WeightedTriangle/NearGtEight` proves real summability of the literal product of
two `Wt (d-4) 0` kernels for `d>8`, bounds its sum by the explicit production
`convConst d 4 4 0 0`, and applies that bound to `case2Near` for every `R` and
translate `z`. Its weighted-triangle corollary still includes the far term and
the exact cutoff first moment; no infinite-radius limit is asserted.

`WeightedTriangle/NearSeven` proves the `d=7` estimate by finite
Cauchy--Schwarz, exact `Wt_sq`, translated reindexing and the lattice ball-shell
estimate. Every supported summand is contained in a constructed finite integer
box, so the bound also holds for the exact infinite ENNReal indicator family.
The bound is `ballShellConst 7 1 0 * (1+‖z‖+R)`, with an `O(R)` corollary at the
source relative scale `‖z‖ ≤ R/2`. The adapter from a general `M.d=7` source
model to these `Fin 7 → ℤ` statements remains to be written.

## Remaining obligations

This does not complete Lemma I.5.12. Open items are the `d=8` logarithmic near
estimate, the general `M.d=7` adapter, optimization of `R`, the first-moment
comparison and far-term argument, and Case 3 with its logarithmic factors.

`Analysis/GyrationMoments/WeightedTriangle/Shifted/Basic` subsequently defines
`shiftedWeightedTriangleX` with literal `sqEuclid (y-x)` and the same cutoff legs,
and proves it **equal** to `weightedTriangleX` using the pair equivalence
`(x,y) ↦ (y-x,z-x)` and cutoff translation invariance. Its inverse and all three
leg rewrites are checked directly; no summability or finite first moment is
needed. Both general and source-ball Case-2 corollaries therefore use identical
constants. This supplies the second sum, not a new dimension-regime estimate.

The HD two-point bound remains a source hypothesis rather than a
canonical lattice theorem. Accordingly I.5.12 is PARTIAL, not FULL.
