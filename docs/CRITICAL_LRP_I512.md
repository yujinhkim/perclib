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
the exact cutoff first moment.

`WeightedTriangle/GtEightLimit` (independently reviewed and rebuilt from
`smx54j170/m6`) takes the actual finite-radius limit for `d>8`. First,
`tendsto_case2FarConst_atTop` proves that `case2FarConst` tends to zero.
At a **supplied** finite cutoff first moment,
`tendsto_case2FarTerm_atTop` gives convergence of the whole ENNReal far term;
there is no `0 * ∞` or `toReal ∞ = 0` conversion. The source-radius inequality
for every `R≥2r` and `ge_of_tendsto` then give
`weightedTriangleX_le_gt_eight_sourceBall_of_cutMoment_ne_top`.

The normalized first-moment asymptotic of Proposition I.4.2 is still an explicit
input `hP`. It discharges the moment-finiteness side condition using the existing
`cutMoment_one_ne_top_of_asymptotic` theorem, rather than deriving sharpness.
Finally, `weightedTriangles_le_gt_eight_sourceBall_of_asymptotic` bounds both the
original and shifted literal triangles, for `r≥2` and `z` in the source ball, by
the explicit product of `case2NearConst` and `convConst d 4 4 0 0`. This closes
the `d>8` source-radius comparison under `hHD` and `hP`; it does not discharge
those inputs or assert Case 2 when `d=7,8`.

`WeightedTriangle/NearSeven` proves the `d=7` estimate by finite
Cauchy--Schwarz, exact `Wt_sq`, translated reindexing and the lattice ball-shell
estimate. Every supported summand is contained in a constructed finite integer
box, so the bound also holds for the exact infinite ENNReal indicator family.
The bound is `ballShellConst 7 1 0 * (1+‖z‖+R)`, with an `O(R)` corollary at the
source relative scale `‖z‖ ≤ R/2`.

`WeightedTriangle/AdapterSeven`, independently rebuilt from `smx51hdph/m8`,
transfers these estimates to a general `SourceModelData M` with `M.d=7`.
Dependent model substitution transports the vertex type and all norm instances;
there is no unsupported type equality assumption. At the source-ball side
conditions the bound uses
`ballShellConst 7 1 0 * (5/4 + 1/(2*srcLowerUnit M.S)) * R`. The denominator
comes from `srcLowerUnit M.S * ‖z‖ ≤ r` and must not be silently suppressed.
The corresponding weighted-triangle estimate retains the exact far coefficient
and cutoff first moment; no finite-moment premise is added.

`WeightedTriangle/NearEight`, rebuilt from `smx51hdph/m2`, gives the critical
finite-ball estimate by exact lattice shells and harmonic sums. Cauchy--Schwarz
squares each exponent-four kernel to the actual exponent-eight weight, and a
finite filtered box supplies the exact infinite ENNReal indicator bound. General
relative-scale and `M.d=8` adapters follow by dependent model substitution. At
the source ball the retained `srcLowerUnit` denominator gives an explicit
constant times `1+log R`; the weighted-triangle corollary still has its exact
far coefficient and first cutoff moment. The marginal logarithmic-convolution
theorem is not used with hypotheses it does not satisfy.

`WeightedTriangle/Case3/{Basic,Main,Near}` (smx51hdph/m7) gives a scoped
Case-3 near/far construction. Its HD-shell premise is derived from actual
source-norm HD(3), and it proves the uncut and cutoff-inner `Wt 2 2` convolutions.
Cauchy--Schwarz and the `Wt 4 2`, `Wt 4 4` ball-shell sums yield an explicit
`R²(log(2+R))^(-3)` near bound, with the exact dimension-six adapters. The far
term retains `(log(1+R))^(-2)` times the exact first cutoff moment, without
finiteness assumptions.

**This is not the source's displayed near decomposition.** The formal window is
`1+‖z-x‖≤R`, whereas the printed Case-3 near sum uses `‖x‖≤R`. Equality of
those regions is neither assumed nor used. The subsequent
`WeightedTriangle/Case3/Comparison` proves a three-way split: the literal
`‖x‖≤R` near part, the annulus with `R<‖x‖` and `1+‖z-x‖≤R`, and the genuine far part.
The source near part is contained at `1+‖z‖+R`; the annulus is bounded by the
original `case3Near`. The two radii and both near pieces are kept distinct by
the subsequent conditioning of `Case3/Unification`; they are not collapsed.
See [the Case-3 scope note](CRITICAL_LRP_I512_CASE3.md).

## Remaining obligations

`Case3/Unification` (independently reviewed and rebuilt from `smx54j170/m8`)
now combines the literal source window, the enlarged near radius and the annulus.
With `q=1/(2*srcLowerUnit M.S)`, it proves `R≤1+‖z‖+R≤(q+2)R` and charges
both near pieces at `(1+(q+2)^2)*case3OptimizedNearConst`. It then evaluates
`R=r√log r` only for `exp 4≤r`, and the separate compatible `3R` radius on
`r≥2` with its explicit factor 9. The exact `M.cutMoment 1 r` is retained until
an explicit polynomial comparison or the normalized first-moment limit is
supplied. The eventual unshifted result has the stated positive normalization
and source positivity hypotheses, not a gratuitous finiteness assumption.
A coordinator-added corollary applies `shiftedWeightedTriangleX_eq_weightedTriangleX`
to get the same eventual estimate for the second literal triangle.

This still does not complete Lemma I.5.12. The conditional `d>8` limit and
the conditional Case-3 two-window/two-triangle comparison above are proved,
Subsequent `Case2Seven` proves the eventual $r^{M.\alpha/2}$ bound for both
triangles at dimension seven under the standalone second-HD disjunct (the actual
power-law estimate), explicit $2\le M.\alpha$, positive $\beta_c$ and the normalized
cutoff first-moment limit. `EightCompatible` uses $R=2r$ for $\alpha\le2$ and the
previous optimized radius for $\alpha\ge2$, giving both triangles an explicit
logarithmic bound for every positive $\alpha$ after taking a common upper
constant. All Case-2 dimensions are therefore covered under their declared
inputs. The canonical `hHD` and Proposition I.4.2 inputs remain open in every
regime, so no unconditional lattice theorem is inferred. The canonical `hHD` and Proposition I.4.2 inputs remain open in every regime.


`Analysis/GyrationMoments/WeightedTriangle/Shifted/Basic` subsequently defines
`shiftedWeightedTriangleX` with literal `sqEuclid (y-x)` and the same cutoff legs,
and proves it **equal** to `weightedTriangleX` using the pair equivalence
`(x,y) ↦ (y-x,z-x)` and cutoff translation invariance. Its inverse and all three
leg rewrites are checked directly; no summability or finite first moment is
needed. Both general and source-ball Case-2 corollaries therefore use identical
constants. This supplies the second sum, not a new dimension-regime estimate.

The HD two-point bound remains a source hypothesis rather than a
canonical lattice theorem. Accordingly I.5.12 is PARTIAL, not FULL.


## Radius optimization

See [the dedicated radius note](CRITICAL_LRP_I512_RADIUS.md). It records the
Case-2 factor-two radius repair at `2≤α`, the exact `R=r√log r` admissibility at
`4≤log r` in Case 3, and the explicit compatible 3R radius with factor 9 on the
full `r≥2` range. It also records the optimized d7/d8 bounds and how the standard
first-moment asymptotic supplies only eventual first-moment comparisons with
the required ENNReal/finiteness treatment. The first unscaled alpha-radius and
its compatibility with an arbitrary finite radius are not asserted. Case-3's
source-window and enlarged-radius comparison, optimized scaling and eventual
two-triangle bound are now proved under the explicit inputs described above;
this does not amount to a canonical instantiation of Lemma I.5.12.
