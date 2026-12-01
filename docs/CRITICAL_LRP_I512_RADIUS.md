# Weighted-triangle radius optimization

Two independently rebuilt `smx52mqyn` packets optimize the already-proved
finite-radius near/far estimates. Neither makes a cut-off first moment finite
just because probability of an infinite cluster is zero, and neither treats a
source radius as automatically compatible with `R ≥ 2r`.

## Case 3: the literal radius and an explicit compatible variant

`WeightedTriangle/Case3/Radius/Defs.lean` defines
`case3OptimizedRadius r = r * sqrt(log r)` and
`case3CompatibleRadius r = 3 * case3OptimizedRadius r`.

`two_mul_le_case3OptimizedRadius_iff` proves, for every `r ≥ 2`,
$$2r\le r\sqrt{\log r}\iff 4\le\log r.$$
So the literal choice needs `exp 4 ≤ r`; that is not a projection from a
small-radius interval. The negative declaration at `r=2` explicitly checks the
failure there. On this range the logarithm comparisons yield a near evaluation
at scale `r²(log r)⁻²`, with the far coefficient `(log r)⁻²` multiplying the
untouched `M.cutMoment 1 r`.

Only if supplied the explicit comparison
`M.cutMoment 1 r ≤ ofReal(a * r^M.α)` (with `M.α=2`) does the bound become
`r^M.α(log r)⁻²` times an explicit constant. This is a real property of the
cutoff moment, not a consequence of the radius argument itself.

For all `r ≥ 2`, the **separate** compatible radius `3*r*sqrt(log r)` works. Its
near evaluation incurs exactly factor `9`, not merely a hidden implicit
constant. The moment-free and moment-comparison results are retained for the
entire paper range. `case3OptimizedFarConst` has no logarithmic factor: the
logarithms are distinguished consciously in the actual `case3FarConst`.

The normalized first-moment limit at a finite positive `κ` supplies an eventual
nonzero finite comparison `(2κ) r^M.α`; the lower half of the limit excludes
infinite cutoff moments and so prevents a `toReal ∞ = 0` shortcut. The generic
moment-comparison statement never assumes such a limit is proved automatically.
The separate `Case3HD` instantiations supply the explicit HD parameters without
pretending HD(3) itself is solved.

## Case 2: dimensions seven and eight

`WeightedTriangle/RadiusOptimization.lean` chooses `R = 2*r^(α/2)`, not the
paper's unscaled `r^(α/2)`. Under `2 ≤ α` and `r ≥ 1`, the factor two gives an
actual `2r ≤ R`. The alternative is necessary: at `α=2`, `R=r` contradicts
`R ≥ 2r` for any positive `r`. Small-radius issues for other positive α are not
ignored. `docs/SOURCE_AUDIT.md` records this auxiliary optimization issue; it
is not declared a counterexample to Lemma I.5.12 itself.

In dimension seven, the near and far terms have matching `r^(α/2)` growth with
explicit `case2NearConst`, `ballShellConst`, `case2TwoConst` and `srcLowerUnit`
factors. In dimension eight, the jointly optimized upper bound is a displayed
constant times `log r`, using separate comparisons of
`log(2*r^(α/2))` and `log r`. Nowhere do the proofs identify those logarithms.

`shiftedWeightedTriangleX_le_seven/eight_optimized_sourceBall` transfers the
same constants through the exact affine reindexing equality, so both literal
weighted triangles are covered. This is not a summability or moment-finiteness
assumption.

The eventual comparison uses production's normalized first-moment asymptotic at
rate `(M.α / M.betaCrit)`, positivity inferred from that asymptotic, and eventual
second-moment finiteness for lifting the real result to ENNReal. Without the
second-moment input, `toReal` does not justify such a lift. The eventual forms
are therefore not stronger than their actual inputs.

## Current boundary and audit status

The Case-2 radius package still admits `2 ≤ α` explicitly. It does not decide
`0<α<2` or global small-radius support for the eventual asymptotics. The
separate `GtEightLimit` module instead closes the `d>8` far term at `R→∞`,
under the explicit HD and normalized first-moment asymptotic inputs; it does
not discharge those hypotheses.

`Case2Seven` supplies the eventual d=7 power bound for both exact triangles
under the standalone power-law `Case2HD`, explicit $2\le\alpha$ and the standard
first-moment limit. `EightCompatible` supplies the d=8 logarithmic bound
for all $\alpha>0$: at $\alpha\le2$ it uses $R=2r$, not the earlier
$2*r^{\alpha/2}$ optimizer, while $\alpha\ge2$ retains that optimizer. Only after proving
both branches is a common constant taken. HD and normalized first-moment inputs
remain explicit; no canonical source input or small-radius global asymptotic is
asserted.

The separate `Case3/Unification` package
now combines the literal source window with its enlarged near radius and the
annulus, using the explicit factor `1+(q+2)^2`, and then optimizes the two near
pieces jointly. The literal and compatible radius restrictions remain visible,
including the factor 9 and the exact first-moment comparisons. Both literal
triangles use the existing translation-invariance equality. The missing
canonical HD, first-moment and scale-dependent inputs remain open; Lemma I.5.12
is not thereby promoted to FULL.
