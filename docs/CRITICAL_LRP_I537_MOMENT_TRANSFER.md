# I.5.37 analytic moment-to-functional transfer

**Status: PARTIAL. No FULL I.5.37 claim.** Production base
`02feb43807cc159ad3ae2fb37bae8b8dfab7a480`, Lean `v4.35.0`.

## Source checked

The supplied text is arXiv:2508.18807v1, PDF pp. 98--99. The target is the
`R → ∞` limit followed by the `s → ∞` limit of

```
η(R)⁻¹ E_{β_c,σ⁻¹(sR)}[ f(μ_R[ψ]) (μ_R[φ])^n ]
```

for compactly supported continuous nonnegative `φ,ψ`, `n ≥ 0`, and bounded
continuous nonnegative `f` on `[0,∞)` whose support avoids zero. The target
is the corresponding canonical-`N` functional and every internal `R` limit
exists. The printed `μ_R[ψ]` on the right is read as `μ[ψ]`, as required by
the proof; no `R`-indexed object is placed under `N` here.

## New compiled results

### `Basic.lean`

* `tendsto_probabilityMeasure_of_moment_tendsto_of_factorial`: for probability
  laws on `ℝ`, supported in `[0,∞)`, finite absolute moments of every order,
  convergence of every signed moment, and one uniform `C^k k!` bound for the
  approximating absolute moments imply weak convergence.
* `tendsto_probabilityMeasure_real_of_moment_tendsto_of_factorial`: the same
  result for a real radius tending to `atTop`, proved by sequential
  characterization rather than by substituting a finite set of radii.
* `tendsto_integral_of_moment_tendsto_of_factorial`: convergence of integrals
  of every bounded continuous real test function.
* `exists_boundedContinuousFunction_extension_of_Ici`: bounded continuous
  extension from `[0,∞)` to `ℝ` by clamping the input at zero.

The proof uses second-moment tightness, Prokhorov compactness, the production
clamping theorem for moments of subsequential weak limits, and production
factorial moment determinacy. It does not merely assume moment uniqueness.
The target factorial bound is derived from the approximating bounds and
nonnegativity by `le_of_tendsto`; it is not an additional hypothesis.

### `Assembly.lean`

`weighted_doubleLimit_of_moment_tendsto_of_factorial` applies the transfer at
both scales. It proves, for every bounded continuous `f`,

```
lim_R D(s,R) ∫ f dQ(s,R) = E(s) ∫ f dν(s),
lim_s E(s) ∫ f dν(s) = Dlim ∫ f dνlim.
```

Weak convergence is proved, not assumed. The inputs are the actual inner and
outer moment limits, integrability and support, a `Cinner(s)` factorial bound
on `Q(s,R)`, a uniform `Couter` factorial bound on the inner limit family,
and the two scalar denominator limits. Fixed-scale and outer constants are
kept separate. In particular, no uniform-in-`s` fixed-scale estimate is
inferred from the individual estimates.

`exists_sharpLevel_test` proves the source's `n = 0` mechanism. If `f` is
bounded and continuous on `[0,∞)` and vanishes on `[0,ε]`, there is a global
bounded continuous `F` such that `F x = f x / x` for `x > 0` and

```
x * F x = f x       for every x ≥ 0,
```

including `x = 0`. No atom at zero is discarded.

## Exact remaining source gaps

The results above are an analytic component, not the numbered theorem. To
instantiate them at the source law one must still supply:

1. the actual `x^n`-weighted probability laws for `μ_R[ψ]`, including
   positivity of their normalizing moments, and their joint-moment ratio
   limits from the percolation-side I.5.36/I.5.21/I.5.22 asymptotics;
2. the fixed-scale factorial bounds for those weighted laws and the uniform
   outer-family factorial bound (the fixed-scale `κ_s ∈ L¹` diagram argument
   and the source I.5.34 input are not reconstructed here);
3. the scalar `η(R)`-normalized denominator limits and the identification of
   the outer moments with canonical `N`, including its positive normalizing
   moments; and
4. the weighted-law integral identity converting `D(s,R) ∫ f dQ(s,R)` to the
   displayed percolation expectation. For `n ≥ 1` this gives the theorem once
   items 1--3 are supplied. For `n = 0`, use the `n = 1`, `φ = ψ` case with
   the sharp-level test above and the same denominator limits.

No unproved internal percolation limit, canonical-measure comparison, or
positive denominator has been promoted to a conclusion. The active I.5.34
work was not duplicated.

## Verification

Run `./build.sh` in this directory. It performs focused checks only (no
package-wide build), with the required options, private `-R`, and outputs
`Basic.olean`, `Assembly.olean`, `Audit.olean` beside their matching module
names. Logs are `Basic.strict.log`, `Assembly.strict.log`, and
`Audit.strict.log`.

`Audit.lean` prints axioms for all six substantial exports. Every report is
exactly `propext`, `Classical.choice`, `Quot.sound`.
