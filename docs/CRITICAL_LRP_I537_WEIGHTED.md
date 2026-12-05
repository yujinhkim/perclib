# I.5.37 raw weighted-measure transfer — PARTIAL

This packet addresses direction 5 for Hutchcroft, *Critical long-range
percolation I*, Lemma I.5.37 (arXiv:2508.18807v1, PDF pp. 98–99).  It is not a
FULL I.5.37 promotion.  It closes the normalization and weighted-law identity
part of the proof for arbitrary unnormalized finite measures, leaving the
actual percolation and canonical-measure inputs explicit.

The printed right-hand side contains `μ_R[ψ]` inside `N`.  As in the existing
campaign documentation, the proof-consistent reading is `μ[ψ]`; no theorem here
places an `R`-indexed object under the limiting canonical measure.

## Compiled results

### `Weighted/Basic.lean`

* `integral_eq_mass_toReal_mul_integral_normalize`: for every finite measure
  `ξ`, including zero,
  `∫ f dξ = ξ.mass.toReal * ∫ f dξ.normalize`.
* `integral_pow_normalize_eq_div`: for nonzero `ξ`, normalized moments are the
  exact raw-moment/mass ratios.  `mass_toReal_pos_of_nonzero` makes the division
  legitimate; no `0/0` convention is used.
* `ae_nonneg_normalize` and `integrable_normalize` transfer support and
  integrability to the normalized law.  `mass_toReal_eq_integral_pow_zero`
  identifies the denominator with the zeroth raw moment.
* `weightedDensityMeasure` and `weightedPushforward` construct the finite
  `X^n`-weighted law of a nonnegative scalar observable `Y` from an arbitrary
  reference measure `ρ`.  The only finiteness premise is
  `∫⁻ X^n dρ ≠ ∞`.
* `integral_weightedPushforward` proves the exact identity
  `∫ f dW = ∫ f(Y) X^n dρ`.  This removes the old packet's separate
  weighted-law integral-identity gap.
* `ae_nonneg_weightedPushforward` proves support in `[0,∞)` directly from the
  pushforward construction.

### `Weighted/Assembly.lean`

`finiteMeasure_weighted_doubleLimit` starts with raw joint-moment convergence
at both scales, for every order including zero, nonzero finite weighted laws,
and raw factorial bounds.  It derives the normalized moment-ratio convergence,
the normalized factorial bounds, all denominator limits, and the two bounded
continuous test limits for the **original unnormalized integrals**.  The fixed
scale constant `Cinner s` may depend on `s`; the outer constant `Couter` is
uniform in `s`, exactly as required by the existing Carleman/Prokhorov transfer.

`exists_sharpLevel_weightedPushforward_integral` discharges the `n = 0`
mechanism.  For bounded continuous `f` vanishing near zero, it chooses the
bounded continuous quotient test `F` and proves
`∫ F d(weightedPushforward ρ X X 1) = ∫ f(X) dρ`.
The identity uses `x * F x = f x` for every `x ≥ 0`, including `x = 0`.

## Exact remaining gaps to FULL I.5.37

The following are not proved or silently renamed as conclusions:

1. Identify the approximating, fixed-scale internal, and canonical weighted
   measures with the actual `η(R)⁻¹`-normalized percolation law, the `κ_s`
   internal law, and canonical `N`; supply their finite weighted moments.
2. Prove the actual raw joint-moment inner and outer limits from I.5.36,
   including moment finiteness and the canonical-`N` identification.
3. Prove uniformity in `R` of the fixed-`s` factorial bounds from the
   `κ_s ∈ L¹` diagrams, and the uniform-in-`s` outer factorial bound from
   I.5.34.  The present theorem uses exactly these bounds as explicit inputs.
4. Prove strict positivity of the normalizing moments for nonzero `φ` (and of
   the first moment for the `n = 0`, `φ = ψ` reduction).  The finite-measure
   normalization's zero-measure Dirac fallback is never used to evade this.
5. Assemble those inputs at `n ≥ 1`, extend bounded continuous tests from
   `[0,∞)`, and instantiate the first-weighted theorem at `φ = ψ` for `n = 0`.

Thus this packet discharges the generic raw-weighted normalization component,
not the numbered row's percolation domain or canonical-measure conclusion.

## Verification

Run `./build.sh` in this directory.  It performs only three focused checks with
`-DwarningAsError=true -DautoImplicit=false
-Dweak.linter.mathlibStandardSet=true`, private `-R`, and import-matched
outputs beside the sources.  A disposable `.scratch/deps` overlay links to the
read-only production artifacts for private imports; the script writes nowhere
in production and performs no package-wide build.

`Basic.strict.log` and `Assembly.strict.log` are empty on success.
`Audit.strict.log` reports exactly `propext`, `Classical.choice`, and
`Quot.sound` for all 12 substantial declarations.  No `sorry`, `admit`,
`native_decide`, or custom axiom occurs in the source.
