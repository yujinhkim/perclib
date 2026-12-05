# Lemma I.5.7, Case 1: the mixed spatial remainder

## Integration checkpoint

Reviewed packet `.ultramath/smx7u053k/m2/I57Case1Mixed` is integrated at
`Analysis/GyrationMoments/I57Case1Mixed/{Basic,Main,Audit}.lean`; all three are
registered in `PercLib/CriticalLRP.lean`. Its 17 axiom reports are standard-only.
Independent strict rebuild:
`.scratch/ongoing-validation/i57-case1-mixed-review-focused-build.log`.
This is a completed Case-1 component, **not** a FULL promotion of I.5.7.
The volume-window first remainder and normalized derivative/ODE assembly remain
a separate live direction. The ledger stays at 42 FULL even after this packet.

## Exact scope

## Exact scope

**FULL for the second mixed spatial remainder when `d > 3α`.** This is one
source-faithful component, **not** a claim that all of Lemma I.5.7 or its complete
asymptotic ODE is proved here.

The source is Hutchcroft, *Critical long-range percolation I*, arXiv:2508.18807v1:
`paper-tex.txt` around lines 1828--1842. For every direction `u : Fin M.d → ℝ`,
`mixedSpatialRatio M u r` is literally

```
E_r[|K| |K ∩ B_r| Σ_{x∈K} 〈x,u〉²] /
  (r^d χ(r) max { F_u(r), r² χ(r) }),
```

where all expectations use the actual `M.cutLaw r`, `χ = M.cutMoment 1 r`, and
`F_u = M2.displacementMoment M 1 r u`. The `dotR_eq_M2_dot` bridge in `Main.lean`
identifies the numerator with the exact second remainder in the I.5.8 capstone.
The zero direction is included; there is no artificial nonzero-direction premise.

Under `h3α : 3 * M.α < (M.d : ℝ)`, `hsub : M.SubcriticalFiniteMean`, and the genuine
critical uncut-mean divergence `htop : M.uncutMean M.betaCrit = ⊤`, the capstone
`isLogErrorFunction_mixedSpatialRatio_of_caseOne` proves both:

* `Tendsto (mixedSpatialRatio M u) atTop (𝓝 0)`;
* `Analysis.LogarithmicallyIntegrable (mixedSpatialRatio M u)`.

The explicit eventual majorant in `Main.lean` is

```
27 * 8 * (M.α / M.betaCrit)^3 * r^(3*M.α - M.d).
```

No I.5.10, Case 2/3, I.4.18, I.5.11, I.5.2, replacement law, finite-window model,
or black-box moment/tail assumption is used.

## Proof ingredients and declarations

* `clusterVol_sq_mul_spatialMomentENN_le`: the genuine `ℝ≥0∞` estimate
  `E(|K|² Σ〈x,u〉²) ≤ 27 χ⁴ F_u` on the original infinite cutoff law.
  This is the `n = 3`, exponent `(0,0,2)` specialization of
  `I59.weighted_labelled_sum_le`, with constant `3!! * 3^max{2,1} = 27`.
  The source's stronger first-weighted-two-point estimate in the **proof** of I.5.9
  is essential. Its weaker printed moment-shaped corollary contains
  `E(|K|² Σ〈x,u〉²)` again at this specialization and would be circular.
* `mixedSpatialRemainder_le_treeGraph`: the same bound with `|K ∩ B_r|` restored.
* `mixedSpatialRemainder_mono` and `measurable_mixedSpatialRemainder_toReal`:
  monotonicity in the configuration and in the cutoff radius, using the genuine
  edge-probability monotonicity and `lintegral_mono_of_le_of_mono`.
* `mixedSpatialRatio_le_cube_div`: after finite-real conversion and proof of a
  positive denominator, `Ratio(r) ≤ 27 χ(r)^3 / r^d`.
  `mixedSpatialRatio_le_cube_div_of_one` derives directional finiteness from the
  first cutoff moment through the existing deterministic cutoff-range estimate.
* `eventually_mixedSpatialRatio_le_rpow_of_firstMomentUpper`: no radial second
  moment rate is assumed; a one-sided first-moment upper bound gives
  `27 C³ r^(3α-d)`.
* `isLogErrorFunction_mixedSpatialRatio_of_firstMomentUpper` and `..._of_hP`:
  the same result with only the named one-sided or normalized first-moment input.
* `eventually_mixedSpatialRatio_le_caseOne`,
  `mixedSpatialRatio_tendsto_zero_of_caseOne`, and
  `logarithmicallyIntegrable_mixedSpatialRatio_of_caseOne`: source-facing wrappers.

## Focused validation and axioms

Production revision: `02feb43807cc159ad3ae2fb37bae8b8dfab7a480`, Lean 4.35.0.
Run `./build.sh` from this private member directory. It does not build the
package: it resolves the existing production `LEAN_PATH` and pinned executable
with `lake env`, then runs only the three focused files with

```
-DwarningAsError=true -DautoImplicit=false -Dweak.linter.mathlibStandardSet=true
```

and writes outputs only under this directory. `Audit.lean` prints axioms for every
model-facing and analytic capstone. Every report in `audit.log` is exactly
`propext`, `Classical.choice`, and `Quot.sound`. There is no `sorry`, `admit`,
`native_decide`, or custom axiom in the proof files.

## Remaining gap

Direction A's first volume-window remainder is intentionally not reproved here.
The present module does not assemble the a.e. I.5.8 derivative with the two
coefficient normalizations. Therefore the remaining work for full Case 1 of
I.5.7 is precisely the joint derivative/ODE assembly using this mixed package,
Direction A's first remainder and coefficient packages, and the genuine I.5.8
capstone. This module makes no claim beyond the completed mixed error component.
