# Direction B: the second five-arm analytic estimate of I.5.13

## Reviewed integration

The accepted packet is `.ultramath/smx7e82y4/m2/SecondFiveArm`, independently
rebuilt before acceptance at base
`02feb43807cc159ad3ae2fb37bae8b8dfab7a480`. Its production path is
`Analysis/GyrationMoments/I513/SecondFiveArm/{Basic,Main,Audit}.lean`.
Production module names and `PercLib/CriticalLRP.lean` imports supersede the
focused isolated-source commands below. The independent source and production
validation logs are `.scratch/ongoing-validation/i513-second-five-arm-review-focused-build.log`
and `.scratch/ongoing-validation/i513-second-five-arm-production-focused-build.log`.

## Submitted packet content

The original packet directory contains a checked proof of the genuine
**`‖x‖₂²`-weighted second five-arm diagram** from the proof of Lemma I.5.13 (source PDF pp. 66–67,
extracted lines 1995–2000).  It is independent of direction A's expectation
factorization and does not assert the I.5.13 ODE.

## Principal result

`PercLib.CriticalLRP.Orchestration.I513.exists_secondFiveArm_sourceOrder_error_bound`
has exactly the following mathematical content.  For arbitrary normalized
`SourceModelData M`, under the literal hypotheses

- `M.Case2HD ∨ M.Case3HD`,
- `M.SubcriticalFiniteMean`, and
- `M.uncutMean M.betaCrit = ⊤`,

there is `C > 0` such that eventually as `r → ∞`,

```text
(∑' x, ∑' z, ∑' a, ∑' b, ∑' y,
  if y ∈ M.ball r then
    ofReal (sqEuclid x) * M.cutTwoPointE r 0 a * M.cutTwoPointE r a x *
      M.cutTwoPointE r a b * M.cutTwoPointE r b y * M.cutTwoPointE r b z
  else 0)
≤ M2.gyrationMoment M r * ofReal
    (C * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))).
```

In source notation this is

\[
D_x(r) \le C\,\frac{r^{d+\alpha}}{(\log r)^2}\,
  \mathbb E_r\sum_{x\in K}\|x\|_2^2 .
\]

The source order is `x,z,a,b,y`; only `y` is restricted to `B_r`.  All five
connection factors use the actual infinite-volume loop-safe `M.cutTwoPointE`.
The Euclidean weight is the literal `I512.sqEuclid x`.  `gyrationMoment` is
identified with the radial weighted two-point sum, not replaced by a growth
assumption.

## Declarations and proof structure

### `SecondFiveArm/Basic.lean`

Public definitions, all at the actual cutoff law:

- `weightedFiveArm M r w`: generic source-order weighted diagram;
- `secondFiveArm`: weight `sqEuclid x`;
- `secondOriginFiveArm`: weight `sqEuclid a`;
- `secondShiftFiveArm`: weight `sqEuclid (x-a)`.

Checked results include:

- `weightedFiveArm_eq_computational`: exact Tonelli permutation from the source
  order to `y,a,b,x,z` (no summability assumption);
- `tsum_two_free_rows`: evaluation of two cutoff rows using `cutTwoPoint_row`;
- `secondOriginFiveArm_eq_moment_sq_mul_triangleSum`: the `a`-weighted branch is
  `χ_r²` times the source-ball sum of `weightedTriangleX`;
- `secondFiveArm_le_origin_add_shift`: the genuine squared-length estimate
  `D_x ≤ 3 * (D_a + D_{x-a})`;
- `secondShiftFiveArm_eq_gyration_mul_moment_mul_cutTriangleSum`: the exact
  substitution `u = x-a`, with an explicit equivalence, translation
  invariance, and Tonelli, giving
  `gyrationMoment * (χ_r * ∑_{y∈B_r} cutTriangleNabla_r(0,y))`;
- `secondShiftFiveArm_le_gyration_mul_moment_mul_uncutBall`: pointwise cutoff
  domination by `BallAverage.openTriangleNabla`;
- `exists_secondOriginFiveArm_error_bound`: the pure polynomial bound
  `C r^(d+3α) (log r)^(-2)`;
- `exists_openTriangle_ballSum_case2`: for every `r ≥ 2`, the uncut triangle
  ball sum is at most `C r^6`;
- `exists_openTriangle_ballSum_case3`: for every `r ≥ 2`, it is at most
  `C r^6 (log r)^(-2)`.

The ball bounds are proved, not assumed.  The HD two-point hypotheses are
transferred to the sup norm.  The source ball is enclosed in a sup-norm ball of
radius `r / srcLowerUnit`.  Case 2 applies the lattice shell theorem at exponent
`6 < d`.  Case 3 uses `Wt 0 2 t = (1+t) Wt 1 2 t` and the admissible exponent-5
shell theorem, followed by the source-normalized logarithm comparison.

### `SecondFiveArm/Main.lean`

The analytic assembly proves:

- `exists_cutMoment_lower_data_of_asymptotic`: a positive eventual lower first
  moment comparison from the normalized first-moment limit;
- `exists_gyrationMoment_lower_case2` and
  `exists_gyrationMoment_lower_case3`: the actual I.5.11 near/far lower bounds
  at `p = 1`, respectively `r^(2α)` and `r^(2α) log r`;
- `exists_secondShiftFiveArm_case2_bound` and
  `exists_secondShiftFiveArm_case3_bound`: the full triangle/direction/spatial
  remainder with spatial factor `r^(d+α) (log r)^(-2)`;
- `exists_secondOriginFiveArm_case2_scaled_bound` and
  `exists_secondOriginFiveArm_case3_scaled_bound`: absorption of the pure
  polynomial term by I.5.11;
- `exists_secondFiveArm_error_bound` and the unfolded
  `exists_secondFiveArm_sourceOrder_error_bound`.

In Case 2, the conversion from `r^6` to `r^d (log r)^(-2)` uses eventual
`(log r)^2 ≤ r^(d-6)` and the signed-safe helper
`le_mul_log_neg_two_of_mul_log_sq_le`.  In Case 3 the logarithm is retained
exactly.  No triangle-tail decay, finite second moment, HD strengthening, or
direct-resolvent assertion is introduced.

## Audit

`SecondFiveArm/Audit.lean` prints axioms for 21 principal definitions and
theorems.  Every report
contains only:

```text
propext, Classical.choice, Quot.sound
```

There are no custom axioms and no `sorry`, `admit`, or `native_decide` in the
three source files.  `audit-output.txt` records the successful audit output.
The coordinator's independent rebuild also checked all 21 reports. The migrated
production module passes `lake build --wfail` and strict focused checking;
subsequent full-parent build/import closure passed at 2,032 modules. Logs:
`.scratch/ongoing-validation/i513-second-five-arm-production-focused-build.log`
and `.scratch/ongoing-validation/i513-second-five-arm-parent-build.log`.

## Successful focused commands

Let `P` be the production checkout and `W` be this member directory.  The files
were checked with Lean `v4.35.0` using exactly the required strict flags; no
package-wide build was run.

```bash
cd "$P"
lake env lean -R "$W" -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true "$W/SecondFiveArm/Basic.lean"
lake env lean -R "$W" -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true -o "$W/SecondFiveArm/Basic.olean" \
  "$W/SecondFiveArm/Basic.lean"
LEAN_PATH="$W:$LEAN_PATH" lake env lean -R "$W" -DwarningAsError=true \
  -DautoImplicit=false -Dweak.linter.mathlibStandardSet=true \
  -o "$W/SecondFiveArm/Main.olean" "$W/SecondFiveArm/Main.lean"
LEAN_PATH="$W:$LEAN_PATH" lake env lean -R "$W" -DwarningAsError=true \
  -DautoImplicit=false -Dweak.linter.mathlibStandardSet=true \
  "$W/SecondFiveArm/Audit.lean"
```

The additional `-R` identifies this member directory as the module root, and
`-o` preserves the two focused `.olean` files for imports by `Main` and `Audit`.

## Honest remaining gaps

This is the **second analytic diagram only**.  It does not prove either
expectation gap, the mixed cross-term diagrams, the directional cancellations,
the compact-AC derivative, the leading Riemann term, or the final I.5.13 ODE.
It does not assert that `gyrationMoment` is finite: the exported `ENNReal`
inequality is valid with the actual value, including `⊤`, and no `toReal ⊤ = 0`
inference is used.  No real-valued finite form is claimed without the required
finiteness input.  This work must not be counted as a FULL I.5.13 row.
