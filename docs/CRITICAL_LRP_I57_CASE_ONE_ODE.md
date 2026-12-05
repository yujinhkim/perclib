# I.5.7 Case 1: first remainder and normalized ODE on arbitrary normalized models

## Integration and ledger boundary

Reviewed packets `I57CaseOne/{Basic,Main,Leading,Audit}` and
`I57CaseOneODE/{Basic,Main,Core,Capstone,Zero,Audit}` from
`.ultramath/smx7u053k/m1` are integrated at
`Analysis/GyrationMoments/I57CaseOne` and `I57CaseOneODE`. The independently
reviewed companion mixed-remainder package `I57Case1Mixed` is already in
production. All ten modules are imported from `PercLib/CriticalLRP.lean`.

The original report said 18 declarations; the principal Audit logs actually
had **17**, whose independent output was checked and verified in
`.scratch/ongoing-validation/i57-case-one-ode-review-focused-build.log`.
Production adds an explicit `#print axioms` of the new nonnegative error
definition `i57CaseOneODEError`, giving 18 reports in the migrated audit.
This is a bookkeeping correction, not a proof change.

The completed mathematical scope is **Case 1 (`d > 3α`) in the compact-tail
almost-everywhere derivative/error reading**. Whole I.5.7 remains PARTIAL because
its Cases 2--4 have not been completed: a completed subcase cannot increment the
full-ledger row. The capstones do not assert attained-radius differentiability,
other regimes, I.5.2, or any percolation result beyond the stated h3α/hsub/htop
inputs. Strict proofs use only standard foundational axioms.

Production base read: `02feb43807cc159ad3ae2fb37bae8b8dfab7a480`, Lean 4.35.0.
All production and sibling trees were read-only. Sources, private build artifacts, and logs are under `.ultramath/smx7u053k/m1/`.

## Exact completed scope

**FULL for Case 1 (`d > 3α`) of Lemma I.5.7 in the compact-tail almost-everywhere derivative/error reading**, with the zero direction handled separately. This is not a claim for the other regimes or for literal differentiability at every attained radius. The whole I.5.7 row should therefore remain PARTIAL, because Cases 2–4 were not addressed. No pointwise `Tendsto` claim at nonsmooth radii is made from the a.e. statements.

The source anchors are `paper-tex.txt` lines 1677–1683 and 1832–1846. The proof uses the completed arbitrary-source I.4.2 Case 1 package and completed I.5.8 corrected compact-AC/a.e. derivative package.

### First volume-window remainder

`I57CaseOne/Basic.lean` defines, and `Main.lean` identifies with the actual cutoff integral,

```
r² * (E1Sign.connMass M r).toReal /
  (r ^ ((M.d : ℝ) + 2) * (M.cutMoment 1 r).toReal ^ 2)
```

This is the literal first ratio. Principal declarations:

- `Orchestration.SourceModelData.i57FirstVolumeWindowError_eq_lintegral`;
- `...connMass_toReal_le_three_mul_cutMoment_one_pow_five`;
- `...i57FirstVolumeWindowError_le_three_mul_chi_cube_div`;
- `...eventually_i57FirstVolumeWindowError_le_rpow`;
- `...measurable_i57FirstVolumeWindowError`;
- `...i57FirstVolumeWindowError_tendsto_zero`;
- `...i57FirstVolumeWindowError_isLogErrorFunction`;
- `...caseOne_i57FirstVolumeWindowError`.

The proof is pointwise: `connMass ≤ E|K|³ ≤ 3χ⁵`, so the printed ratio is at most `3χ³/r^d`. The normalized first-moment upper bound converts this to `O(r^(3α-d))`. The Case-1 capstone retains `SubcriticalFiniteMean` and `uncutMean M.betaCrit = ⊤` explicitly and gives the eventual bound

```
3 * (2 * (α / βc)) ^ 3 * r ^ (3α-d),
```

plus convergence to zero and `IsLogErrorFunction`.

### Exact leading coefficient normalization

`I57CaseOne/Leading.lean` proves for every nonzero `u`:

- `measurable_riemannRatioError`;
- `riemannRatioError_isLogErrorFunction_caseOne`;
- `firstCoefficientError_isLogErrorFunction_caseOne`;
- `secondCoefficientError_isLogErrorFunction_caseOne`;
- `caseOne_i57LeadingErrorPackage`.

These are the exact replacements by `2α/r` and by
`(α²/βc) * r^(α+1) * ∫_B 〈y,u〉²dy`. The proofs use only the Case-1 first-moment error, the genuine kernel error, and the actual quadratic Riemann `O(1/r)` error. They use no HD(2)/(3) or lower-gyration input from the later I.5.13 wrappers.

The mixed spatial remainder is consumed from Direction B's actual compiled declaration
`I57Case1Mixed.Orchestration.SourceModelData.isLogErrorFunction_mixedSpatialRatio_of_caseOne` in sibling `I57Case1Mixed/Basic.lean`. It was not re-proved here.

### Assembled second directional-moment ODE

`I57CaseOneODE/Basic.lean` defines `i57CaseOneODEError`. `Main.lean` proves it is an `IsLogErrorFunction`, and `Core.lean` proves `normalized_derivative_error_bound_aux`.

The main theorem is

```
exists_caseOne_normalized_secondDisplacementMoment_ode
```

For arbitrary normalized `M`, nonzero `u`, and exactly `d > 3α`, `SubcriticalFiniteMean`, and `uncutMean βc = ⊤`, it supplies a common `R ≥ 1`. On every compact tail interval it fixes a directional comparison `C` (independent of the compact window), proves the assembled error is log-integrable and tends to zero, and gives almost everywhere:

```
HasDerivAt F (βc |J'| * fourTermBracket M u r) r
|deriv F r - sourceLeading M u r| ≤ i57CaseOneODEError M C u r * sourceLeading M u r.
```

`sourceLeading` retains the literal `(2α/r)F` and
`(α²/βc) r^(α+1) I_u` constants. `sourceLeading_pos` proves its denominator is positive for nonzero `u`.

`CAPSTONE` also proves the separate `exists_caseOne_normalized_secondDisplacementMoment_ode_zero`: for `u = 0`, the genuine four-term derivative exists, the derivative is zero, and the source leading term is zero. No ill-defined zero-direction Riemann/log-error quotient is used.

All first and mixed remainders and derivative assembly are therefore present for Case 1 in this explicit corrected regularity form. The source's attained-radius derivative convention and `deriv M.K` zeros are not silently promoted to a pointwise theorem.

## Validation

Run `./build.sh`. It uses only focused `lake env lean` checks with
`-DwarningAsError=true -DautoImplicit=false -Dweak.linter.mathlibStandardSet=true`,
a member-local module root and private outputs. No package-wide build was run. It completes all of:

- `I57CaseOne/{Basic,Main,Leading,Audit}.lean`;
- `I57CaseOneODE/{Basic,Main,Core,Capstone,Zero,Audit}.lean`.

The final run succeeded. The scans found no `sorry`, `admit`, `native_decide`, custom axiom or `sorryAx`, and no definition outside `Basic.lean`. Logs are in `logs/`; audit logs are `logs/I57CaseOne-Audit.log` and `logs/I57CaseOneODE-Audit.log`.

All 18 audited declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`.

## Remaining ledger boundary

- **Direction A/Case 1:** the first remainder, coefficient normalization, and the nonzero-direction compact-tail a.e. ODE are complete in the scope above; the zero direction is proved separately and vacuously.
- **Whole I.5.7:** PARTIAL: other regimes were not touched.
- No use is made of the literal I.5.10 two-alternative counterexample, later I.5.2 results, replacement laws, finite-window substitutes, `disjSet` for `apartSet`, black-box moments, or hidden tail hypotheses.
- The next work is the literal pointwise asymptotic interpretation only in a regularity class where it is meaningful, and work on the other regimes—not a reinterpretation of the completed a.e. bounds as attained-radius derivative claims.
