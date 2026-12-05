# I.5.13 cross terms: Direction A handoff

## Scope and source fidelity

Source: Hutchcroft I, proof of Lemma I.5.13, PDF pp. 66–67, production
`.scratch/source/paper-tex.txt` around lines 2000–2018. This packet addresses
only the two mixed cross-term displays. It does **not** assemble the normalized
ODE and does not claim FULL I.5.13.

Lean files:

- `PercLib/CriticalLRP/Analysis/GyrationMoments/I513/CrossTerms/Basic.lean`:
  all new definitions.
- `.../Main.lean`: proofs only.
- `.../Audit.lean`: `#print axioms` and final declaration checks.

Namespace:
`PercLib.CriticalLRP.Orchestration.I513.CrossTerms`; model results are in its
nested `SourceModelData` namespace.

## Reviewed production integration

The coordinator accepted `.ultramath/smx7ffcn3/m2` at cross-term scope after
reviewing the complete source and proof and independently rebuilding it at base
`02feb43807cc159ad3ae2fb37bae8b8dfab7a480`. Production contains these same
modules and imports all three from `PercLib/CriticalLRP.lean`. All 30 audited
exports use only `propext`, `Classical.choice` and `Quot.sound`; no forbidden
proof construct was found. The isolated source check used a compiled-module
mirror after an initial root-only loading configuration failed without
elaborating the submission; this was corrected and the check then passed.
Production focused logs:
`.scratch/ongoing-validation/i513-cross-terms-review-focused-build.log` and
`.scratch/ongoing-validation/i513-cross-terms-production-focused-build.log`.
The subsequent full parent `lake build --wfail PercLib` and import closure also
passed for 2,035 modules:
`.scratch/ongoing-validation/i513-cross-terms-parent-build.log`.
No ODE or FULL promotion follows from this packet.

The input is an arbitrary normalized `SourceModelData M`, with its literal
`M.ball r`, `M.cutLaw r`, and `M.cutTwoPointE r`. The signed terms are the
existing `I58Covariance.crossT3` and `crossT4`, hence the independent products
have already been removed by the checked odd-cancellation interfaces. No
finite-window law or replacement cutoff is introduced.

## Genuine I.4.12 covariance gap

`ofReal_abs_cutCov_le_fiveArmCore` proves, for every triple,

```text
ENNReal.ofReal |cutCov M r x y z| ≤ fiveArmCore M r x y z.
```

The sign comes from the separated-product comparison, while the upper gap is
the literal `apartSet` Lemma I.4.12 from `ExpectationGaps`. The proof does not
use the old `pairAllSet` all-connected majorant. Its real/`ENNReal` conversion
handles an infinite five-arm kernel separately and never subtracts infinities.

Unsigned AM–GM then gives the global absolute bounds

- `tsum_ballWeight_absCrossT3_le_crossT3FiveArmGap`;
- `tsum_ballWeight_absCrossT4_le_crossT4FiveArmGap`.

These are bounds on the absolute sums of the actual signed covariance
summands, not redefinitions of the signed terms by their majorants.

## Exact relative-arm identification

`relativeFiveArmGap_eq_source_order` writes the `q(z-y)` diagram in the source
order `x,z,a,b,y`. `relativeFiveArmGap_eq_secondFiveArmGap` proves **equality**
with the completed `q(x)` second five-arm gap. The equivalence is

```text
(x,z,a,b,y) ↦ (z-y, x-y, b-y, a-y, -y).
```

It is involutive, translates and swaps the two H-junctions, and uses only
cutoff translation/symmetry and `ballWeight_neg`. Tonelli alone justifies all
sum permutations; no summability is assumed. Consequently
`crossT3FiveArmGap_eq_secondFiveArmGap` reduces T3 exactly to the completed
second diagram. T4 is half the sum of the completed second and first diagrams.

## Analytic calibration and real summability

`secondFiveArmGap_le_uNormSq_mul_secondFiveArm` applies actual
Cauchy–Schwarz to obtain the explicit factor `I58.uNormSq u`.
The accepted second analytic estimate therefore gives
`exists_secondFiveArmGap_error_bound`, with no extra sharpness, tail, or
finite-moment premise.

`exists_firstFiveArmGap_scaled_error_bound` absorbs the first pure polynomial
term by the genuine I.5.11 lower gyration comparison. Case 3 weakens only the
proved lower factor `log r` using `1 ≤ log r` eventually.

`gyrationMoment_ne_top_of_one` uses
`M2.DirectionalCovariance.gyrationMoment_eq_sum_coordinate_displacementMoment`
and the checked finite displacement moments supplied by one finite cutoff
first moment. This is genuine finiteness of the spatial moment, not a new
definition or a `toReal ⊤` shortcut.

The final theorems, under exactly `M.Case2HD ∨ M.Case3HD`,
`M.SubcriticalFiniteMean`, and `M.uncutMean M.betaCrit = ⊤`, are:

- `exists_crossT3_error_bound`;
- `exists_crossT4_error_bound`.

Each supplies `C > 0` and eventually bounds the absolute finite source-ball sum
of the corresponding actual signed cross term by

```text
I58.uNormSq u * ((M2.gyrationMoment M r).toReal *
  (C * (r^(d+α) * (log r)^(-2)))).
```

The finite conversion lemmas
`abs_sum_crossT3_le_toReal_crossT3FiveArmGap` and its T4 analogue are separate.
They require a finite analytic majorant, and the final theorems discharge that
requirement from the normalized first-moment asymptotic and gyration
finiteness. Thus the real signed double sums are controlled only after real
summability is established.

For Direction B's normalized wrapper,
`abs_sum_crossT3_le_toReal_secondFiveArmGap` and
`abs_sum_crossT4_le_toReal_half_second_add_first` expose the fixed-radius raw
forms directly: the latter has the literal factor `(second.toReal +
first.toReal)/2`, with separate second- and first-gap finiteness hypotheses.

## Honest remaining gaps

- The final normalized I.5.13 ODE, its leading Riemann coefficient, derivative
  assembly, and regime conversion are Direction B's work and are not asserted
  here.
- This packet does not discharge Direction B's separate real second
  leading/separated expectation-gap theorem, although it supplies the analytic
  directional second-gap bound and gyration finiteness needed there.
- Constants are explicit but not optimized; no tail decay, moment identity,
  sharpness assumption, or critical divergence is manufactured.

## Verification

Production was used read-only. A symlink mirror of its compiled modules is in
this member's `.scratch/build`; the three new objects alone are written there.
With `P` the production checkout, `W` this member directory, and
`B="$W/.scratch/build"`, the focused checks are:

```bash
cd "$P"
LP=$(lake env printenv LEAN_PATH)
lake env env LEAN_PATH="$B:$LP" lean --root="$W" \
  -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true \
  -o "$B/PercLib/CriticalLRP/Analysis/GyrationMoments/I513/CrossTerms/Basic.olean" \
  "$W/PercLib/CriticalLRP/Analysis/GyrationMoments/I513/CrossTerms/Basic.lean"
# Repeat for Main.olean, then check Audit.lean without -o.
```

No package-wide build was run. See `basic-check.log`, `main-check.log`, and
`audit-output.txt` for the independent checks. No `sorry`, `admit`,
`native_decide`, or custom axiom is present.
