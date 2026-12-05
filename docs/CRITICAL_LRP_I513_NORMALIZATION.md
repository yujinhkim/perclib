# I.5.13 second expectation and normalized assembly

## Integration and validation

Reviewed source packets `.ultramath/smx7ffcn3/m1/{SecondExpectation,
NormalizedAssembly}` were accepted in `smx7ffcn3` after semantic review and an
independent strict rebuild. Production contains
`Analysis/GyrationMoments/I513/SecondExpectation/{Basic,Main,Audit}` and
`Analysis/GyrationMoments/I513/NormalizedAssembly/{Basic,Main,Audit}`, with all
six modules imported from `PercLib/CriticalLRP.lean`. The identifiers below are
these production namespaces. The isolated member commands are preserved below
as historical build provenance; production paths are the durable interfaces.
Logs for the independently rebuilt source and migrated production are
`.scratch/ongoing-validation/i513-normalized-assembly-review-focused-build.log`
and `.scratch/ongoing-validation/i513-normalized-assembly-production-focused-build.log`.
Both check Basic, Main, and Audit with the required strict flags. All audited
axiom reports are standard-only. The subsequent full `lake build --wfail
PercLib` and import closure passed for 2,041 modules:
`.scratch/ongoing-validation/i513-normalized-assembly-parent-build.log`.
**I.5.13 remains PARTIAL.** In particular,
the coefficients' ratio-one results are not confused with the still-open
$O((\log r)^{-2})$ coefficient-replacement error.

## Original packet report


Production base: `02feb43807cc159ad3ae2fb37bae8b8dfab7a480`.
Source checked: `.scratch/source/paper-tex.txt`, Lemma I.5.13 and its proof at
approximately lines 1967–2024 (PDF pp. 66–67). All work here concerns an
arbitrary normalized `SourceModelData` and its actual `M.cutLaw`,
`M.cutTwoPointE`, literal `apartSet`-derived expectation gaps, and spatial
moments. Production files were only read; all generated files are confined to
this member directory.

## 1. `SecondExpectation`

`SecondExpectation/Main.lean`, in
`PercLib.CriticalLRP.Orchestration.I513.SecondExpectation.SourceModelData`,
proves:

* `secondFiveArmGap_le_uNormSq_mul_secondFiveArm`: the literal directional
  `x`-weighted five-arm expectation-gap diagram is bounded by
  `ofReal ‖u‖₂² * I513.secondFiveArm`. The proof uses actual Cauchy–Schwarz and
  preserves the source `x,z,a,b,y` summation order and source-ball restriction.
* `gyrationMoment_ne_top_of_one`: finiteness of the genuine gyration numerator
  follows from
  `M2.DirectionalCovariance.gyrationMoment_eq_sum_coordinate_displacementMoment`
  and `I58MomentInputs.displacementMoment_one_ne_top_of_one`. It is not a
  definitional finiteness assertion.
* Eventual finiteness of both the Euclidean second diagram and its directional
  gap follows from the accepted analytic second-five-arm estimate.
* `exists_secondExpectationGap_error_bound`: with exactly
  `Case2HD ∨ Case3HD`, `SubcriticalFiniteMean`, and
  `M.uncutMean M.betaCrit = ⊤`, there is `C > 0` such that eventually
  ```text
  |secondLeading.toReal - secondSeparated.toReal|
    ≤ gyrationMoment.toReal *
        (‖u‖₂² * (C * r^(d+α) * (log r)^(-2))).
  ```
  There is **no diagram-finiteness premise**. All finite-real conversions follow
  proved `ℝ≥0∞` bounds; no infinite subtraction or `toReal ⊤ = 0` cancellation
  is used.

## 2. `NormalizedAssembly`

`NormalizedAssembly/Main.lean`, in
`PercLib.CriticalLRP.Orchestration.I513.NormalizedAssembly`, proves:

* `abs_sourceBall_four_sub_i58_leading_le_expectationGaps`: the exact bare
  four-term bracket has error `3 * firstFiveArmGap.toReal +
  6 * secondFiveArmGap.toReal`, replacing the old all-connected I.5.8
  majorants by the genuine I.4.12 gaps.
* `abs_normalized_deriv_secondDisplacementMoment_sub_i58_leading_le_expectationGaps`:
  the same bound for `deriv F r / (βc * |deriv M.K r|)`, given the actual
  four-term `HasDerivAt` at that radius and a positive denominator. This is a
  fixed-radius wrapper; it does not assert differentiability at an attained
  cutoff corner.
* `exists_sourceBall_four_sub_i58_leading_le_calibrated_expectationGaps`: the
  eventual bracket estimate with the exact `3Gq + 6G` budget and the two
  calibrated analytic errors. Its only remaining probabilistic inputs are the
  explicitly quantified tail estimates
  ```text
  |sum crossT3| ≤ secondFiveArmGap.toReal
  |sum crossT4| ≤ (secondFiveArmGap.toReal + firstFiveArmGap.toReal) / 2.
  ```
  The two expectation-gap finiteness facts are discharged inside the proof.
  Direction A owns these two cross-term estimates; they are not proved in this
  packet. The suffixed `_of_crossTerms` corollaries consume Direction A's now
  accepted production theorems and remove both hypotheses. In particular,
  `exists_sourceBall_four_sub_i58_leading_le_calibrated_expectationGaps_of_crossTerms`
  is the complete eventual genuine five-arm bracket estimate, and the
  corresponding fixed normalized derivative corollary needs no cross premise.
* `abs_deriv_sub_betaAbsDeriv_mul_i58_leading_le_of_crossTerms` puts the fixed
  estimate in the directly usable unnormalized form
  `|deriv F - βc|K'| * rawLeading|`.
* `exists_betaAbsDeriv_mul_sourceBall_four_sub_i58_leading_sourceError` closes
  the complete analytic normalized remainder. There is `C > 0` such that
  eventually
  ```text
  βc |K'| * |fourTermBracket - rawLeading|
    ≤ C * ‖u‖₂² * gyrationMoment.toReal * (r^(-1) * (log r)^(-2)).
  ```
  This uses Direction A's scaled first-gap theorem to absorb the polynomial
  five-arm term by the genuine I.5.11 gyration lower bound, the second gap and
  both completed cross terms, and the model's proved eventual derivative
  majorant. There are no added tail, moment, sharpness, or finiteness premises.
* The literal finite source-ball sum is identified with the accepted Riemann
  theorem in `tendsto_finiteBall_dotR_div_pow_mul_sourceBallMoment` (for
  `u ≠ 0`). No alternative ball or integral is introduced.
* Two source-normalization compatibility results are proved. Writing
  `χ = cutMoment.toReal`, `B = |B_r|`, `Q = ∑_{y∈B_r}〈y,u〉²`, and
  `I_u = ∫_B〈y,u〉²dy`, the ratios
  ```text
  βc |K'| (2 B χ) / (2α/r)                                      → 1,
  βc |K'| (χ² Q) / ((α²/βc) r^(α+1) I_u)                       → 1.
  ```
  Their exact factorizations are respectively
  ```text
  (|K'| B r^(α+1)) * (χ / ((α/βc) r^α)),
  (1+δ) * (χ / ((α/βc) r^α))² * (Q / (r^(d+2) I_u)).
  ```
  Thus the checked constants match the literal source display, including
  `2α/r` and `α²/βc`, rather than an inferred or guessed normalization.

## Explicit remaining gaps — NOT a FULL I.5.13 claim

Direction A's accepted `CrossTerms.Main` now discharges both cross-term inputs;
there is no remaining cross-term hypothesis in the `_of_crossTerms`
corollaries. The following gaps concern the final normalization and ODE only.

1. The checked derivative wrapper composes pointwise with the a.e. derivative
   supplied by `I58FinalReview`; its arbitrary-compact AC/FTC package remains
   separate. This packet does not assert a new every-radius derivative theorem.
2. Ratio-to-one coefficient asymptotics do **not**, by themselves, imply that
   replacing the two raw leading terms has error
   `O(‖u‖² gyrationMoment / (r (log r)²))`. The model's generic
   `IsLogErrorFunction` and the Riemann/chi limits are not being promoted to an
   unjustified `(log r)^(-2)` rate. A genuine coefficient-normalization error
   bound (or a different proof yielding that rate) remains necessary.
3. The complete `βc |K'| * (bracket - rawLeading)` analytic remainder is now
   proved, but replacement of `rawLeading` by the source's two displayed
   leading terms and the final normalized ODE assembly are not proved. This is
   the substantive remaining coefficient step, not a five-arm or cross-term
   gap.
4. The bracket and second expectation estimate are proved for arbitrary `u`.
   The nonzero-direction Riemann ratio is proved for `u ≠ 0`; the paper's
   unit-vector reduction, zero case, and general-`u` scaling are not assembled
   into a final ODE claim.

No `sorry`, `admit`, `native_decide`, custom axioms, replacement spatial
moments, manufactured tails/moments/sharpness, or changed production files are
used. Every `#print axioms` report contains only `propext`,
`Classical.choice`, and `Quot.sound`.

## Reproduction

Run `bash build.sh` from this directory. It performs focused sequential checks
only, with Lean 4.35.0 and exactly the required flags, suitable module roots,
and member-local outputs. It builds no package target. The final captured run
is in `final-build-output.txt`; axiom/shape reports are also retained in the
packets' `audit-output.txt` files.
