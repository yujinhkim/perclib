# I.5.7: uniform four-regime conditional assembly

The coordinator checked the source's static display (I.5.13), the main
positive-tail/almost-everywhere interface and the zero-direction handling, then
independently rebuilt all five modules with ten standard-only axiom reports.
The accepted corrected-scope FULL promotion keeps `DirectionalGyrationLower`
and the Hydro `DistinctSecondWindowLimit` as explicit named gap inputs; neither
is proved canonically, and the stronger coefficient-rate step is not assumed.

## Outcome and ledger recommendation

**Recommendation: FULL at precisely the conditional and corrected scope below,
not unconditional canonical-model instantiation.**

`I57Uniform/Main.lean` proves one common capstone for every alternative of the
actual `Orchestration.HDplus` predicate, for each fixed nonzero direction. It is
not a one-window theorem or an abstract ODE solver. A second capstone proves the
source's logarithmic-error clause on the first three regimes. The main theorem
has only the following non-definition inputs:

* `M.SubcriticalFiniteMean` and `M.uncutMean M.betaCrit = ⊤`, the existing named
  phase-transition inputs used by the predecessor packages;
* for an HD(2)/HD(3) branch only, `DirectionalGyrationLower M u`;
* for the marginal-Hydro branch only, the genuinely pairwise-distinct
  `I54Boundary.DistinctSecondWindowLimit M u`.

`DirectionalGyrationLower` is a new, narrowly scoped input interface for the
source's inline display (I.5.13) in the proof of I.5.7: eventually
`c * gyrationMoment.toReal ≤ displacementMoment.toReal` for some `c > 0`. It is a
static moment comparison, with no derivative or ODE clause, and is genuinely
narrower than I.5.7. The eventual domain is the same corrected large-radius
convention as I.5.11/I.5.13. The source states the comparison up to constants
for unit vectors; scaling supplies the fixed-direction arbitrary-constant form
used here. This input is **not proved** by this packet. The Hydro window input
is also **not proved**, and no global-volume replacement is used.

Accordingly this is a substantive conditional assembly under the explicit
conditional-assembly policy. It does not claim canonical production of either
remaining input, final unconditional model instantiation, or the source's
stronger unproved coefficient-rate assertions.

## Exact compiled statements and source mapping

Main exports in namespace `PercLib.CriticalLRP.I57Uniform`:

* `exists_i57_exact_error_interface_of_HDplus`: selects all four alternatives of
  `HDplus M`. It returns `R > 0`, measurable `δ` and `f'`, `δ → 0`, compact
  absolute continuity of the actual real second directional displacement
  moment on every `[R,b]`, genuine `HasDerivAt ... (f' x) x` almost everywhere
  on `[R,∞)`, global `f' = (1-δ) * sourceLeading`, and
  `f' / sourceLeading → 1`. Here `sourceLeading` is the production literal
  `(2α/r)F_u + (α²/β_c)r^(α+1)∫_B〈y,u〉²dy`. The derivative representative is
  precisely the measurable tail interface already used by the accepted Case-1
  and Hydro packages; it does not assert two-sided differentiation at attained
  cutoff corners.
* `forall_i57_exact_error_interface_of_HDplus`: the same capstone with the two
  conditional gap inputs universally quantified over nonzero directions.
* `exists_i57_logError_interface_of_HD`: on `HD M` (Cases 1, 2, 3), strengthens
  `Measurable δ ∧ δ → 0` to the genuine `Analysis.IsLogErrorFunction δ`, while
  retaining the same tail, AC, a.e. derivative, and ratio-one clauses. Case 4
  correctly receives no logarithmic-integrability assertion.
* `exists_hd_exact_error_interface`, `exists_hd_normalized_tail`, and
  `exists_hd_sourceLeading_log_bound`: the substantive HD(2)/HD(3) assembly.

Case 1 consumes `I52CaseOne.exists_caseOne_exact_error_interface`. Case 4 first
turns the pairwise-distinct input into the existing `SecondWindowLimit` through
`I54Boundary.secondWindowLimit_of_distinct`, then consumes
`exists_boundary_exact_error_interface`; this preserves the accepted Hydro
volume/mixed/diagonal route and its retained-term caveat. Cases 2 and 3 consume
`I513.LogErrorCorrection` and the actual I.5.8 AC/a.e. interface.

The zero direction is intentionally kept separate, as in the source and all
reviewed predecessor packages. Existing production theorem
`I57HydroVolume.SourceModelData.exists_normalized_secondDisplacementMoment_ode_zero`
already proves, from only `hsub` and `htop`, that the genuine four-term
derivative and `sourceLeading` vanish almost everywhere on the same compact-tail
corrected domain. This packet neither duplicates nor weakens that result.

## New HD absorption, and what is not assumed

The accepted corrected I.5.13 package bounds the four-term derivative against

`(1+E₁)A + (1+E₂)B`

by `C‖u‖²G r⁻¹(log r)⁻²`, where `A+B` is the literal I.5.7 leading sum. The new
`normalized_error_of_multiplicative_bound` keeps both normalization defects
multiplicative. From `cG ≤ F_u` it proves that the five-arm remainder is at most
a constant times `(log r)⁻² A`, and hence obtains

`|F' - (A+B)| ≤ (|E₁| + |E₂| + K(log r)⁻²)(A+B)`.

`isLogErrorFunction_log_rpow_neg_two` proves the required integrability of the
last profile. Existing theorems supply logarithmic errors `E₁,E₂`. In
particular, the packet does **not** assume the rejected generic inference from
logarithmic integrability to an `O((log r)⁻²)` coefficient rate, and does not
discard the `r^(2-α)` factor from the older lossy route.

## Fidelity, limitations, and validation

* Regimes are the actual source `HDplus`: `d>3α`; `d>6` with the power two-point
  bound; `d=6, α=2` with the logarithmic two-point bound; and
  `d=3α<6` with `Hydro`.
* Quantifier order is explicit. Constants and the tail may depend on the model,
  fixed direction, and supplied hypotheses, as the source permits.
* No every-radius or every-attained-corner derivative is claimed. There is no
  uniform-in-direction assertion.
* The stronger printed I.5.13 squared-log coefficient replacement remains
  unproved and is not needed for this multiplicative-error absorption.
* No `sorry`, `admit`, `native_decide`, global/custom axiom, target-renaming
  hypothesis, finite-window proxy, or global-volume substitute occurs.

Run `./validate.sh` from this member directory (optionally set `PRODUCTION`).
It performs only the five ordered focused checks with own `-R`, import-matched
`.olean` outputs, and exactly
`-DwarningAsError=true -DautoImplicit=false -Dweak.linter.mathlibStandardSet=true`.
The exact final output is `validation.log`. `I57Uniform/Audit.lean` audits every
substantial new export; all ten reports contain only `propext`,
`Classical.choice`, and `Quot.sound`.
