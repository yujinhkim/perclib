# Proposition I.4.15 — full three-alternative assembly

## Integration and classification

Reviewed packet `.ultramath/smx7w3hjd/m1` is integrated at
`VolumeMoments/HigherMoments/I415/{Main,Audit}.lean`, with both modules imported
from `PercLib/CriticalLRP.lean`. The strict independent rebuild is recorded in
`.scratch/ongoing-validation/i415-assembly-review-focused-build.log`. All 11
exports use only `propext`, `Classical.choice`, and `Quot.sound`. The first
migrated Audit also required a module docstring under the standard-set linter;
that documentation-only issue was repaired and the strict rerun passed. The
previous failure log is retained at
`.scratch/ongoing-validation/i415-assembly-production-focused-build.log.previous`.

The **actual three alternatives** were checked separately, making this the third
new genuine FULL promotion (**43 FULL / 27 PARTIAL / 5 NOT FORMALIZED**).
The named criticality, normalized Case-3 `p2H`, uncut critical tail or near-critical
inputs, and genuine triangle/tail remain explicit. No unconditional derivation of
those inputs is claimed, nor completion of I.4.2/I.4.20/I.1.6. Case 2 is not
assigned the source's stronger power-law constant; its valid RV clause stands
independently beneath the alternative statement.


Swarm `smx7w3hjd`, member `m1`, direction `d2`.

## Status

**The full Proposition I.4.15 assembly is complete on an arbitrary normalized
`SourceModelData`, with its named criticality, first-moment, triangle-tail, and
critical-volume/near-critical inputs explicit.**

This is not a single-case wrapper. Two public capstones cover the complete
statement:

* `regularlyVarying_two_of_three_alternatives` gives regular variation of
  `r ↦ (M.cutMoment 2 r).toReal` of index `3 * M.α` in **all three** regimes:
  `d > 3α`, `d = 3α` with `(Hydro)`, and the finite-triangle regime.
* `secondMoment_asymptotic_of_sharp_alternatives` gives `A > 0` with
  `(M.cutMoment 2 r).toReal / r ^ (3 * M.α) → A` in **exactly the two regimes
  where the source asserts it**: `d > 3α`, and the finite-triangle regime with
  a logarithmically integrable open-triangle tail. No such claim is made for
  the hydrodynamic critical-dimension case.

Accordingly, **FULL for I.4.15 is defensible with this explicit named-input
scope**. It is not an unconditional derivation of the external inputs, and the
precise remaining producer obligations are listed below.

## New public results

`Main.lean` exports, in namespace `PercLib.CriticalLRP.PropositionI415`:

1. `regularlyVarying_two_of_caseThree_tail` and
   `secondMoment_asymptotic_caseThree_logTail`: general finite-triangle Case 3
   from first-moment data and the source-cited uncut critical volume tail.
2. `regularlyVarying_two_of_three_alternatives` and
   `secondMoment_asymptotic_of_sharp_alternatives`: the complete capstones
   described above.
3. `regularlyVarying_two_of_caseThree_susceptibilityBound` and
   `secondMoment_asymptotic_caseThree_of_susceptibilityBound`: the same Case 3
   conclusions with the named mean-field susceptibility bound replacing the
   volume-tail hypothesis. Subcritical finiteness and the critical tail are
   derived internally.
4. `regularlyVarying_two_of_case3HDLarge_susceptibilityBound` and
   `secondMoment_asymptotic_case3HDLarge_of_susceptibilityBound`: honest
   large-distance HD(3) specializations, deriving the finite triangle and its
   tail from the landed convolution chain.
5. `secondMoment_asymptotic_case3HDLarge_of_nearCritical_derivative`: the sharp
   HD(3) result from the explicit near-critical differential inequality. The
   complete retained dependency chain is
   differential inequality → susceptibility bound → finite-source
   two-intensity comparison → uncut critical volume tail → lower second-moment
   comparison.
6. `logIntegrable_p2ExclError_caseThree_logTail` and
   `logIntegrable_p2Ebar_caseThree_logTail`: the logarithmic-integrability
   inputs of the sharp proof for `𝓔₂` and normalized `Ē₂` themselves. The
   latter keeps exactly the two error-measurability hypotheses used by its
   lower-level interface.

Case 1 derives both normalized first-moment outputs from
`PropositionI42Source.caseOne`; the sharp Case-1 theorem therefore does not
carry `hlogH` as a separate assumption. Case 2 is closed by the completed
generalized tree-graph inequality and off-corner second-moment ODE.

## Remaining gaps and named inputs (not hidden)

* All source-level capstones retain `hsub : M.SubcriticalFiniteMean` and
  `htop : M.uncutMean M.betaCrit = ⊤` where they are actually used.
* General triangle Case 3 keeps the open-triangle tail limit `∇ᵣ → 0` for RV,
  and `Analysis.IsLogErrorFunction (fun r ↦ (M.nablaTail r).toReal)` for the
  sharp constant. This packet does not reprove the source-cited implication
  from finite triangle to vanishing tail.
* The base Case-3 wrappers keep `M.CriticalVolumeTail C` visibly, exactly as
  used by the paper for `E|K|² ⪰ (E|K|)³`. The susceptibility-bound variants
  derive it through the proved finite-source two-intensity comparison. The
  near-critical-differential variant derives the susceptibility bound but does
  not assert that differential inequality itself.
* The sharp general Case-3 theorem retains
  `hlogH : Analysis.LogarithmicallyIntegrable M.p2H`, the normalized
  first-moment error conclusion of Proposition I.4.2. This packet does not
  claim a new producer for that result from a bare finite-triangle hypothesis.
  If a future audit requires every I.4.2 input to be discharged internally,
  producing this Case-3 `hlogH` remains a producer-side task, not a missing
  second-moment estimate here.
* Only the standalone `p2Ebar` error theorem takes error measurability inputs.
  The final second-moment capstones use the off-corner measurability and AC/AE
  packages instead.

**Not claimed:** this packet does not complete Proposition I.4.2, Proposition
I.4.20, Theorem I.1.6, or any downstream result merely by using them. It also
does not derive `(Hydro)` or the open-triangle condition.

## Source-fidelity differences and safeguards

* The printed pointwise `ℓ = 3` polygon bound is false at the diagonal and is
  never assumed. The proof uses the repaired **windowed** `ℓ = 3` bound and the
  all-positive-radius `ℓ ≥ 4` bound. No original `hT3`, no original `hgap`, and
  no `p = 3, q = 0` substitute is used; the proved `(2,1)` product-gap route is
  used instead.
* The literal short-distance form of HD(3) is not silently strengthened. The
  HD wrappers use `Case3HDLarge`, which retains the large-distance estimate
  actually consumed by the convolution argument.
* Case 3 uses only the actual `nablaTail`, not an HD-only pointwise log-radial
  bound. The latter is unnecessary thanks to `TailRoute`.
* No positive power-law limit is asserted for Case 2; that would contradict
  the possible logarithmic correction discussed by the source.
* No `sorry`, `admit`, `native_decide`, custom axiom, arbitrary model
  replacement, or `toReal`-finiteness shortcut is present.

## Outputs and verification

Files:

* `Main.lean` — all public proofs.
* `Audit.lean` — `#print axioms` for every exported result.
* `Main.olean`, `Audit.olean` — independently elaborated outputs.
* `build.log` — empty: the strict Main build passed without diagnostics.
* `audit.log` — every theorem depends only on
  `[propext, Classical.choice, Quot.sound]`.

Commands, run from `.ultramath/smx7w3hjd/m1` (no package-wide build):

```bash
M=$PWD
P=$(echo /workspace/nucleus/work/projects/*/repo/.scratch/critical-lrp-orchestration)
cd "$P"
lake env lean -R "$M" \
  -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true \
  -o "$M/Main.olean" "$M/Main.lean" 2>&1 | tee "$M/build.log"

lake env bash -c '
  export LEAN_PATH="$0:$LEAN_PATH"
  lean -R "$0" \
    -DwarningAsError=true -DautoImplicit=false \
    -Dweak.linter.mathlibStandardSet=true \
    -o "$0/Audit.olean" "$0/Audit.lean"
' "$M" 2>&1 | tee "$M/audit.log"
```

Production and sibling directories were read only; no production files, pins,
workflow files, package history, or imports were edited.
