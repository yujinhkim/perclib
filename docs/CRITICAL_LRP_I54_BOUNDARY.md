# I.5.4 hydrodynamic boundary — PARTIAL, not a row promotion

## Source-faithful target and normalization

The proof of Corollary I.5.4 (arXiv:2508.18807v1, p. 54) uses two inputs:

1. the Theorem-I.2.13 upper ball-mass estimate; and
2. for `α < 2`, fixed dilation `C` with
   `E_{βc,r}|K ∩ B_{Cr}| ≥ (1/2) E_{βc,r}|K|`, followed by cutoff
   domination and `E_{βc,r}|K| ≳ r^α`.

The printed display has `r^{-2}` before the sum, but these inputs support
`r^{-d}`.  As in the accepted Case-1 package, `sourceBallMass` is the real sum
of actual uncut critical two-point values and `normalizedSourceBallAverage` is
`r^{-d} * sourceBallMass`.  No literal `r^{-2}` comparison is asserted here.

## New compiled boundary chain

The public entry is
`PercLib/CriticalLRP/Analysis/GyrationMoments/I54/BoundaryMain.lean`.
Modules `BoundaryBasic`, `BoundaryODE`, `BoundaryLower`, and `BoundaryAudit`
contain the definition, proofs, source-law transport, and full axiom audit.

* `secondWindowLimit_of_distinct` applies the production diagonal reduction to
  the actual distinct rooted four-point sum.
* `i57CaseOneODEError_tendsto_zero_of_secondWindow` proves that the explicit
  I.5.7 error tends to zero in `d = 3α` plus `Hydro`, given the actual second
  window.  No logarithmic integrability or power-saving rate is asserted.
* `exists_boundary_normalized_compact_fixed`,
  `exists_boundary_normalized_tail`, and
  `exists_boundary_exact_error_interface` retain the actual compact absolute
  continuity, a.e. derivative, measurable displayed derivative and ratio-one
  ODE interface.  The error is only proved to vanish.
* `boundary_directional_lt_of_secondWindow` proves the exact `α < 2`
  directional coefficient and regular variation from that ODE.
* `boundary_xi2sq_of_secondWindows` and
  `boundary_xi2sq_of_distinctWindows` prove the full radial limit and regular
  variation from all nonzero directions.  More sharply for I.5.4,
  `boundary_xi2sq_of_basisSecondWindows` and
  `boundary_xi2sq_of_basisDistinctWindows` use only coordinate-basis inputs.
* `exists_boundary_normalizedSourceBallAverage_lower_of_distinct` keeps
  `hsub`, `htop`, `d = 3α`, `3α < 6`, `Hydro`, and `α < 2` visible and proves
  `∃ c > 0, ∀ r ≥ 1,
    c*r^(-d+α) ≤ normalizedSourceBallAverage M r`.

This uses the production Case-2 Proposition-I.4.2 first moment.  It does not
assume I.5.7, the Case-4 higher-moment asymptotics, or the new I.1.15 tail
package.  Zero directions are handled separately in the all-direction package;
the I.5.4-specific capstone needs only basis directions.

## Exact remaining input and non-claims

The sole spatial input of the final basis capstone is, for every `i : Fin M.d`,
`DistinctSecondWindowLimit M (Pi.single i 1)`.  Its definition in
`BoundaryBasic.lean` is the actual weighted four-point sum over rooted indices
with all six pair inequalities, divided by

`r^(4α) * max(F_i(r), r^2 χ(r))`,

and required to tend to zero.  There is no finite-window substitute, invented
percolation law, absorbed D/E/F term, false two-alternative I.5.10, or
finite-cutoff conclusion.  The accepted diagonal theorem handles coincident
indices, but the distinct sum itself is not proved here.

Consequently this is a rigorous reduction to the remaining off-diagonal
I.5.7 input, not a FULL I.5.4 result and not a FULL I.5.7/I.5.2 result.
Theorem I.2.13's general upper estimate is not derived; no two-sided `≍`
wrapper, `η = 2-α` gloss, or literal defective display is promoted.

## Validation

Run `./validate.sh` from this directory.  It performs focused ordered checks
of all five modules with own root and import-matched outputs, using exactly
`lake env lean -DwarningAsError=true -DautoImplicit=false
-Dweak.linter.mathlibStandardSet=true` (plus `-j 1`, `-R`, `-o`, and `-i`).
No package-wide build is run.  Production and sibling files are read-only;
the private Lake manifest has the same Lean/mathlib pins and links back to
production dependency packages and oleans.

The final run passed on Lean 4.35.0.  `BoundaryAudit` prints axioms for every
substantial exported theorem: only `propext`, `Classical.choice`, and
`Quot.sound` occur.  There is no `sorry`, `admit`, `native_decide`, or custom
axiom in the new sources.
