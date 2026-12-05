# Riesz convolution and finite diagram estimates for I.5.34

## Source and exact formal scope

The source statement of Lemma I.5.34 (supplied PDF p. 93) is an estimate on
`N[|μ[φ]|ᵖ]` for every integer `p ≥ 1`. `LevyAnalysis/I534/RieszConv/Basic.lean`
proves a diagram estimate on the explicit Riesz kernel. It does **not** construct
a canonical excursion measure or evaluate its moment through (I.1.11).

For `0 < β` and `2β < dim(E)`, the theorem `hconv_rieszKernel` proves the exact
convolution hypothesis formerly assumed in `Primitive/Final.lean`. Its kernel is
`‖x-y‖^(-(d-β))` and it maps the weight class with exponent `2(d-β)` to that
with exponent `d-β`. The witness `ENNReal.ofReal (convK ...)` is finite. The
core `lintegral_rpow_mul_decay_le` translates balls, uses exact scaling of their
locally integrable Riesz singularities, and bounds near, mixed and far regions,
including separately the small-norm region. The polynomial tails use positive
scaling and finite-dimensional volume scaling, not unproved finiteness inputs.

`diagramWeight_le_riesz` and `rootDiagram_le_riesz` specialize the primitive
subtree and root-diagram inductions with this input. `rootDiagram_le_shape`
absorbs the number of nodes using `K ≥ 1`. `diagramSum_le_riesz` sums the
prefix-code shape estimate and obtains `(p+1)(4AK²C)ᵖ`. Finally
`diagramSum_factorial_le` gives `(8AK²C)ᵖ p!`. `indicator_ball_le_decayWeight`
places a compact-ball leaf function in the weighted class.

The plane ordered-binary-tree family is a superset of the paper's unlabelled
rooted-tree class. The theorem is therefore an upper estimate with a
non-source-sharp constant, not the missing correspondence between source tree
classes or formula (I.1.11).

## Remaining source gaps

* actual Brownian or symmetric-stable Green function and its exact or dominated
  Riesz representation, with source constants and dimension ranges;
* canonical excursion measure `N`, its spatial superprocess and its moment
  formula;
* labelled source-tree correspondence and source compactly supported signed
  test-function interface;
* percolation I.5.21/I.5.22 and the associated limiting superprocess.

Consequently the ledger does **not** promote I.5.34. This release is a genuine
analytic/diagram component, not a FULL paper theorem.

## Labelled/tree and source-root extensions

The companion `LevyAnalysis/CanonicalMoment` and `I534/SourceRoot` modules now
exactly code the source non-plane labelled tree formula and specialize the
accepted Riesz induction to the root-parent Green edge. They do not change the
above boundary: candidate-`N` compliance is not canonical-`N` existence, and an
extra contour-labelling bridge remains. See
`docs/CRITICAL_LRP_I111_CANONICAL_DIAGRAM.md`.

## Verification

The member source was independently rebuilt from production base
`02feb43807cc159ad3ae2fb37bae8b8dfab7a480` under Lean 4.35.0 with
`-DwarningAsError=true -DautoImplicit=false
-Dweak.linter.mathlibStandardSet=true`. All eight member capstones reported
only `propext`, `Classical.choice` and `Quot.sound`. The independent full build
subsequently passed and `check_import_closure.py` included both new modules; no
source verification or fidelity issue was found by those compilation checks. Migration adds `module`,
`public import` and public visibility. `lake build --wfail
PercLib.CriticalLRP.LevyAnalysis.I534.RieszConv.Basic` succeeds and the production
audit rechecks those declarations with standard foundational axioms only.
