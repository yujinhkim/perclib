# Source-law radius inputs for Lemma I.5.8

`Analysis/GyrationMoments/I58RadiusInputs/Basic.lean` closes two explicit inputs
left by `I58SourceFlux`. It uses the actual arbitrary normalized
`Orchestration.SourceModelData` and its loop-safe infinite cutoff law
`M.cutLaw r = edgeMeasure (M.cutProb r)`. It does not replace the law by a
finite-window model; the finite edge sets are monotone Russo approximation
windows only.

* `measurable_windowFluxOf_cutFun` proves radius measurability for every window
  functional. The existing finite-cylinder expectation identity applies to an
  arbitrary functional, without an added positivity or monotonicity hypothesis.
* `measurable_pivotalWeightOf` proves Borel measurability of the total pivotal
  series.
* `intervalIntegrable_pivotalWeightOf_of_rightBound_le` and its unordered
  companion prove interval integrability from the incident-edge estimate and
  one finite first cutoff moment at a common right bound. The right-bound
  moment and cut-law monotonicity control the integrals uniformly on the compact
  interval. This is pointwise bounded integrability, not simply the earlier
  scalar pivotal-mass inequality.
* `exists_ae_hasDerivAt_infFlux_sMomentTrunc_of_source` supplies both `hmeasK`
  and `hboundint` to the prior generic source capstone, deriving them from the
  model error asymptotics and finite right-endpoint moment. The remaining
  hypotheses retain the actual window, monotone exhaustion, no-attained-corner
  condition and a.e.—not every-radius—derivative formulation.

## Exact limits

This packet concerns truncated `sMomentTrunc`. It does not pass to the
untruncated spatial moment `A ↑ M.V`, prove the four `(I.5.2)` remainder bounds,
perform the signed `DF` cancellation or establish its finiteness input. Those
and the final assembly remain open, so **I.5.8 stays PARTIAL**. A finite first
cutoff moment at the right endpoint remains explicit where required. The
packet does not prove subcritical sharpness, critical-moment bounds or HD+.

## Verification

The member proof was independently rebuilt using `check.sh`, which uses the
production Lean 4.35.0 environment and
`-DwarningAsError=true -DautoImplicit=false
-Dweak.linter.mathlibStandardSet=true`. The build passed and all six axiom
reports contained exactly `propext`, `Classical.choice` and `Quot.sound`.
Integration moves the six `#print` declarations to `Audit.lean`, makes the
header an ordinary Lean module and keeps the proof content unchanged.
