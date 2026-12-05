# I.5.34: concrete transported-Brownian Green instantiation (PARTIAL)

## Proved

`Defs.lean` defines `transportedBrownianGreenKernel f hf x y` as literally
`ENNReal.ofReal (transportedGreenReal f hf (x-y))`, preserving production's
covariance Jacobian and covariance root.  It also defines an explicit comparison
constant using the Jacobian, the isotropic Green value at a unit vector, and
`(1 + ‖A‖)^(d-2)`.

`Basic.lean` proves, for `d > 2`, the pointwise global comparison
`transportedBrownianGreenKernel f hf x y ≤ ofReal C * I534.rieszKernel 2 x y`.
This is not merely local Green integrability.  The proof uses production's exact
radial identity `isoGreenReal_eq_unit_mul` and the operator-norm covariance
bound.  `isoGreenReal_zero` proves the diagonal convention separately: the heat
integrand is nonintegrable on `(0,∞)`, so the Bochner-integral representative is
zero there, matching the Riesz representative.

`Assembly.lean` proves the convolution-decay estimate for this actual kernel,
then uses the already accepted labelled bridge, exact child-swap source classes,
and source-class factorial assembly without reproving tree counting.  In
particular:

* `treeDiagram_le_brownian_of_fullyLabelled` bounds every genuine fully labelled
  non-plane source tree at the actual Brownian kernel for `d > 4`.
* `canonicalMomentDiagram_factorial_le_brownian` proves the factorial estimate
  for the exact right-hand side of (I.1.11) at that kernel.
* `exists_repeatedSourceTestMoment_factorial_bound_brownian` deduces one finite
  `C(φ)` for every order `n ≥ 1`, given an explicit candidate `N` and
  `hN : HasCanonicalMomentFormula N volume transportedBrownianGreenKernel`.
  Thus `hN` remains visible and is not manufactured by the estimate.

The source distinction is retained: Green comparison needs `d > 2`, while the
convolution/factorial estimate at `β = 2` uses `d > 4 = 2β`.

## Remaining gaps; no FULL promotion

This proves the Brownian-covariance instantiation only.  Production's actual
`stableGreenEJointDensity` currently has compact-set finiteness but no global
comparison with `rieszKernel α`; deriving that estimate from the stable density
(or establishing the same diagram bound by another route) remains open.

No canonical excursion measure is constructed.  The repeated-moment result is
therefore conditional on the explicit `hN` for the same actual Brownian kernel;
process moment data have not been transported into this predicate.  Signed
tests are also outside this nonnegative diagram component.  Consequently this
is not a whole-row FULL proof of I.5.34.

## Verification

A fresh sequential build under Lean 4.35.0 ran, for each of `Defs`, `Basic`,
`Assembly`, and `Audit`:

```
lake env lean -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true -R "$OWN" \
  -o "$OWN/.build/<name>.olean" -i "$OWN/.build/<name>.ilean" \
  "$OWN/<name>.lean"
```

The working directory for `lake env lean` was production
`.scratch/critical-lrp-orchestration`; own imports began with `LEAN_PATH` set to
`$OWN/.build`, so each downstream file used the newly built own artifact.  All
four checks passed.  Logs are `strict-Defs.log`, `strict-Basic.log`,
`strict-Assembly.log`, and `strict-Audit.log`.  The audit reports only
`propext`, `Classical.choice`, and `Quot.sound` for every substantial export.
A scan found no `sorry`, `admit`, `native_decide`, or `axiom` declaration.
