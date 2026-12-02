# `smx5l86pc`: independently checked proof packets

This record covers five accepted packets. Each was rebuilt against production at
`feecd8b27a6bd68d38c4a6e5b4af972c523ec78c`, and then as its production-qualified module.
These are component results, not five additional source-level FULL claims.

## Finite-host higher Gladkov

`HigherRouteGeometry/Assembly/NativePartition/Basic.lean` now extends the native
square/max theorem from four terminals to every finite terminal set with at least
three elements. It derives the nonempty nonroot set by cardinality, uses the exact
missing-terminal route decomposition and instantiates the actual root-free realization.
There is no residual route or realization hypothesis.

The same file defines the ordered three-nonempty-partition majorant.
Every retained split is embedded as `(A \ insert missing S, S, {missing})`; all three
joint factors are retained. The native four-terminal corollaries have constants 54 and
108, but the triple-triple-pair products are not discarded.

Neither theorem proves an infinite-lattice version or the two-alternative statement
of Lemma I.5.10.

## Directional-to-radial moments

`Analysis/GyrationMoments/DirectionalCovariance/Radial.lean` identifies the actual
ENNReal gyration numerator with the finite sum of coordinate directional moments.
It proves the corresponding real identity under coordinate finiteness, derives
finiteness from positive directional limits, and transfers `hF` to `hG` in the
`r^(2+alpha)` and `r^4 log r` normalizations.

The exact covariance limits therefore no longer need an independent `hG` premise.
The actual squared-radius conclusions retain the named first-moment asymptotic.
HD+ implies `hF`, the alpha > 2 branch and full Proposition I.5.2 remain open.

## Mixed sixth moment

`MixedSixth/RootSecondSpine` proves the new `j = 0, i = 6` class at every `Fin 15`
label. All nine walks and the global disjoint-edge certificate are retained. The
second spine splits at its landing point; the two pieces are proven disjoint from
the induced trail property. Both joint witnesses and five residual links survive.

The exact ENN evaluations, including a separate root-at-`b2` peel, give
`(E|K|^2)^2 (E|K|)^5` with no finiteness premise. This does not complete the global
coefficient assembly or Lemma I.4.16.

`MixedSixth/SevenPointCoefficient/Defs.lean` regroups the exact seven-point
realization into 840 discrete classes with all landing and hub coordinates inside
the class. It derives an unconditional cover and a finite-class ENNReal consumer.
The specializations have coefficient 840, weakened monotonically to the printed 945.

The total-mass bound for each class remains an explicit unproved premise. The 105
additional slots in `840 + 105 = 9!! = 945` are not claimed to be realized trees.
No collapsed-cover counterexample has been revived.

## Trust boundary

All independently inspected targets print only `propext`, `Classical.choice`, and
`Quot.sound`. There are no `sorry`, `admit`, `native_decide`, new axioms, finite-host
substitutes for the infinite source model, or arbitrary parameters presented as
canonical model facts.

## Joint cutoff/reduced-intensity moment limits

`MomentMonotonicity/ReducedCoefficients/JointCutoffLimit.lean` proves left
continuity of the uncut mean and a joint `(beta ↑ beta_c, r → infinity)` limit
in ENNReal. It proves convergence of the strict cutoff coefficients and the
literal sharp power-law reduced-intensity comparison at every `R ≥ 2`.
These remain meaningful at infinite endpoint mean, but imply neither subcritical
finiteness nor a finite critical endpoint.

## Scalar CRT mass bias

`LevyAnalysis/CRTLength/MassBias` evaluates the literal mass-biased mixture.
The `lambda^k` bias times the reported conditional length density is identified
with the accepted inverse-Gaussian kernel. Its integral is exactly
`oddFact k` times `gammaPDFReal (2k+1) 1`. The normalizer cancels and yields
`crtTotalLengthMeasure (k+1)` with an actual probability-measure instance.
The biased mass law and length marginal also have matching total mass.

This is the scalar normalization used in I.5.24. No CRT, reduced-tree geometry,
uniform subdivision, random distance array or integrated spatial process is
constructed, and I.5.24 remains NOT FORMALIZED.
