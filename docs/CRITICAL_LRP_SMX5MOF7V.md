# Distinguished displacement definitions from `smx5mof7v`

`LevyTransition/SourceNorm/Displacement/Defs.lean` forms the actual two branches
of Definition I.5.16. `Basic.lean` and `Trace.lean` prove their source
characterizations.

## Scale

`sourceScaleE M r` is `ENNReal.ofReal r` when alpha < 2, and the extended
nonnegative square root of `xi2sq M r` when alpha >= 2. Consequently an infinite
gyration numerator is not silently converted to real zero.

## Displacement regimes

A stable regime contains only `alpha < 2`. It has no arbitrary Gaussian
covariance. Its displacement law is the explicit Exp(1) mixture of the
fixed-time source-norm Levy laws, with the exact source characteristic function.

A `SourceGaussianRegime` supplies alpha >= 2, its covariance matrix Sigma,
`Sigma.PosDef`, eventual finite gyration moments, and convergence of the actual
normalized cutoff covariance matrices to that same Sigma. Its displacement law
is the explicit exponential-Gaussian mixture for that matrix, not an isotropic
substitute or an arbitrary witness from an existence theorem.

`sourceGaussianRegime_covariance_unique` proves uniqueness of the covariance
limit. `Trace.lean` additionally proves `Sigma.trace = 1`. Positive-definiteness
forces nonzero limiting trace, hence the actual gyration normalizer is
eventually nonzero as well as finite. This preserves the source normalization.

## Full characterization

The characterization proves exact characteristic functions, uniqueness of laws
with those functions, symmetries, absolute continuity, and the equality
`volume.withDensity kappa = displacementLaw` for the canonical RN derivative.
The statements use only `propext`, `Classical.choice`, and `Quot.sound`.

Definition-level formation is complete for these source inputs, so **I.5.16 and
I.5.17 are FULL** in the formal ledger. In particular, the Gaussian branch does
not choose an arbitrary positive-definite matrix to force that classification.

This is not an instantiation of the Proposition-I.5.2 covariance limit from
abstract model data, and it is not the rescaled uniform-cluster convergence
asserted by Proposition I.5.14. Nor is it the integrated-superprocess limit of
Corollary I.5.22. Those remain separate open results. The completed definitions
do not depend on them and are not substituted for them.
