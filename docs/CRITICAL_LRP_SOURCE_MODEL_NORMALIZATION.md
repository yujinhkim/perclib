# Source-model row normalization and finite replay KL

`Orchestration/SourceModelRowSum.lean` proves the incident-weight conditions of the
long-range model directly from the fields of every `SourceModelData`. It does not add a cutoff
kernel or a surrogate positive-loop model.

## The summability proof

The derivative's logarithmic-error expression gives $|K'(r)| \le 2r^{-d-\alpha-1}$ eventually.
This upgrades the defining identity $K(r)=\int_r^\infty |K'|$ into a tail estimate proportional
to $r^{-d-\alpha}$. The non-integrable branch is also treated explicitly: Lean's
`MeasureTheory.integral_undef` makes the integral zero, which satisfies the same estimate. No
additional integrability hypothesis is inserted into the model.

For the lattice sum, small Euclidean radii do not matter. Every nonzero lattice point has radius
bounded below uniformly by the source norm. Between that lower radius and the tail threshold the
proof uses antitonicity; beyond it, it uses the power bound. Summability then follows by domination
by the established lattice power $\|z\|_\infty^{-d-\alpha}$.

`kernel_row_summable` gives summability at every vertex. Translation invariance identifies the
common total with the origin profile, and `exists_incidentTotal` produces a real $A\ge0$ independent
of the vertex. No claim is made that this general coefficient equals one or is positive.

`weightAtE_kernel_eq_ofReal_source` identifies that real total with the exact unordered-pair
incident weight already proved in `IncidentWeight`. The source's
[Theorem 1.3 normalization](https://arxiv.org/html/2106.06400v3), where the incident total is one,
is not conflated with this model-dependent coefficient.

## Application and explicit witness

`SourceModelData.kernel_clusterTail_nonneg` composes this result with `AdaptivePlan/NonnegKL`.
The finite, capped cluster-replay KL inequality therefore holds from an arbitrary
`SourceModelData` only (plus its explicit intensities, cap, root and answer depth). No strict
positivity premise on loop edges survives.

`Orchestration/ModelWitness/IncidentRowSum.lean` makes the total explicit for the normalized
power-law witness in any positive dimension and for any $\alpha>0$:
$$A=\frac{2^{-d-\alpha}}{d+\alpha}\sum'_z\|z\|_\infty^{-d-\alpha}.$$
A unit lattice vector gives positivity, while summability was already established. This explicit
constant is used to instantiate the canonical revealment budget without an extra incident-weight
premise. The one-dimensional example in `AdaptivePlan/NonnegKL` is another non-vacuity check, not a
substitute for the paper's high-dimensional regimes.

## Boundary

These are finite replay and capped-budget results. They do not supply the lower-intensity cluster
mean, identify a cap-supremum with an infinite-exploration KL, or prove the source's untruncated
critical comparison and $n^{-1/2}$ tail. Nor do they calibrate every general incident total to the
source's unit normalization; such a calibration needs either an explicit value or an admitted and
verified rescaling.
## Positivity and unit normalization

`Orchestration/SourceModelPositivity` subsequently proves that the common incident total is
strictly positive, not merely nonnegative: eventual positivity of the radial profile implies some
lattice point carries positive weight. After division by this total, the row sum is exactly one.
The division and rescaling identities are proved, but a full construction of every scaled model
instance is a separate declaration, not inferred from scalar algebra alone.

## Configuration-law transport and the model tail

`Orchestration/SourceNormTransport` proves equality of actual long-range measures under the
nonzero division normalization, including loop-zero kernels and the intensity-zero boundary
checks. It does not claim that the source's special error function survives rescaling.

`ClusterTailNorm.theorem13_tail_comparison_at_source` combines the all-time revealment bound with
this model's explicit origin row sum. Its premises are the source data, positive ordered
intensities and $1\le n$; the coefficient is the unnormalised $4A/\beta_1$ rather than the unit-
normalized $4/\beta_1$. This does not supply a finite lower-intensity susceptibility or the
critical tail. The layer-cake and Markov estimates needed for that application remain explicit
inputs of the subsequent susceptibility corollary.
