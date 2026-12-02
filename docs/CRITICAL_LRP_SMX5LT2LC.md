# Source-fidelity packets from `smx5lt2lc`

The coordinator independently reviewed every packet described here. Production
integration uses standard foundational axioms only; no `sorry`, `admit`,
`native_decide`, or additional axiom is permitted.

## Definitions I.1.3, I.1.5, I.5.1

`Orchestration/SourceFidelity/DefinitionsAudit.lean` confirms three source-definition
promotions. It proves the exact integral form of the source cutoff, packages strict
reduced-coefficient pointwise and increasing-event law domination, exposes the four
HD+ alternatives, verifies nonvacuity, and checks arbitrary-norm normalization.
Finite subcritical cluster means remain an independent input, not a hidden premise
of the cutoff definition.

## Corrected Karamata analysis

`Analysis/KaramataSource.lean` derives eventual constant sign from regular
variation by comparing arbitrary radii through a large dyadic scale. It also
derives interval integrability on a sufficiently large tail. These proofs remove
the old unnecessary eventual-positivity theorem premise.

For alpha < -1, the negative-index tail is genuinely integrable above a derived
finite threshold and has the corrected ratio limit `-1/(alpha+1)`. The primitive
for alpha > -1 has the matching reciprocal limit above a similar threshold.
`Analysis/KaramataGlobal.lean` exposes the fixed from-one primitive and finite
tails at every positive radius under explicit early local integrability.

The old unnecessary positivity premise is gone, but **I.2.10 remains PARTIAL**.
The paper prints the wrong tail denominator `1-alpha`, and its RV definition
alone does not ensure early integrability. A piecewise function with an
`(x-1)^(-2)` singularity near one and an exact power late tail supplies the
accompanying source counterexample. The corrected theorem is not advertised as
the false literal printed statement.

## Full-covariance Brownian clock derivative

`BrownianStoppedDensity/CovarianceClock.lean` proves clock derivative
`2*(rho*rho)` at unit rate in every nonzero point, for every positive-definite
matrix covariance. The determinant-normalized linear transport preserves
convolution, and the differentiated function is an actual density of the
exponential-Gaussian stopped law. This is a genuine analytic component of
Proposition I.5.30, not its stable branch or the full tree recurrence.

## Arbitrary-norm displacement absolute continuity

`LevyTransition/SourceNorm/Basic.lean` constructs the literal source layer-cake
Levy density, computes homogeneous moments, and proves infinite activity,
symmetry, and the Levy L2-and-one integrability condition when `0 < alpha < 2`.
The radius is `M.S.rho` composed with the canonical identity equivalence, not an
isotropic replacement.

The proof uses an independently verified finite-splitting criterion. Exact
convolution transport confines a Haar-null set's possible mass to the zero-jump
atom, whose weight tends to zero under increasing splitting mass. It integrates
positive-time absolute continuity through the actual Exp(1) clock without
allowing the zero-time Dirac law.

In the Gaussian branch, any supplied positive-definite covariance has the
matching exponential-Gaussian characteristic function and absolute continuity.
These results establish Lemma I.5.17. They do not prove a Levy path law, a CRT,
canonical cluster covariance, or any rescaled cluster convergence.
