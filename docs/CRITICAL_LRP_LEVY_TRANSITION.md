# Fixed-time Lévy laws and exact `Π_λ` scaling

`LevyAnalysis/LevyTransition/{Basic,Scaling,TreeAdapter}.lean` was accepted and
independently rebuilt from `smx51hdph/m6` at production base `48c5a9ad`.
It is a substantive object construction for the `0<α<2` source family, with
separate explicit gaps in absolute continuity and path space. It is not a claim
that Lemma I.5.17, Proposition I.5.30, their derivative identity (I.5.43), or
the percolation scaling limit is complete.

## Constructed fixed-time laws

For a finite symmetric jump measure `ρ`, `compoundPoisson t ρ` is
$$\sum_{k\ge0}\frac{e^{-t\rho(E)}t^k}{k!}\,\rho^{*k}.$$
The module proves probability mass one and characteristic function
$\exp(-t\,\operatorname{levyPsi}(\rho,u))$. For a general symmetric Lévy measure
with finite $(\|x\|^2\wedge1)$ integral, the same small-jump restrictions as in
production `Dispersion.lean` produce explicit compound-Poisson approximants.
Convergence of characteristic functions and Lévy continuity imply tightness.
Compactness selects a genuine limiting `ProbabilityMeasure E` with the stated
characteristic function. A choice from that actual existence theorem defines
`levyTransition`; there is no conclusion-shaped law or scaling hypothesis.

Fourier uniqueness gives the zero-time Dirac law and the convolution semigroup.
For the literal production `PiOne` and `PiLam`, the explicit construction is
$$L^\lambda_t\stackrel{d}=\lambda L^1_{\lambda^{-\alpha}t}.$$
Its characteristic exponent is proved to be exactly
$\exp(-t\,\operatorname{levyPsi}(\Pi_\lambda,u))$, and any probability law with
that characteristic function equals the constructed dilation. This is the
fixed-time source generator—not a stable-mass projection, Dirac lift, or
branching surrogate.

## RN representatives and exact scaling

The RN representative `piOneDensity` and its explicit dilation `piLamDensity`
use the factor `λ^{-finrank}`. A direct Haar substitution proves the pointwise
identity
$$p^1_t(x)=\lambda^d\,p^\lambda_{\lambda^\alpha t}(\lambda x),$$
where the $p$ objects are the chosen RN representatives and real negative times
are consistently clipped to zero. The coefficient `λ^d`, not `λ^{-d}`, appears
on the right. These representatives then instantiate production's generic
stopped-clock and arbitrary-tree spatial scaling, preserving `λ^{d-α}`,
`-p-αk`, the monotone edge order and every coordinate monomial.

## Zero-time obstruction and older interfaces

The identity `piOneDensity_eq_piLamDensity` needs no absolute-continuity
premise: it is an algebraic property of these chosen representatives. But the
corresponding `withDensity` theorems correctly require
`hAC : ∀t, piOneTransition t ≪ μ`. The all-times version of this premise is actually impossible at zero:
`LevyTransition/AbsoluteContinuity` proves `levyTransition_zero = dirac 0` and
`not_forall_piOneTransition_absolutelyContinuous`. Haar singleton mass is zero.
It also computes the exact finite-activity Poisson zero atom and proves Haar-AC
of the off-zero part and every positive convolution power, without promoting AC
across an infinite-activity weak limit. The positive-time variants
`withDensity_piOneDensity_of_pos` and `withDensity_piLamDensity_of_pos` instead
use only `t ≠ 0` and positive real time. The positive-time variants were previously conditional on this `hAC`, which is
now proved below by Fourier inversion; the impossible all-times version is not
revived. Their algebraic scaling and exact RN identity are established. This is a defect in my previous auxiliary
all-times interface, not in the paper's positive-time statements.

Existence of a density of the exponentially stopped
law alone would not supply this stronger, fixed-time premise.

No càdlàg path-space measure, process construction or joint finite-dimensional
laws are built from the fixed-time convolution semigroup. No `κ` density
regularity, differentiation under the time integral, derivative identity
(I.5.43), or full I.5.30 process model follows merely from marginal
characteristic functions. Those remain open analytic steps.

## Coercive characteristic-exponent estimates

`LevyTransition/Coercive/Basic.lean` (independently reviewed and rebuilt from
`smx54j170/m3`) supplies a genuine analytic fragment on the actual
`PiOne/PiOneTransition` family for `0<α<2` on a nonzero finite-dimensional real
inner-product space with an arbitrary additive Haar measure. Near the origin it
compares the literal truncated density with the stable-power density and uses
the exact homogeneous-ball integral. With `d = finrank ℝ E`, for `‖u‖≥2`,
$$C \|u\|^\alpha J \le \operatorname{levyPsi}(\Pi_1,u),\qquad
C = \frac{2}{\pi^2}\,\frac{\alpha}{2(d+\alpha)}\,\frac{2+d}{2-\alpha},$$
where `J = piOneAngularMoment μ` is the unit-ball quadratic angular moment.
Linear isometries and Haar uniqueness prove `J` direction-independent; the
moment is proved finite and strictly positive.

The theorem `norm_charFun_piOneTransition_coercive_uniform` then bounds the
fixed-time characteristic modulus by `exp(-t C‖u‖^α J.toReal)`. It also proves
exact modulus `exp(-t·levyPsi)` and strict modulus below one at positive time
and every nonzero frequency. These are high-frequency, source-specific estimates.
**They do not prove absolute continuity.** Global Fourier integrability and a
measure-level inversion/uniqueness argument is still required; no weak-limit AC
claim, density regularity theorem or càdlàg process is inferred here.

## Global integrability and measure-level inversion

`LevyTransition/Coercive/Integrability` combines continuity on local bounded
frequency sets with the coercive high-frequency majorant to prove that the
actual positive-time characteristic function is globally Haar-integrable.
This uses the actual complex characteristic function, not a generic radial
function or a local pseudo-decay statement.

`LevyTransition/FourierInversion` then proves the generic criterion for a
finite measure with an integrable characteristic function. Its explicit
Fourier candidate is continuous, pointwise real nonnegative and integrable.
Schwartz-test duality is established before global integrability. Normalized
shrinking bumps prove pointwise nonnegativity, closed-ball bounds establish it,
and characteristic-function uniqueness gives the exact `withDensity`
representation. Haar uniqueness transfers integrability and AC from `volume`
to any additive Haar measure.

For every `0<α<2` and `t>0`, the accepted integrability theorem discharges this
criterion. Therefore `piOneTransition_absolutelyContinuous_of_pos` genuinely
proves `(piOneTransition μ hα hα2 t : Measure E) ≪ μ`.
`withDensity_piOneDensity_of_pos_fourier` also discharges the former absolute-
continuity hypothesis in the production's RN representative identity.
This is not a compound-Poisson weak-limit preservation claim, and it does not
include the zero-time Dirac measure.

The remaining jobs are different: construction of the correct stopped
**dispersion mixture**, general covariance and stable-process spatial-density
regularity, and path-space/cadlag laws. Those steps cannot be inferred merely
from fixed-time absolute continuity. The main percolation scaling limit is not
thereby proved.
