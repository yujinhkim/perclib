# Stable excursion-mass projection

`LevyAnalysis/ExcursionMass/Basic` formalizes the total-mass projection associated with the stable
$1/2$ excursion discussed immediately before Theorem I.1.9 of arXiv:2508.18807v1.

## Definitions in `Basic.lean`

- `stableHalfMassDensity c x` is $c x^{-3/2}$ for positive $x$, and zero elsewhere. Negative values
  of the formal coefficient naturally produce zero through `ENNReal.ofReal`.
- `stableHalfMassLaw c` is the corresponding real measure with that density.
- `diracMassLift a x` is the finite measure `ENNReal.ofReal x • Measure.dirac a`.
- `diracMassCarrierLaw c a` is the pushforward of the scalar law under this Dirac lift on
  Mathlib's measurable space of measures.

## Exact checks

The scalar and lifted laws both have the direct improper-integral tail
$$N\{\text{total mass}\ge\lambda\}=2c\lambda^{-1/2},\qquad \lambda>0.$$
Each positive threshold has finite mass, positive if $c>0$. The zero-total-mass cell is null, and
the carrier is supported almost everywhere on positive, nonzero finite measures. A null zero cell
plus finite positive-threshold cells explicitly proves `SigmaFinite`. An example at $c=\lambda=1$
computes a nonzero finite mass.

## Boundary

This is an exact total-mass carrier, **not** the full spatial integrated-superprocess excursion or
its Brownian-snake construction. No Laplace functional, canonical spatial motion, moment formula
(I.1.11), random empirical measure or percolation scaling limit is supplied. The uploaded
statement therefore remains NOT FORMALIZED for both I.1.9 and I.1.17, notwithstanding this
foundational construction. The definitions are not accompanied by a hidden identification of the
Dirac carrier with the paper's full excursion.

## Gaussian/Laplace support

`LevyAnalysis/GaussianMixtureSupport` separately treats the actual `expGaussianMixture γ` carrier
from `GaussianMGF`, namely the pushforward of the product of exponential time and a Gaussian base by
$(t,z)\mapsto \sqrt t\,z$. Positive exponential time makes the spatial rescaling nonzero, so
nonzero Haar scaling preserves null sets. If the base is absolutely continuous with respect to
additive Haar measure, then the mixture is too. A Radon–Nikodym density `κ` is constructed by
`withDensity`, with explicit `SFinite` and absolute-continuity assumptions.

Nondegenerate real Gaussian bases discharge the base hypothesis; a centred unit Gaussian is a
compiled instance. The Dirac base gives a Dirac-at-zero mixture instead, which is singular in one
dimension. That boundary calculation warns against dropping nondegeneracy or base absolute
continuity, without purporting to refute the paper. This support step supplies a measurable
density, not its smoothness or the $\kappa\to G$ local-$L^1$ comparison, the stable-jump case,
arbitrary covariance structure, or a percolation limit.

## Exact Laplace exponent of the current carrier

`LevyAnalysis/ExcursionMass/Laplace` proves
$$\int (1-\exp(-tx))\,d(	ext{stableHalfMassLaw }c)(x)
 = 2c\sqrt{\pi t},\qquad c\ge 0,\ t\ge 0.$$
The scalar proof uses layer cake and the exact $2c\lambda^{-1/2}$ mass tail, followed by the Gamma
integral at $1/2$. Nonzero $t>0$ is handled separately from the zero endpoint, so no division by
zero occurs.

For a measurable test $f:E	o\mathbb{N}_{\ge0}$, the lifted Dirac carrier satisfies
$$\int\!\left(1-\exp\!\left(-t\,\mu(f)ight)ight)\,d(	ext{diracMassCarrierLaw}\,c\,a)
 = 2c\sqrt{\pi t\,f(a)}.$$
The Giry-measurability argument uses `EReal.exp`, so an infinite extended real spatial integral maps
to zero exponential weight; it does not silently use `ENNReal.toReal ∞ = 0`. A finite, positive
unit example evaluates to $2\sqrt\pi$. This is a genuine Laplace observable of the explicitly
spatially degenerate carrier, not identification of that carrier with the canonical superprocess
excursion, Brownian snake, or a percolation weak limit. General ENNReal integrands have only the
exact Dirac evaluation and the measurable integrand, not a new carrier formula when $f(a)=\infty$.
