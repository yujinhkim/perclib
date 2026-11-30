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
