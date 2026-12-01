# Pointwise one-dimensional Brownian stopped densities and I.5.43

`LevyAnalysis/BrownianStoppedDensity/Basic.lean`, rebuilt from `smx52mqyn/m7`,
proves the spatial Brownian derivative in (I.5.43) for the **real centred unit
Gaussian carrier**. This is an explicit heat-density result, not just the
previous Fourier derivative at the resolvent.

## Actual stopped densities

For a time measure `ρ`, the module defines
`gaussianTimeMixtureDensity ρ x = ∫⁻ t, gaussianPDF 0 t.toNNReal x ∂ρ`.
The scaled standard Gaussian has variance `t`; this is proved as a genuine
measure pushforward, not asserted from its name. Tonelli identifies the spatial
mixture with volume weighted by this exact explicit density. The unnormalised
exponential-time Brownian resolvent and the Gamma(2,1) spatial mixture therefore
get their required `ENNReal` densities. A real, globally measurable RN version
is also identified almost everywhere.

`realBrownianResolventDensity a x` and
`realGammaTwoGaussianDensity x` are direct Bochner time integrals of the actual
Gaussian heat densities, with weights `exp(-a*t)` and `t*exp(-t)`. For `a≥1/2`,
the real density is proved to be a density of the actual measure at every x,
not merely a chosen abstract RN representative. This is sufficient at `λ=1`;
the general ENNReal result is available for all positive rates, with only the
correct `a.e.` conversion claim for the real RN version.

## Pointwise convolution of clocks and heat kernels

The module proves `κρ ⋆ₗ κσ = κ(ρ∗σ)` pointwise whenever the finite time
measures are supported on positive times. Two ENNReal Tonelli arrangements swap
the time and space integrals legitimately, then the positive-variance pointwise
heat semigroup does the spatial work. The exponential clock's characteristic
function is evaluated directly by complex time integration, and its rate
derivative identifies the Gamma(2,1) clock. Hence convolution of the unit
stopped density with itself is proved to be the Gamma(2,1) heat density,
without invoking a fixed-time projection as if it were a spatial derivative.

## Pointwise rated derivative and factor two

For `a ≥ 1/2`, the stopped integrand and its derivative in the stopping rate are
controlled by explicit bounds involving `t^(-1/2)` and `t^(1/2)` times an
exponential. Gamma integrals establish their integrability even at `x=0`.
Differentiating under the integral gives minus the real Gamma(2,1) heat
integral at rate one. The source's rate `a=λ⁻²` contributes derivative `-2` at
`λ=1`, yielding
$$\left.\frac{d}{d\lambda}
 \int_0^\infty e^{-\lambda^{-2}s}p_s(0,x)\,ds\right|_{\lambda=1}
 = 2(\kappa_1 *\kappa_1)(x),$$
where `κ₁` is the actual stopped density described above. Formally, the target is
`hasDerivAt_realBrownianResolventDensity_inv_sq_toReal_lconvolution x`, and its
right-hand side is the `toReal` of the actual pointwise ENNReal self-convolution.
The real Gamma density and that `toReal` value are also identified directly by
the proof.

## Isotropic finite-dimensional extension

`LevyAnalysis/BrownianStoppedDensity/HigherDimensional/Basic.lean`, independently
reviewed and rebuilt from `smx54j170/m4`, extends the actual stopped laws to
`EuclideanSpace ℝ ι` for an arbitrary finite type `ι`. It defines the explicit
isotropic Gaussian density as a coordinate product, proves the usual normalization
with the actual Euclidean norm, and uses finite-product integration and Fourier
uniqueness to identify the corresponding Gaussian law. Volume-preserving `toLp`
transport retains the Jacobian exactly.

`map_sqrt_smul_stdGaussian` identifies the actual scaled standard Gaussian at
every positive time. The general `euclideanGaussianTimeMixture_eq_withDensity`
then proves the exact pointwise spatial density of the time-space mixture by
ENNReal Tonelli. Specializations cover both the production
`brownianResolventTime` and the Gamma(2,1) clock. No spatial moment or abstract
RN hypothesis is inserted.

This is a higher-dimensional isotropic **density and resolvent/Tonelli** result,
not the higher-dimensional pointwise differentiation theorem.

## Pointwise heat convolution and clock differentiation

`LevyAnalysis/BrownianStoppedDensity/HigherDimensional/RateDerivative/Basic.lean`,
independently reviewed and rebuilt from `smx55p1yd/m7`, proves the genuine
finite-dimensional pointwise Chapman–Kolmogorov identity by finite-product
Fubini and exact volume-preserving `toLp` transport. Its
`euclideanGaussianPDF_lconvolution` and
`euclideanGaussianTimeMixtureDensity_lconvolution` retain the literal actual
ENNReal heat kernels and clock measures. The unit clock's self-convolution is
proved to be the Gamma(2,1) heat density.

The same module supplies integrability of arbitrary real-powers with the
time-inverse Gaussian factor, then an explicit local dominated derivative of
the time-integrated resolvent. At every `x ≠ 0`,
`hasDerivAt_realEuclideanBrownianResolventDensity_inv_sq_toReal_lconvolution`
proves the λ⁻¹-squared clock derivative at λ=1 equals twice the `toReal` of
the literal unit stopped-density self-convolution at `x`. No zero-division or
infinite-toReal conversion is used to assign a value at the origin.

This is an actual higher-dimensional isotropic **clock** derivative, not a
spatial derivative in x and not a general covariance or stable-process result.

## Exact boundary.



The pointwise derivative above is still only for dimension one and centred unit
variance. General covariance, derivative/heat-semigroup calculations on arbitrary
Euclidean carriers and the stable `α<2` branch remain open. Path-space/càdlàg
refinements, tree recurrence and general source kernel domination also remain
open. These packets cover explicit spatial densities and a one-dimensional
spatial derivative, not complete I.5.30, a percolation scaling limit, or AC for
the newly constructed Lévy fixed-time laws.
