# Proposition I.5.30: ordered spatial-tree recurrence component

`Analysis/TreeRecurrence/Basic.lean` was independently reviewed from
`smx44ymlk/m7`. Its carrier is an actual `G.IsTree` on `Fin (k+1)`, with
`rootExtend x 0 = 0` and `orderedEdges G = {(i,j) | i < j, G.Adj i j}`.
The native `Sym2` edge bijection is proved, hence a tree has exactly `k`
ordered edges.

The module defines the real edge-kernel product and its spatial integral with
arbitrary spatial weights, `piLebesgue`, `conv`, the closed `unitBallIndicator`,
coordinate monomials and one-edge replacements. It proves:

- coordinate-monomial and product-total-degree homogeneity;
- `hasDerivAt_parametricIntegrand`, the exact finite product rule;
- `hasDerivAt_parametricIntegral`, differentiation under the integral from
  ordinary measurability, integrability and local-domination hypotheses;
- the coefficient calculation `qA(1)=A'(1)` for constant scaled functions;
- `spatial_recurrence_of_scaling`:
  $$(p+ck)I = c\sum_{e\in\mathrm{orderedEdges}(G)} I_e,$$
  from the distinct scale identity and `D 1 = c * R`.

The Brownian and long-range replacement choices can be taken as `c=2`,
`R=conv volume κ κ` and `c=α`,
`R=conv volume (conv volume κ unitBallIndicator) κ`, respectively. A nonzero
two-vertex Dirac example checks every premise of the general theorem and has
unmarked integral one; it is not a source-process model.

## Explicit remaining gaps

`Analysis/TreeRecurrence/Scaling.lean` subsequently proves
`stoppedKernel_eq_of_transition_scaling` and the arbitrary-tree spatial scaling
identity `I = λ^(-p-ak) I_λ` from the literal transition-density self-similarity
`p^1_t = λ^d p^λ_(λ^a t)`. It handles the positive-time substitution, stopped
clock, product-Haar dilation and monomial exponent, with a genuine Cauchy
semigroup and a one-edge quadratic example. The process self-similarity itself
remains a premise, not a constructed `Pi_lam` fact.

`LevyAnalysis/BrownianResolvent/Basic` constructs the actual unnormalised
positive-time Brownian resolvent and its Gamma(2,1) spatial mixture as
Gaussian time-space pushforwards. It proves the resolvent mass `a⁻¹`, the exact
resolvent characteristic function, and the finite-measure identity
`gammaTwoGaussianMixture γ = expGaussianMixture γ ∗ expGaussianMixture γ` by
Fourier uniqueness. It also proves a genuine `HasDerivAt` at `λ=1` for
`charFun (brownianResolvent γ (λ²)⁻¹)`, with derivative
`2 * charFun (ν∗ν)`, plus real Gaussian heat-density and transition-semigroup
identities. This is the Fourier-transformed Brownian branch of (I.5.43), with
the factor two and covariance normalization retained.

`LevyAnalysis/BrownianHeat/Basic`, rebuilt from `smx51hdph/m1`, proves a genuine
pointwise semigroup for real Gaussian heat densities at positive variances. It
starts from the actual Gaussian measure convolution, obtains a.e. density equality
by `withDensity` uniqueness, and upgrades to pointwise equality by continuity and
integrability. Centered, normalized-ENNReal and exponential-weighted forms are
included, with the source's factor two retained. This is not the more resolvent
integral itself: construction of the stopped spatial density, Tonelli/Fubini in
the time variables, pointwise identification of convolution representatives and
differentiation of the time integral remain open, as are the higher-dimensional
covariance case and the time-zero Dirac boundary.

`LevyTransition/{Basic,Scaling,TreeAdapter}` (smx51hdph/m6) constructs fixed-time
laws for symmetric Levy measures from finite compound-Poisson mixtures, via
tightness and Levy continuity. It proves their convolution semigroup and the
literal `Pi_lam` generator identification, then transports the explicitly
transported RN representatives with `λ^{-d}`. This yields pointwise
`p1_t(x)=λ^d pLam_(λ^αt)(λx)` for these representatives, and instantiates
the generic stopped-kernel and arbitrary-tree scaling identities with exact
clock, Haar and monomial constants.

The absolute continuity premise was first stated for all `t : ℝ≥0`, but
`LevyTransition/AbsoluteContinuity` proves it cannot hold at zero, since the
marginal there is Dirac. It also proves the exact finite-activity atom and
off-zero Haar-AC without transporting AC across an infinite-activity limit.
The new variants `withDensity_piOneDensity_of_pos` and
`withDensity_piLamDensity_of_pos` use only the nonzero-time premise and a
positive real time. That premise remains unproved, so the RN representatives
are not established source transition densities merely by their algebraic
scaling identity. See [the Lévy scope note](CRITICAL_LRP_LEVY_TRANSITION.md).

No cadlag path-space construction is supplied. See
[the Levy-transition scope note](CRITICAL_LRP_LEVY_TRANSITION.md).

Open still are fixed-time absolute continuity and path-space marginals as a
cadlag process, pointwise density differentiation and the full spatial form
of (I.5.43), and analytic regularity/local domination for the source kernels. The line-graph corollary and
scaling-limit theorem are not deduced. I.5.30 is therefore PARTIAL, not FULL.


## The pointwise one-dimensional Brownian branch

`LevyAnalysis/BrownianStoppedDensity/Basic` goes beyond the earlier Fourier and
semigroup prerequisites for the centred unit real Gaussian. It constructs the
actual exponential- and Gamma(2,1)-timed heat densities, proves pointwise
`κρ⋆κσ=κ(ρ∗σ)` by ENNReal Tonelli, and differentiates under the time integral
using explicit integrable domination. At `λ=1`,
`hasDerivAt_realBrownianResolventDensity_inv_sq_toReal_lconvolution` proves
`d/dλ ∫ exp(-λ⁻²s)p_s(x) ds = 2*((κ₁⋆ₗκ₁)x).toReal`. Thus the spatial form of
(I.5.43) is now proved for the actual unit-covariance one-dimensional carrier,
including at every `x`, also `x=0`. It is not generalized to arbitrary
covariance or to the `α<2` branch. Full tree recurrence, analytic domination of
general source kernels, càdlàg processes and the canonical percolation limit
remain open; I.5.30 stays PARTIAL. See [the detailed note](CRITICAL_LRP_BROWNIAN_STOPPED_DENSITY.md).
