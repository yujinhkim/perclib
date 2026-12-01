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

Open still are the actual `Pi_lam` construction and self-similarity, pointwise
density differentiation and the full spatial form of (I.5.43), and analytic
regularity/local domination for the source kernels. The line-graph corollary and
scaling-limit theorem are not deduced. I.5.30 is therefore PARTIAL, not FULL.
