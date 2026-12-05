# Stopped-kernel replacement integrability for I.5.30

`LevyAnalysis/I530/ReplacedIntegrability.lean` has been independently rebuilt
from `.ultramath/smx6qbmks/m3/Basic.lean`. Its base is the byte-identical
accepted stopped-density/MGF package now under `I530/Brownian/Defs.lean`.

## What is proved

- `integrable_tree_diagram_family`: a tree-indexed product of measurable,
  nonnegative kernels with a common weighted-exponential neighbourhood is
  Lebesgue-integrable against arbitrary finite inner-product monomials. The
  proof uses the tree incidence linear equivalence and its nonzero Haar
  Jacobian, not an abstract summability axiom.
- `integrable_replacedIntegrand_stoppedKernel_conv` and
  `integrable_replacedIntegrand_stoppedKernel_convBall`: the actual
  `piLamStoppedFourierDensity μ ... 1` tree diagrams with one kernel replaced
  by respectively `κ⋆κ` or `κ⋆1_B⋆κ` are integrable, for every tree edge and
  arbitrary finite monomial. The exponential identity
  `e^(⟨x+y,u⟩)=e^(⟨x,u⟩)e^(⟨y,u⟩)` identifies the convolution-weighted
  moments; the middle ball indicator is compactly supported and bounded.
- `integrable_parametricReplacedIntegrand_of_mgf`: the production `hR_int`
  interface when the original and replacement kernels share a common weighted
  exponential neighbourhood.
- Production-syntax replacements for the monomial product, original
  `hF_int`, and `t`-measurability of the stopped parametric integrand.

## Brownian cutoff derivative, one-dimensional case

`LevyAnalysis/I530/BrownianRate.lean` proves the literal one-dimensional
unit-variance stopped heat kernel differentiable at every positive cutoff.
Differentiation uses an integrable rate-halved time majorant; composing the
rate derivative with `λ⁻²` gives `hasDerivAt_brownianStoppedKernel` for every
`λ>0`. At unit cutoff its explicit Gamma(2,1)-timed slope is
`2·realGammaTwoGaussianDensity`. This supplies the actual `hK` interface for
this one-dimensional Brownian branch. It does not assert the corresponding
stable or arbitrary-covariance theorem.

For this extended packet, 21 axioms reports contain only the allowed three.
Both `Basic.lean` and `BrownianRate.lean` pass the same strict check.

## Remaining gaps — no recurrence is claimed

These results do not construct one common integrable **spatial** dominant for
all cutoff parameters near one. MGF integrability under the diagram measure
is not by itself that dominant. Nor do they establish neighbourhood-in-λ
spatial differentiation and the integrated `α(κ⋆1_B⋆κ)` identity needed in
both the Brownian and stable limiting factors. Those still require the
appropriate spatial regularity and density convolution-semigroup work.

The intermediate resolvent-chain and Lévy-density-prefactor errata are separate
from the final tree recurrences. This packet does not infer that either final
recurrence is proved, and I.5.30 remains PARTIAL.

The independent strict build of the submitted source used

```bash
lake env lean -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true Basic.lean
```

All 14 reported capstone axiom lists contain only `propext`, `Classical.choice`
and `Quot.sound`.
