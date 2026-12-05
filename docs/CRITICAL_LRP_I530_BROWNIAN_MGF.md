# Brownian diagram integrability for Proposition I.5.30

`LevyAnalysis/I530/Brownian/{Defs,Basic}.lean` contains the repaired Brownian
MGF and diagram packet originating in `.ultramath/smx6nojnd/m8`. It supplies
actual Haar-density MGF and diagram facts, not a finished Proposition I.5.30.

## Checked content

- The Gaussian stopped law has exponential moments on the open covariance
  domain, transferred to the canonical positive-definite covariance Haar
  density.
- Stopped Fourier densities have all polynomial moments on products. Connected
  incidence coordinates give tree-diagram monomial integrability from a common
  MGF neighbourhood.
- `integrable_tree_diagram_replaced_of_mgf` obtains an ordered-edge-replaced
  tree monomial from the domination by the `K + R` diagram. Both kernels and a
  common MGF domain remain explicit mathematical inputs of this general lemma.
- `integrable_posDefBrownianResolventDensity_replaced_tree_diagram` realizes
  both factors with the actual Brownian resolvent and its self-convolution.
- `hasDerivAt_posDefBrownianClockKernel` gives the positive-definite covariance
  clock derivative away from zero. The exact plain-carrier transport retains
  `toLp` and its scalar action.
- Haar-null diagonal conventions, plain-coordinate measure preservation and
  `toEuclideanTree` transport are included.

The repaired clock-scaling theorem uses `WithLp.toLp_smul`: the Euclidean and
plain-coordinate carriers are definitionally identified, but a pointwise scalar
application theorem does not rewrite underneath `toLp`.

## Remaining I.5.30 obligations

This packet does **not** supply a common local Lipschitz dominant for arbitrary
space-varying tree monomials, instantiate every replacement kernel in the full
stable/Brownian source recurrence, or assemble the all-tree identities and the
canonical percolation-limit kernel. Those are substantive analytic gaps.
Consequently I.5.30 remains PARTIAL. The separate intermediate resolvent-chain
and density-prefactor errata are not refutations of its final recurrence.

## Validation

The ordered strict focused builds of `Defs.lean` and `Basic.lean` use

```bash
lake env lean -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true <file>
```

The audit reports the three allowed foundational axioms (`propext`,
`Classical.choice`, `Quot.sound`) for its 185 exported declarations. It excludes
no source declaration from those two modules. No ledger promotion is claimed.
