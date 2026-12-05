# Arbitrary positive-definite covariance Brownian recurrence

## Completed Brownian branch

`LevyAnalysis/I530/CovarianceRecurrence/Basic.lean` proves
`LevyAnalysis.posDef_brownian_tree_recurrence` for every finite ordered tree
`G.IsTree`, every nonempty finite `Fin d`, every positive-definite covariance
matrix `S`, and every finite grouped family of inner-product monomial atoms.
The only source-side premises are positive-definiteness, the tree condition
and the exact total-degree equation. There is no recurrence premise.

A monomial at vertex `i` is a product of `(inner ℝ (u q) x)^(a q)` over the
finite atoms `q` assigned to that vertex. Total degree is the sum of `a q`
with multiplicity. Arbitrary `u q` include all unit vectors, hence all source
products of unit linear forms, including repeated or differently directed
linear factors and empty atom families. This is not merely a coordinate
monomial or an unsupported polynomial claim.

The final equality is the exact Brownian (I.5.38)
`(p + 2k) * spatialIntegral κ = 2 * ∑ e, replacedIntegral (κ * κ)`,
with the literal real self-convolution of the covariance resolvent. Ordinary
spatial integration uses the production `piLebesgue` carrier and the rooted
ordered tree's ordered edge set.

## Analytic content actually discharged

* Arbitrary-rate Gamma(2) and stopped resolvent time integrals are
  differentiated at every positive cutoff and nonzero spatial point. A
  dominated half-rate clock uses an arbitrary positive stopping rate as its
  MGF/dominant exponent.
* Positive-definite covariance transport uses a real square-root linear
  equivalence with literal absolute inverse-determinant Jacobians.
  Rate-rescaled exponential integrability maps `u` by `(√a)⁻¹ • u`, which
  exactly cancels the rescaled spatial variable in the inner product.
* All original and each ordered-edge-replaced tree integrand is proved
  integrable, including grouped arbitrary monomials, on both Euclidean and
  plain production carriers.
* The full edge-replacement sum is dominated by an explicitly integrable
  lower-rate spatial diagram on the positive cutoff neighbourhood. That
  justifies differentiation under the complete integral.
* Arbitrary grouped inner-product weights are proved homogeneous, and their
  product-Haar scaling is done directly rather than reduced unjustifiably to a
  unit-covariance example. The scalar constant-scaling lemma then removes the
  last scaling hypothesis from the target recurrence by proof, not assumption.

## Zero edge convention

Higher-dimensional heat integrals have delicate representatives at spatial
zero. The proof uses derivative and self-convolution identities only at nonzero
edge differences. `ae_orderedEdges_difference_ne_zero` establishes that these
cover every tree integrand. At zero the slope is separately totalized; its
cutoff-one value is then shown to be exactly twice self-convolution for every
spatial point. The integral replacement at one thus sees a genuine global
identity, not an almost-everywhere equality mistaken for a pointwise property.
No unknown arbitrary Radon–Nikodym representative at zero is asserted.

Nonempty `Fin d` is compatible with the paper's high-dimensional Brownian branch
and does not artificially reduce it to dimension one. Positive-semidefinite
covariance and a zero-dimensional carrier are not part of the proved domain.

## Exact remaining gap

This completes the Brownian (I.5.38) recurrence on the arbitrary
positive-definite covariance source domain. The companion
`StableTreeRecurrence` module now also proves the canonical normalized stable
(I.5.39) recurrence under the explicit unit-closed-ball volume-one hypothesis.
Neither result supplies general norm/Haar transport or the actual critical HD+
percolation instantiation. Existing defective intermediate heat/Lévy displays
are not treated as certified by these proofs; the recurrences were established
independently of them. **I.5.30 remains PARTIAL**. No FULL row is added. See
`docs/CRITICAL_LRP_I530_STABLE_TREE.md`.

## Verification

The entire 1,261-line mathematical module was independently rebuilt from
current production under Lean 4.35.0 and the required strict flags. It passed.
The key derivative, rescaled-MGF, half-rate/dominant, grouped-integrability,
Haar-scaling and main recurrence reports use only `propext`, `Classical.choice`
and `Quot.sound`. Production separates the same reports into `Audit.lean`;
both the migrated module and production audit also pass.
