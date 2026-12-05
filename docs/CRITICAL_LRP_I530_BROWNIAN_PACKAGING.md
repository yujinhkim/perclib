# Unit-covariance one-dimensional Brownian recurrence

## Exact proved scope

`LevyAnalysis/I530/BrownianPackaging/Basic.lean` proves the complete
(I.5.38) recurrence for the **unit-covariance one-dimensional Brownian stopped
heat kernel** on `Fin 1 → ℝ`. For every simple graph `G` on `Fin (k+1)` with
`G.IsTree`, and every family `w` of coordinate monomials of total degree `p`,
`brownian_tree_recurrence` gives

`(p + 2k) * spatialIntegral κ = 2 * ∑ e, replacedIntegral (conv volume κ κ)`.

There is no differentiation, integrability, scaling or recurrence premise in
this theorem. The tree has `k` edges; integration is over `k` non-root positions
with the actual `piLebesgue 1 k`, and κ is the production real stopped Brownian
density on the sole coordinate.

The ordinary ordered-edge tree encoding has not been replaced by a scalar
recursion. The coefficient is exactly `p+2k`, and the ordered self-convolution
replacement is the literal `TreeRecurrence.conv` of Proposition I.5.30's
(I.5.38). In this encoding every one-dimensional linear unit vector is the
single coordinate direction, so arbitrary coordinate multi-indices cover the
source monomial family in this specially restricted dimension.

## What was assembled

* The accepted one-dimensional Euclidean dominant is pulled back along
  `measurePreserving_toEuclideanTree`, not restated as a new hypothesis.
* `integrable_parametricIntegrand_plainBrownian_one` and
  `integrable_parametricReplacedIntegrand_plainBrownian_one` discharge the
  original and replaced unit-cutoff integrals.
* `measurable_parametricIntegrand_plainBrownian` uses explicit stopped-kernel
  and coordinate monomial measurability.
* `integrable_brownianDominantProd` and the full-edge-sum domination theorem
  justify differentiation under the actual complete tree integral, only on the
  positive-cutoff neighbourhood.
* `spatialIntegral_plainBrownian_scaling` derives the exact Gaussian power
  scaling on the production one-coordinate carrier.
* `hasDerivAt_parametricIntegral_plainBrownian` computes the whole derivative,
  and `brownian_tree_recurrence_gammaTwo` uses that with the scaling-constant
  identity.
* The two self-convolution theorems identify Gamma(2,1)-timed heat density with
  first the real convolution and then the literal plain-carrier convolution.
  `measurePreserving_plainCoord` transports one-coordinate Lebesgue measure;
  there is no formal-convolution placeholder or measure-level-only shortcut.

The existing intermediate source errata are not silently altered: this is an
independently assembled proof of the final recurrence in its stated special
carrier, not a certification of the defective intermediate displays discussed
in `CRITICAL_LRP_I530_SOURCE_INTERMEDIATE.md`.

## Remaining source gaps

This is not an arbitrary-dimensional or general positive-definite covariance
theorem. It does not prove the stable α < 2 recurrence (I.5.39) or transport its
unit-ball dominant through arbitrary normalized source data. It also does not
instantiate a canonical percolation scaling limit under HD+, establish any
non-vacuity for that source regime, or derive I.5.21/I.5.22.

Accordingly **I.5.30 remains PARTIAL** and no FULL row is added.

## Verification

The original member file was independently rebuilt from production under Lean
4.35.0 using the required strict flags and a rooted output. It passed, and all
ten capstone axiom reports contain only `propext`, `Classical.choice` and
`Quot.sound`. The same proofs are retained in the production module, with all
`#print axioms` commands separated into `Audit.lean`.
