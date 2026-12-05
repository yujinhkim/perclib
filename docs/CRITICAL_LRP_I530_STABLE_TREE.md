# Canonical stable tree recurrence (I.5.39)

## Completed canonical normalized result

`LevyAnalysis/I530/StableTreeRecurrence/Basic.lean` proves
`stable_tree_recurrence` on every finite-dimensional real inner-product space `E`,
for every ordered finite tree `G.IsTree` on `Fin (k+1)`, every finite grouped
family of real inner-product monomial atoms of total degree `p`, and every
`0 < α < 2`, subject to the exact spherical normalization

$$(\mathrm{volume} : \mathrm{Measure}\ E)(\mathrm{closedBall}\ 0\ 1)=1.$$

Its conclusion is the literal recurrence

$$(p+\alpha k) I(G,\kappa,P)
 = \alpha \sum_{e\in\mathrm{orderedEdges}(G)}
 I_e(G,\kappa,\kappa * 1_B * \kappa,P).$$

Here `κ` is the actual unit-cutoff `piLamStoppedFourierDensity`, the replacement
is the real nested `conv` of that kernel, `unitBallIndicator`, and that kernel,
and `P` is the genuine `vertexMonomial`. The left side is `spatialIntegral` and
each right-side term is the corresponding `replacedIntegral`, with product
Lebesgue/Haar integration over the non-root vertices. Repeated factors and empty
atom families are allowed; this is not only a scalar or coordinate-monomial
result. The total-degree hypothesis is the only condition on the atoms beyond
their finiteness.

## Mathematical content

The proof completes the earlier stable scaling/MGF package rather than replacing
the stopped law with a resolvent or another process.

* `hasDerivAt_parametricIntegral_stable_tree` differentiates the actual ordered
  tree integral at cutoff one and obtains one genuine ordered-edge replacement
  term per edge.
* `tendsto_integral_norm_stableIndependentProduct_mul_exp` establishes the
  independent-product exponential-weighted `L¹` cutoff limit. Exact product
  telescoping, nonnegative mixed terms, scalar MGF differentiation, and a
  Scheffé subsequential argument identify the limit.
* `tendsto_integral_norm_stableIndependentProduct_mul_linearMonomial` treats
  arbitrary continuous-linear-form monomials. Finite sign-separated exponential
  directions dominate them on genuine MGF domains; original and replaced
  products are proved integrable separately.
* Incidence-coordinate-Haar transport and the explicit Jacobian factors convert
  the independent-product derivative into the tree-edge derivative.
* `spatialIntegral_stable_tree_scaling` proves arbitrary-degree product-Haar
  scaling with coefficient `λ^(-p-αk)`. The recurrence then follows by
  differentiating this exact scale identity at `λ=1`.

Zero-edge values are handled through the established almost-everywhere and
cutoff-one identities. No pointwise lower-rate cutoff-slope dominant is asserted:
the proof uses its proved integrable finite-sign `L¹` majorants.

## API migration and audits

The combined stable source includes the accepted earlier
`StableRecurrence/Basic.lean` declarations as a prefix. Consequently the older
production module is now a forwarding import of `StableTreeRecurrence.Basic`.
This preserves the existing public API without creating duplicate declarations.
`StableTreeRecurrence/Audit.lean` checks the recurrence, ordered-tree derivative,
stable tree scaling, and the two independent-product derivative limits.
`StableRecurrence/Audit.lean` still checks the nine earlier scaling/MGF and
utility capstones. Both focused audits pass with the required strict flags; all
reported declarations use only `propext`, `Classical.choice`, and `Quot.sound`.

## Source fidelity and remaining obligations

This completes the canonical normalized stable (I.5.39) tree recurrence. It is
not, by itself, FULL Proposition I.5.30. The theorem does not transport the
result to an arbitrary norm with arbitrary Haar normalization, and it does not
construct the actual HD+/critical-percolation instantiation of the proposition.
The unit-ball-volume-one condition is retained as a real premise rather than
silently generalized.

`LevyAnalysis/I530/StableTransport` subsequently proves the exact transported
recurrence for linearly transformed Euclidean ellipsoids, including the residual
determinant and its unit-volume normalized special case. It also proves that the
explicit production flat norm is not such an ellipsoid. Thus this supplement
does not remove the arbitrary non-ellipsoidal source-norm gap. See
`docs/CRITICAL_LRP_I530_STABLE_TRANSPORT.md`.

Existing source intermediate heat/Lévy defects remain recorded separately; a
valid proof of the final canonical recurrence does not retroactively certify
those intermediate displays. The source tally therefore remains PARTIAL for
I.5.30, with no FULL promotion and no dashboard update.

## Verification

The combined member source was independently rebuilt under Lean 4.35.0 with
`-DwarningAsError=true -DautoImplicit=false
-Dweak.linter.mathlibStandardSet=true`, and reviewed at its actual statement
scope before migration. The migrated mathematical modules and both production
audit files also pass focused strict checks. Full parent-build and
import-closure results are recorded in the integration checkpoint only after
those commands complete.
