# Linear-ellipsoid transport of the stable tree recurrence

## Result and determinant accounting

`LevyAnalysis/I530/StableTransport/Basic.lean` extends the canonical normalized
`stable_tree_recurrence` under a linear self-equivalence `e : E ≃ₗ[ℝ] E` of a
finite-dimensional real inner-product space. Put `D = |det e|`. The transported
stopped density, unscaled ellipsoid indicator, and replacement are

```text
KE(x) = D⁻¹ κ(e.symm x)
bE(x) = unitBallIndicator (e.symm x)
RE    = KE * bE * KE.
```

Grouped inner-product monomial atoms are transported contragrediently through
Riesz representation, so their values pull back exactly along `e.symm`.
For every ordered finite tree, every finite grouped atom family of total degree
`p`, and every `0 < α < 2`,

$$D(p+\alpha k)I_e=\alpha\sum_{q\in\operatorname{orderedEdges}(G)}I_{e,q}.$$

There are `k` ordinary stopped-density factors on a tree. Their inverse
Jacobians cancel the product-Haar change-of-variables factor, hence
`spatialIntegral_stableTransport` proves `I_e = I`. A replaced diagram has only
`k−1` such factors because the replacement carries no density normalization;
`replacedIntegral_stableTransport` therefore proves `I_{e,q} = D I_q`.
`stable_tree_recurrence_linearTransport` assembles these identities.

With `D = 1`, `stable_tree_recurrence_linearTransport_normalized` recovers the
literal canonical coefficient recurrence. The transported ellipsoid is
`stableTransportedUnitBall e = e '' closedBall 0 1`, and its Minkowski norm is
`x ↦ ‖e.symm x‖`. Thus this normalized case is genuinely ellipsoidal, not an
assertion about an arbitrary norm.

## Exact volume and process-law statements

`volume_stableTransportedUnitBall` proves
`volume (e '' B) = ENNReal.ofReal D` from `volume B = 1`.
`map_volume_stableLinearEquiv` proves the reciprocal-Jacobian additive-Haar
pushforward

```text
Measure.map e volume = ENNReal.ofReal D⁻¹ • volume.
```

`stableTransportedReplacement_apply` proves
`RE(x) = (κ * 1_B * κ)(e.symm x)`; the two density Jacobians cancel against
the raw pullback of the unscaled indicator.

`withDensity_stableTransportedStoppedKernel` identifies the corresponding
`withDensity` law with the pushforward of `piOneStoppedMeasure` under `e`.
This is the actual stopped fixed-time Lévy-process law, not a direct-resolvent
or finite-window replacement. No `1_B` factor is incorrectly treated as a
probability density when the ellipsoid does not have unit volume.

## Non-ellipsoidal obstruction and remaining source scope

`flatNorm_no_linear_inner_product_model` proves that the production normalized
`Flat.flatNorm` cannot be `x ↦ ‖e x‖` for any linear equivalence into any real
inner-product space. The vectors `(2,0)` and `(0,1/8)` violate the
parallelogram identity. This is a counterexample to applying this linear
transport method to that norm, not a counterexample to the source recurrence.

The package is therefore PARTIAL I.5.30 support. It does **not** cover an
arbitrary non-ellipsoidal `SourceNormData` or `SourceModelData` norm, an
independently supplied arbitrary Haar measure, equivalences between separate
carriers, or identification with the general source displacement process and
its density. It does not construct an HD+/critical-percolation limit. No FULL
promotion or dashboard update is justified.

## Verification

The member source was independently rebuilt before acceptance and again after
migration under Lean 4.35.0 with the required strict flags. `Audit.lean`
covers the transported recurrence and normalized corollary, replacement
identity, ellipsoid volume, Haar pushforward, stopped-process pushforward and
flat-norm obstruction. All seven reports use only `propext`,
`Classical.choice`, and `Quot.sound`.
