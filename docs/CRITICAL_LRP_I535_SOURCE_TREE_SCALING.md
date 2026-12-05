# I.5.30 stable branch: arbitrary-source tree scaling — PARTIAL

Base checked: `02feb43807cc159ad3ae2fb37bae8b8dfab7a480`, Lean `v4.35.0`.

## What is proved

`Basic.lean` uses the actual arbitrary `SourceNormData` stable process from
`I535`, not a Euclidean replacement or a finite-window model.

* `stableScaledKappaEReal_unit_eq_mul_scaled` proves exact positive-cutoff
  scaling for the analytic arbitrary-source stopped kernel.
* `spatialIntegral_stableSource_tree_scaling` proves, for every ordered finite
  tree and every finite grouped inner-product monomial family of total degree
  `p`, scaling of its spatial diagram with factor `lam ^ (-(p + α*k))`.
* `sourceStableScaledDisplacementReal_unit_eq_mul_scaled` proves the same
  cutoff scaling directly for the literal scaled production RN displacement
  density.
* `spatialIntegral_sourceStableDisplacement_tree_scaling` proves the all-tree
  scaling for that literal production density. This is the main capstone.
* `stableUnitKappaEReal_eq_sourceDisplacementDensity_ae` identifies the
  analytic unit-cutoff representative with the production RN density almost
  everywhere.

No ellipsoid assumption is made. The source unit-ball volume normalization is
the field already present in `SourceNormData`.

## Exact unproved recurrence clause

This is **not FULL I.5.30** and does not prove an arbitrary-source recurrence.
Let `K` be `sourceStableScaledDisplacementReal M hα2`, let `P` be the same
arbitrary grouped monomial family, and let `B` be the indicator of the literal
source ball `{x | euclideanRadius M.S x ≤ 1}`. The missing analytic theorem is
positive-cutoff differentiation of `parametricIntegral G K P` at `1`, with
derivative the ordered-edge sum whose replacement in each edge is
`α * conv volume (conv volume (K 1) B) (K 1)`.

In particular, the following inputs are not claimed:

1. original and ordered-edge-replaced arbitrary-monomial integrability and a
   common integrable local dominant for the literal source kernel;
2. the global `L¹` limit of the stopped-kernel difference quotients;
3. identification of the integrated derivative with the above source-ball
   convolution and hence the conclusion
   `(p + α*k) I = α * ∑_e I_e`.

The already completed Euclidean canonical recurrence and its linear-ellipsoid
transport do not supply these clauses for a non-ellipsoidal source norm.
Critical-percolation/HD+ instantiation is also not asserted.

## Verification

Both `Basic.lean` and `Audit.lean` were checked from the production checkout
with the required strict options, own `-R`, and import-matched `.olean`/`.ilean`
outputs. The audit import uses the member directory first on `LEAN_PATH`.
All five substantial exports report exactly `propext`, `Classical.choice`, and
`Quot.sound`; see `axioms.log`. No package-wide build, commit, dependency edit,
`sorry`, `admit`, `native_decide`, or custom axiom was used.
