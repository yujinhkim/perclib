# Direction A — I.5.27 predecessor of Lemma I.5.29

## Integration note

Production modules: `VolumeMoments/HigherMoments/I527/SourceMono/{Basic,Monomial,Directional,ZeroDegree,Main}.lean`. All seven reported capstones use only propext/Classical.choice/Quot.sound. Positive-degree spatial asymptotics and all remaining HD cases still prevent promotions; degree zero uses the already-reviewed Case-1 I.4.20 theorem.


## Scope

This packet proves a genuine intermediate part of Lemma I.5.27 for arbitrary
normalized `SourceModelData`; it is **PARTIAL**, not a completion of I.5.27,
I.5.28, or I.5.29. No source conclusion or unproved upstream source lemma is a
new premise. Production and its dependencies were not modified.

The source statement and the complete proofs of I.5.27–I.5.29 were read at
`.scratch/source/paper-tex.txt`, lines 2507–2617. The source's I.5.27 argument
uses AM–GM, a uniform point in the cluster, size biasing, and Cauchy–Schwarz.
This packet makes those steps unconditional in extended nonnegative reals and
then identifies the actual remaining spatial moments.

## Checked results

`Defs/Basic.lean`:

- `cluster_moment_spatial_cs`: for every countable vertex type, arbitrary
  measure, and `n ≥ 1`,
  `E(|K|^(n-1) S_w) ≤ (E|K|^(2n-1))^(1/2) (E S_(w^2))^(1/2)`.
  Hölder is applied on `Config V × V` with counting measure on vertices.
  Infinite clusters therefore need no inverse cardinality, finite-cluster
  assumption, or `toReal` conversion.
- `clusterWeightedSum_single` factors a one-coordinate spatial weight into the
  exact volume power and spatial sum. `clusterWeightedSum_amgm_cs_le` composes
  positive-total-exponent AM–GM with the Cauchy–Schwarz estimate.

`Defs/Monomial.lean`:

- `SourceMonomial` is an arbitrary ordered product of lattice inner products;
  the empty product is one. `totalDegree` is the sum of all factor degrees.
- `source_monomial_amgm_cs_le` handles every family at actual `M.cutLaw`
  whenever total degree is positive. Its remainder contains only the genuine
  odd volume moment and squared spatial-envelope moment.
- `SourceMonomial.envelope_rpow_sq_le` gives the exact directional coefficient
  `(degree P)^(max (2p-1) 0)`; zero degree is checked separately.
- `source_monomial_lintegral_eq_cutMoment_of_degree_zero` identifies the
  degree-zero input with the actual `M.cutMoment n r`.

`Defs/Directional.lean`:

- `clusterSpatialSum_envelope_rpow_sq_le` and its integrated form turn the
  envelope remainder into a finite sum of individual directional moments with
  the same explicit coefficient.
- `source_monomial_amgm_cs_directional_le` is the complete normalized-source
  middle estimate in directly usable directional form.

`Defs/ZeroDegree.lean`:

- `source_monomial_asymptotic_caseOne_of_degree_zero` closes the normalized
  degree-zero Case-1 branch. It uses the completed Case-1 I.4.20 theorem and
  retains only `3α < d`, `SubcriticalFiniteMean`, and uncut critical-mean
  divergence.

## What remains open

Positive total degree still needs the actual even spatial-moment asymptotics
(or a replacement proof of them). Those are substantive content of I.5.14 and
are not assumed here. Cases 2–4 also need their corresponding higher-volume
moments. The full monomial-split Russo identity I.5.28, the common I.5.35 error,
and the four I.5.29 alternatives remain unproved. This packet does not assert
the `C^(n+p)n!p!` final normal form, and does not promote any ledger item.

## Build and axioms

Each file is checked with the production worktree, explicit own root and own
`LEAN_PATH`, and `-DwarningAsError=true -DautoImplicit=false
-Dweak.linter.mathlibStandardSet=true`, emitting an importable `.olean`.
`Main.lean` imports the complete packet and prints the central axiom audits.
Every printed declaration depends only on `propext`, `Classical.choice`, and
`Quot.sound`.
