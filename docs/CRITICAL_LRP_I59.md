# Source comparison: Lemma I.5.9

## Status: FULL

Target: Tom Hutchcroft, *Critical long-range percolation I: High effective
dimension*, arXiv:2508.18807v1, Lemma I.5.9, supplied PDF p. 60. The exact
projection is in production `.scratch/source/paper-tex.txt`, lines 1780--1815.
The supplied PDF was checked to have SHA256
`c6fa1e85ebe807d99d03417030eb6b6b8e153bd4b357b60c4e6538cc921e22a3`.

The complete printed statement and every proof-side normalization are formalized. No
clause is absent, no corrected weaker statement is substituted, and there is no remaining
analytic bridge or finite-moment assumption.

## Printed statement and formal targets

For `u₁,…,uₙ ∈ ℝ^d`, nonnegative real `pᵢ`, and `p = ∑ᵢ pᵢ`, the paper asserts

```text
E_{β,r}[Σ_{x₁,…,xₙ∈K} ∏ᵢ |⟨xᵢ,uᵢ⟩|^{pᵢ}]
  ≤ (2n-3)!! n^{max{p,1}} (E_{β,r}|K|)^{2n-2}
      maxᵢ E_{β,r}[|K|^{n-1} Σ_{x∈K} |⟨x,uᵢ⟩|^p].
```

The target declarations are:

* `Orchestration.SourceModelData.lemma_I_5_9`: arbitrary `β : ℝ≥0`, arbitrary radius, the
  normalized `M.cutKernel r`, the arbitrary-intensity `M.cutProbAt β r`, and the actual
  infinite configuration space. This includes the paper's `β,r ≥ 0` range (the formal
  statement happens to remain valid for negative real radii too).
* `Orchestration.SourceModelData.lemma_I_5_9_critical`: its critical specialization at
  `M.cutLaw r`, with `I417.meanVol (M.cutProbAt M.betaCrit r) 0` proved equal to
  `M.cutMoment 1 r`.
* `I59.weighted_cluster_expectation_le`: the same statement for every countable native
  translation-invariant law, with arbitrary nonnegative subadditive weights.

The source convention `M (n-1) = (2n-3)!!`, powers `2n-2` and `n-1`, the real-rpow
constant `n^max{p,1}`, and the finite `sup` implementing `max₁≤i≤n` are unchanged.

`latticeDot x u = ∑ⱼ (x j : ℝ) * u j` is the literal standard inner product after casting
the integer lattice point to `ℝ^d`. Its absolute value is proved nonnegative, zero at zero,
and subadditive. There is no additive-homomorphism-on-a-finite-group substitute.

`clusterWeightedSum` multiplies the weight of a finite tuple by the indicator of its joint
membership in the root cluster and takes the infinite `tsum`. Tonelli identifies its
lintegral with the joint connection-event sum. `clusterSpatialSum` is the analogous
one-point sum. These definitions include infinite clusters honestly in `ℝ≥0∞`; no finite
window, `toReal`, real integrability premise, or ∞-to-real convention is introduced.

## Proof accounted for

1. `CanonAtlas.Measure.measure_labelEvent_le_wtE_transversal_bk` supplies the actual all-n
   non-plane BK/tree diagram estimate on the original countable model.
2. `tsum_wtE_weighted` factors a weighted tree at its marked leaf. Off-path branches give
   exactly the row sum; the marked branch is `pathE`.
3. `pathE_bound` applies the source's full `ℓ`-term subadditivity estimate once. It does not
   use the refuted binary-subadditivity shortcut.
4. `wtE_weighted_le` uses `ℓ ≤ n`, giving `ℓ^max{p,1} ≤ n^max{p,1}` and exponent `2n-2`.
5. `transversal_weighted_le` sums the diagrams with the exact `M (n-1)` cardinality, not a
   plane-shape majorant.
6. Weighted AM–GM and Tonelli give the direct first-spatial-moment estimate in
   `weighted_labelled_sum_le`. Since `1 ≤ |K|`, the direct estimate implies the printed
   larger `|K|^{n-1}` moments in `weighted_cluster_expectation_le`.
7. The positive total exponent case normalizes AM–GM by `p`. The `p = 0` endpoint is proved
   separately by the unweighted atlas bound, avoiding division by zero. This is a valid
   proof of the printed statement, not an added hypothesis.

There is no source defect requiring a changed conclusion.

## Verification

Production: `02feb43807cc159ad3ae2fb37bae8b8dfab7a480`, Lean 4.35.0. Run `./build.sh`.
It invokes only one focused Lean process (never a package build) using production's
`lake env` and the required flags:

```bash
-DwarningAsError=true -DautoImplicit=false -Dweak.linter.mathlibStandardSet=true
```

The script checks the production revision, writes `build.log`/`build.err.log`, and stages
`staged/Basic.olean` in this private overlay. The log contains `#print axioms` for every
analytic and model-facing target. Every one reports exactly `propext`, `Classical.choice`,
and `Quot.sound`. The file has no `sorry`, `admit`, `native_decide`, or custom axioms and all
lines are at most 100 columns.
