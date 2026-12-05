# I.5.24 conditional joint distance-array assembly (m4)

## Outcome and ledger recommendation

**Recommendation: FULL for I.5.24 at the explicitly conditional reduced-CRT
carrier scope of `CRTLength.theorem_I_5_24_conditional`.** This is a new proof
of equality of **joint distance-array probability measures** for every positive
sample size `n`, not a relabelling of the existing total-length integral. It is
not an unconditional CRT construction or a canonical-model instantiation.

The package also proves `theorem_I_5_24_half_conditional`, applying the exact
one-half rescaling to every array entry, and shows that both displayed target
laws are probability measures. No remaining premise is hidden in a structure,
axiom, or target-shaped equality.

If the coordinator requires an object-level construction of the rooted CRT and
the uniform simplex before changing this row, the exact remaining work is in
the two premises below. In that stronger unconditional sense the row remains
open; the present result is deliberately conditional FULL only.

## Source checked

I read the actual supplied PDF, `attachments/i-want-you-to-ljpx/tom1.pdf`,
pp. 81--82 (including Remark I.5.23 and the complete proof), and production
`.scratch/source/paper-tex.txt` lines 2421--2451. A verbatim PDF extraction is
in `out/source-pdf-p81-82.txt`.

The source asks for the law of all distances
`(d(X_i,X_j))_{0 <= i,j <= n}` after biasing the chi-squared-one CRT mass law by
`μ^(n-1)`. Equivalently its mass has the chi-squared law with `2*n-1` degrees
of freedom. The comparison model is a uniform non-plane labelled tree with
`m = 2*n-1` edges and independent `Exp(1)` edge lengths. The proof combines:

1. Aldous's unit-mass reduced-tree shape/total-length/uniform-subdivision law;
2. square-root mass scaling and the inverse-Gaussian/Bessel scalar integral;
3. the classical Gamma--Dirichlet equivalence between a uniform subdivision of
   `Gamma(m)` and `m` independent exponentials.

Remark I.5.23 encodes the CRT by `2e`. The main I.5.24 statement uses `Exp(1)`
under that convention; there is **no additional hidden half** in its printed
normalization. The separate half corollary here records the explicit conversion
to the `e` convention, rather than silently inserting a half into the source's
mass-bias calculation.

## Actual combinatorial and joint-law development

`Basic.lean` uses production's genuine source tree class
`SourceShape n = {S // S ∈ RTree.swapOrbits (Fin n)}`. Its chosen representative
has `n` labelled non-root leaves; the added root is `none : Option (Fin n)`.
`card_treeEdge` proves, using the production atlas count,

```
Fintype.card (TreeEdge s) = 2*n - 1.
```

The exact orbit count and positivity of `VolumeMoments.M (n-1)` prove the shape
family nonempty when `n>0`. Thus `uniformShapeAverage` really is the uniform
average over the paper's non-plane labelled trees, not an average over plane
representatives or an existential shape package.

`weightedLeafDistance` sums weights over the symmetric difference of the two
root-to-leaf atlas paths. The code proves:

* zero on the diagonal and symmetry;
* nonnegativity and the triangle inequality for nonnegative edge weights;
* measurability of the full array map;
* `weightedDistanceArray_scaleEdges`: multiplying **every edge** by `c`
  multiplies **every array entry** by exactly `c`.

The comparison law `exponentialDistanceArrayLaw n` is a normalized uniform
shape average of the pushforwards of
`Measure.pi (fun _ : TreeEdge s => expMeasure 1)` under that full array map.
Its total mass is proved to be one. In particular, the conclusion cannot be
satisfied by the previously proved scalar total-length or Laplace identity.

## Exact conditional inputs (nothing else is assumed)

The capstone takes `crtLaw`, itself a measure on the complete
`Option (Fin n)`-indexed distance-array space, together with the following two
families of explicit hypotheses.

### 1. `hCRT`: reduced-CRT mass-bias disintegration

```
crtLaw = subdividedDistanceArrayLaw
  (massBiasedLengthMeasure (n-1)) proportions
```

This says that, after the source's normalized `μ^(n-1)` mass bias, every uniform
non-plane reduced-tree shape disintegrates into the production conditional
**total-length** law and an independent edge-proportion law `proportions s`.
It is the finite-dimensional Aldous/mass-scaling carrier input. It does **not**
assert equality with independent exponential edge lengths or with the target
combinatorial distance-array law.

Still missing unconditionally is the object-level construction of the rooted
CRT, sampling from its mass measure, and proof of this disintegration from
Aldous's theorem plus the square-root mass scaling. The premise is tied exactly
to the ledger's documented missing CRT coupling.

### 2. `hGammaDirichlet`: fixed-shape classical product coupling

For every actual source shape `s`,

```
scaledSubdivisionMeasure s (crtTotalLengthMeasure n) (proportions s) =
  Measure.pi (fun _ : TreeEdge s => expMeasure 1).
```

This is the separate classical Gamma--Dirichlet fact for all `2*n-1` edge
coordinates. It contains no CRT law and no distance-array comparison. Still
missing unconditionally is construction of the uniform Dirichlet law on each
atlas simplex and a formal proof of this fixed-shape product identity.

No global/custom axiom or structure packages either premise. Neither premise
is the desired equality of `crtLaw` and `exponentialDistanceArrayLaw`, and
neither premise alone implies that full uniform-shape array conclusion.

## What the new assembly proves

Production's already checked

```
massBiasedLengthMeasure_eq_crtTotalLengthMeasure_of_pos hn
```

supplies step 2 at the exact source index: bias exponent `n-1`, Gamma shape
`2*n-1`, and no off-by-one replacement of sample size by edge count. The new
capstone substitutes that scalar identity into the disintegrated joint law,
uses `hGammaDirichlet` separately at every shape, and preserves the common
uniform shape average. It concludes

```
crtLaw = exponentialDistanceArrayLaw n.
```

`theorem_I_5_24_half_conditional` then obtains the corresponding equality after
mapping both joint laws by `scaleDistanceArray (1/2)`. This operation is proved
measurable and `exponentialHalfDistanceArrayLaw` is proved to have mass one.
The half result is explicitly a scaling corollary, not a different correction
of I.5.24.

The argument does not construct canonical `N`, does not prove I.5.22 or any
finite-cluster weak limit, and does not infer tightness or superprocess
convergence from these finite-dimensional identities.

## Files and integration layout

* `src/.../DistanceArray/Basic.lean`: definitions only.
* `src/.../DistanceArray/Main.lean`: geometry, normalization, probability and
  conditional target proofs.
* `src/.../DistanceArray/Audit.lean`: 17 `#print axioms` reports.
* `build.sh`: focused strict rebuild and checks.
* `out/strict-Basic.log`, `out/strict-Main.log`: successful empty strict logs.
* `out/strict-Audit.log`: all standard-only axiom reports.
* `out/build-console.log`: exact successful final run.
* `out/source-sha256.txt`: hashes of the validated sources.

All source modules use `module`, `public import`, production module
docstrings, and `@[expose] public section` where declarations are introduced.

## Verification actually run

From the current read-only production Lake checkout with Lean 4.35.0, the
script uses the required flags and private `-R`/import-matched outputs:

```
-DwarningAsError=true -DautoImplicit=false
-Dweak.linter.mathlibStandardSet=true
```

`Basic.lean` is checked directly by `lake env lean`. For the new hierarchical
imports, `Main.lean` and `Audit.lean` are checked by the same focused `lean`
binary inside `lake env bash`, with `LEAN_PATH` prepended by a private import
overlay under this member directory. The overlay is a symlink forest to current
production artifacts plus the newly built files; no production build file is
written and no package-wide build is run.

The final `./build.sh` completed with exit status zero. All 17 substantive
exports report exactly `propext`, `Classical.choice`, and `Quot.sound`. No
`axiom`, `sorry`, `admit`, `native_decide`, `sorryAx`, or `ofReduceBool`
appears in the accepted source/audit results. Focused compilation establishes
these declarations and their explicit hypotheses; it is not claimed as the
missing unconditional CRT/Dirichlet mathematics.

Production and all sibling directories were left unchanged. The unrelated
`.github/workflows/lean.yml` modification and every uncommitted integration
were preserved.
