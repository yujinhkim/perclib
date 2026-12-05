# I.5.34: labelled source-diagram bound (PARTIAL helper)

## What is proved

`Position.lean` proves the missing labelled-integral bridge for the actual non-plane
source tree class of (I.1.11), rather than replacing it by a plane-tree superset.

* `posTreeIntegral_node` proves the product-lintegral recursion over
  `LeafPos (node l r) = LeafPos l ⊕ LeafPos r`, including all measurability and
  Tonelli steps.
* `treeDiagram_eq_posTreeIntegral_of_fullyLabelled` transports the product measure
  exactly along the `leafOfPos` bijection.  `posTreeIntegral_eq_diagramWeight`
  identifies the result with the source-rooted diagram of the erased shape; the
  necessary `μ = volume` condition is explicit.
* `treeDiagram_le_riesz_of_fullyLabelled` gives the accepted Riesz bound for every
  genuine fully labelled source tree, retaining the root-parent Green edge.
* `canonicalMomentDiagram_factorial_le_riesz` uses the exact `(2n-3)!!` non-plane
  source-class count and proves
  `canonicalMomentDiagram volume (rieszKernel β) (fun _ => f) ≤ (8*A*K*K)^n*n!`
  under `0 < β`, `2*β < finrank`, and the stated finite-decay-class hypotheses.
* `sourceTest_exists_decayEnvelope` constructs a finite envelope from continuity
  and compact support.  `exists_repeatedSourceTestMoment_factorial_bound_riesz`
  then gives one finite `C(φ)` for every repeated-test `randomProductMoment` at
  every order `n ≥ 1`, for an arbitrary candidate `N` satisfying the explicit
  `HasCanonicalMomentFormula` predicate.  No canonical-measure existence is
  introduced as an assumption.

`Basic.lean` contains the exact source-class sum and scalar factorial assembly;
`Defs.lean` contains only the label-erasure and leaf-position definitions.

## What is not proved / no FULL claim

This is not a FULL proof of Lemma I.5.34.  In particular it does not construct a
canonical excursion measure, prove that an actual Brownian/stable Green kernel
instantiates the explicit Riesz comparison, or establish the percolation moment
limits.  The source-test moment estimate is conditional on the explicit candidate
formula `hN`; it is not a canonical-`N` existence theorem or a signed-test theorem.

## Verification

All files were checked separately under Lean 4.35.0 with the required flags, own
root, and own artifacts (no package-wide build):

```
lake env lean -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true -R "$OWN" \
  -o "$OWN/.build/<Module>.olean" -i "$OWN/.build/Module.ilean" \
  "$OWN/<Module>.lean"
```

`Defs.lean`, `Basic.lean`, `Position.lean`, and `Audit.lean` pass.  The corresponding
logs are `strict-Defs.log`, `strict-Basic.log`, `strict-Position.log`, and
`strict-Audit.log`.  `Audit.lean` prints axioms for all substantial exports; every
entry reports only `propext`, `Classical.choice`, and `Quot.sound`.  Downstream own
imports used `LEAN_PATH="$OWN/.build:$LEAN_PATH"` so each module resolved to its
matching own artifact.
