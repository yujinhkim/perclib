# I.5.32: source-faithful PARTIAL component

## Proved

File: `PercLib/CriticalLRP/LevyAnalysis/I532/EscapeMoment.lean`.

* `cutLaw_escape_or_mass_le_criticalLaw` proves the first probability comparison
  in Lemma I.5.32 on the actual `SourceModelData`. The event is the union of
  source-radius outside mass at threshold `z` and total mass at threshold `m`.
  The thresholds may be instantiated by `z = ε ζ(R)` and `m = M ζ(R)`.
* `cutLaw_escape_or_mass_div_le_criticalLaw_div` supplies the same comparison
  after division by a common nonnegative normalizer `η`.
* `ofReal_scaledRadius_mul_clusterVolIn_le_spatialMoment` is the pointwise
  inequality between the true infinite-cluster outside mass and the full radial
  spatial sum. It retains the explicit `srcUpperConst M.S` norm comparison.
* `mul_cutLaw_escape_le_gyrationMoment` and its division/η-normalized forms give
  the exact cutoff Markov bound behind (I.5.52), with RHS
  `M2.gyrationMoment M r`. No finite-window or full-model second-moment
  substitute is used.

All eleven exported theorems have `#print axioms` output in
`strict-EscapeMoment.log`, and every output is exactly the permitted
`propext`, `Classical.choice`, `Quot.sound` set.

## Exact remaining clauses (I.5.32 remains PARTIAL)

1. The standard-monotone-coupling added-mass estimate (I.5.51), uniformly for
   large `R` and `s`, is not proved. Production's stochastic domination and
   finite-range variation bounds do not supply it.
2. The decomposition of the uncut escape event into added mass and cutoff
   escape, followed by the union bound, is not assembled.
3. It remains to identify the RHS asymptotic: at `r = σ⁻¹(sR)`,
   `z = ε ζ(R)` and `L = sR`, prove that the normalized gyration ratio is
   `O(η(R)/s²)`. This requires the actual source first/second-moment and inverse
   scale comparisons; no such ratio is assumed here.
4. The full-model volume-tail choice of `M` from (I.3.4), and the final uniform
   choice of `s₀`, `M` and `R₀`, are not proved.
5. The file does not assert existence of internal `R`-limits or any other part
   of Lemmas I.5.33--I.5.37.

## Verification

Production checkout (read-only): `.scratch/critical-lrp-orchestration`.
Pinned toolchain: `leanprover/lean4:v4.35.0`; observed
`Lean (version 4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc)`.

The successful focused check was run from the production checkout with output
and logs in this member directory:

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true -R "$OWN" \
  -o "$OWN/PercLib/CriticalLRP/LevyAnalysis/I532/EscapeMoment.olean" \
  -i "$OWN/PercLib/CriticalLRP/LevyAnalysis/I532/EscapeMoment.ilean" \
  "$OWN/PercLib/CriticalLRP/LevyAnalysis/I532/EscapeMoment.lean"
```

Exit status: 0. No package-wide build was run. Production files were not
modified. This submission makes no FULL-ledger claim.
