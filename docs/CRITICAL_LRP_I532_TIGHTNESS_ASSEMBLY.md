# I.5.32 uncut assembly and capped-mass estimate — PARTIAL

## Scope

The new file is `PercLib/CriticalLRP/LevyAnalysis/I532/TightnessAssembly.lean`.
It uses the actual `SourceModelData`, the independent shift coupling from
`I532/AddedMass/Basic`, and the source gyration events from `I532/EscapeMoment`.
It does **not** prove the full tightness lemma and does not assert internal
scaling limits or a canonical excursion measure.

## Proved additions

1. `clusterVol_unionConf_eq` gives the exact extended-cardinal identity
   `|K(ω ∪ η)| = |K(ω)| + |K(ω ∪ η) \ K(ω)|`. It requires no finiteness
   assumption. `clusterVolIn_unionConf_le` gives the corresponding windowed
   comparison, with total added mass on the right.
2. `uncut_bad_subset` splits both the uncut escape and total-mass thresholds
   between cutoff and added mass. `pairMeasure_uncut_bad_le` is the resulting
   four-event union bound.
3. `source_critical_bad_le` transfers this inclusion through the coupling's
   exact union and first marginals. The left side is the literal uncut
   `M.criticalLaw` joint escape/total-mass event; the cutoff terms use
   `M.cutLaw r`, and the remaining terms are the actual added-cluster tails.
4. `source_minGhostFactor_mul_critical_bad_le` applies the real-threshold
   capped ghost theorem to both added tails. It retains the minimum of the two
   ghost-restoration factors on the left, so no possibly-zero factor is divided
   out and no stochastic-domination substitute is used.
5. `lintegral_min_natCast_le_of_tail` proves the finite discrete layer-cake
   bound for an integer-valued variable under an actual `C n^{-1/2}` tail
   envelope. It has no second-moment term.
6. `lintegral_min_one_inv_natCast_mul_le_of_tail` scales this exact bound to
   `min 1 (N⁻¹ X)` on the same infinite law.
7. `cutLaw_cappedClusterMass_inv_nat_le` specializes to the genuine cutoff
   cluster with `D * G = N⁻¹`, using `cutLaw_tail_le_criticalLaw` and the uncut
   critical tail envelope. Its direct normalization,
   `cutLaw_cappedClusterMass_inv_nat_div_sqrt_le`, concludes
   `∫⁻ cappedClusterMass D G ≤ ENNReal.ofReal (2*C/√N)`.

These results close the uncut union-assembly clause and provide a genuine
natural-scale capped-mass estimate behind (I.5.50). They are not merely a
rename of the pre-existing coupling or of the escape Markov bound.

## Exact remaining gaps

1. **Coupling constants and ghost scale:** instantiate `D`, `G`, and `h` for
   `r = σ⁻¹(sR)`, prove the required shifted-edge sum and ghost-hit bounds from
   the source HD/two-point/I.3.4 inputs, and identify their asymptotic ratios.
2. **Real-scale capped asymptotics:** `ζ(R)` is real, not a natural `N`. Replace
   the natural cap by the real scale through rounding/regular variation, prove
   the required smallness of `D*G`, and compare `(2C)/√N` with `η(R)` uniformly
   for large `R` and `s`. A uniform all-`n` envelope must be obtained from the
   actual predecessor tail result, or a direct asymptotic capped-moment version
   must be proved; no such envelope is assumed by the assembly theorem.
3. **Ghost restoration:** prove a uniform positive lower bound for
   `min (1-ghostW h^⌈za⌉) (1-ghostW h^⌈ma⌉)` at the chosen
   `h = ζ(R)⁻¹`, `za` and `ma`, then divide by that factor. The present theorem
   deliberately keeps this factor on the left.
4. **Gyration scaling (I.5.52):** connect `EscapeMoment` at `r = σ⁻¹(sR)`,
   escape threshold `zc = εζ(R)/2`, and `L = sR` to the required
   `O(η(R)/s²)` bound using the actual first-moment, second-spatial-moment,
   inverse-scale and regular-variation comparisons. None of these asymptotics
   is introduced as a hypothesis in the new file.
5. **Total mass:** combine the added-mass bound with the cutoff total-mass
   bound and the genuine uncut critical volume tail to choose `M`, including
   the normalized `η(R)⁻¹` bound.
6. **Uniform conclusion:** choose one common `s₀`, `M`, `R₀`, allocate the
   error budget among cutoff escape, cutoff mass and two added tails, and
   append the already-proved cutoff-to-uncut first inequality. This final
   budget and uniformity have not been formalized.

Thus the numbered row remains **PARTIAL**. In particular, this submission does
not claim (I.5.51) at its final scale, the full I.5.32 statement, or any result
from I.5.33 onward.

## Focused verification

Production was read-only and no package-wide build was run. The successful
focused command was:

```sh
lake env lean -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true -R "$OWN" \
  -o "$OWN/PercLib/CriticalLRP/LevyAnalysis/I532/TightnessAssembly.olean" \
  -i "$OWN/PercLib/CriticalLRP/LevyAnalysis/I532/TightnessAssembly.ilean" \
  "$OWN/PercLib/CriticalLRP/LevyAnalysis/I532/TightnessAssembly.lean"
```

The log is `strict-TightnessAssembly.log`; exit status is 0. Every substantial
export has `#print axioms`, and every printed set is exactly `propext`,
`Classical.choice`, `Quot.sound`. A source scan finds no `sorry`, `admit`,
`native_decide`, custom `axiom`, or `opaque` declaration.
