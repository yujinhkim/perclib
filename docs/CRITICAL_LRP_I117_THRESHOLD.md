# I.1.17 — normalized moments, high-mass removal, and threshold Portmanteau

## Recommendation and exact scope

**Recommend conditional FULL for the isolated I.1.17 threshold-law assembly in
`I117/Threshold/Basic.lean`, with every hypothesis below kept explicit. This
is not an unconditional canonical-model instantiation and not a claim that the
percolation inputs have been proved.** If the ledger reserves FULL for a
single model-specific capstone rather than this conditional source-assembly
scope, retain PARTIAL until the adapter in “Remaining model inputs” is built;
there must be no relabelling based only on the older scale or moment-algebra
packages.

The new final carrier theorem is
`I117.Threshold.tendsto_finiteMeasure_thresholdLaw`. For every bounded
continuous real `F` it proves

```
Tendsto (fun i => ∫ μ in {μ | lam ≤ (μ.mass : ℝ)}, F μ ∂Λ i) l
  (𝓝 (∫ μ in {μ | lam ≤ (μ.mass : ℝ)}, F μ ∂N)).
```

Thus the threshold is the actual random total mass, definitionally matching
`|K| ≥ λ ζ(r)` after the source normalization. The input `hwin` concerns only
compact trapezoidal mass windows, not the desired threshold law. The separate
`tendsto_weightedLaw_of_windowedMoments` derives such a windowed law from raw
moments, its degree-zero total mass, normalized tightness, and a nonzero
limiting weighted law. `tendsto_weightedMoments_of_sourceMoments` and
`tendsto_weightedMass_of_sourceMoment` expose exactly the raw-moment and
degree-zero inputs; no target-shaped `hTarget` is present.

## Source fidelity

Checked against supplied `tom1.pdf`, PDF pp. 17–18, and production
`paper-tex.txt` lines 323–333 (statement), 2776–2864 (the I.5.4 assembly).
The source claims the `η(r)⁻¹`-normalized uncut law above `|K| ≥ λζ(r)` tends
to canonical `N` above total mass `λ`, with
`ζ = E|K|²/(4E|K|)` and `η = 4(E|K|)²/E|K|²`. The existing production scale
package and its normalized source norm are unchanged. In particular, the
separate canonical-motion input must have the exact stable density
`α/(α+d) * ρ(x)^(-d-α)` at the actual normalized source norm `ρ`. No Euclidean
replacement, Brownian branch, unsafe cutoff family, or additive-rate revival
is made here.

The proof follows the source's last steps rather than assuming their outcome:
I.5.32 controls high mass, I.5.33 and the fixed-s coupling produce compactly
windowed moments, and zero canonical level mass permits the Portmanteau
replacement by `{mass ≥ λ}`. The threshold uses closed `Ici`, exactly as the
paper. Every `λ` is strictly positive.

## New compiled mathematics

1. `massWindow` is a continuous trapezoid supported in `[a/2,M+1]`, equal to
   one on `[a,M]`; `massWindowCcb` packages it in the same `C_cb` type as the
   existing moment algebra and vanishes at zero. `hasCompactSupport_massWindow`
   proves compact support rather than asserting it.
2. `tendsto_integral_of_compactWindows_of_tail` removes the upper compact
   support cutoff. The independently checked estimate
   `dist_integral_massWindow` bounds each error by
   `2 * ‖F‖ * measure{mass > M}`. The source-tail premise is eventual in the
   radius filter, not incorrectly required for all early indices.
3. `tendsto_integral_lowerRamp` and `tendsto_integral_upperRamp` prove the
   canonical-side threshold approximation by dominated convergence. The lower
   ramp genuinely consumes `N {mass = λ} = 0`; the upper one does not hide a
   second atom assumption. Positive-level finiteness supplies the common
   integrable majorant. Signed observables follow by adding `‖F‖`, not by an
   invalid ENNReal subtraction.
4. `tendsto_weightedLaw_of_windowedMoments` normalizes a finite weighted law,
   derives all normalized algebra integrals from raw moments and total mass,
   invokes the existing separating-algebra/tightness theorem, and reconstructs
   the finite weighted law. It does not assume moment determinacy or any weak
   limit as an input. Zero early weighted laws are harmless because the limit
   weighted mass is nonzero; no custom cemetery axiom is used.
5. The two adapters identify weighted moments by `windowMul` and identify the
   degree-zero total mass with the raw `n = 0`, empty-test-tuple moment. A
   previous attempt to infer mass from the already weighted moments was
   rejected: that would confuse `w` with `w²`; the compiled interface now
   keeps the degree-zero raw moment as the correct independent input.

All substantial exports have `#print axioms` audits in
`out/strict-check.log`; every report contains only `propext`,
`Classical.choice`, and `Quot.sound`.

## Every remaining input (none is proved here for the canonical model)

1. **Actual source carrier.** Construct the finite empirical cluster measure,
   including infinite-cluster/default and measurability issues, identify its
   total mass with `|K|/ζ(r)` on finite clusters, and set `Λ_R` to precisely
   `η(r)⁻¹` times its uncut law. The capstone begins after this normalization.
2. **Canonical `N`.** Supply the genuine integrated symmetric-α-stable
   superprocess excursion measure, its canonical moment identity, the exact
   normalized-source-norm spatial Levy density, and its identification with
   the `N` used in the source moment limits. The Dirac mass projection is not
   sufficient. This package constructs no canonical `N`.
3. **Uncut raw moments.** Supply `hSource`: convergence of every compactly
   supported `g` with `g 0 = 0`, every finite nonnegative bounded-continuous
   test tuple and every order, for both `Λ_R` and canonical `N`. This includes
   degree zero. If starting from I.5.33's printed single-test powers, the
   finite polarization to mixed tuples remains an explicit algebraic duty.
   No fake generic moment shortcut is used.
4. **I.5.33/fixed-s cutoff-to-uncut input.** The uncut raw moments in item 3
   still require the conditional I.5.33 inner/outer limits and the genuine
   fixed-s (I.5.49) functional coupling error. The existing
   `tendsto_uncut_of_iterated_tendsto_of_eventually_error` is the intended
   diagonal step, but this packet does not prove I.5.49, discharge its four
   I.5.33 truncation families, or replace fixed `s` by `s_R`.
5. **Finite weighted laws.** For each trapezoid `w`, construct `Γ_R` and `G`
   with the exact `withDensity`/integral identities `hWi`, `hWN`, prove the
   canonical weighted law is nonzero, and supply tightness of the normalized
   weighted family. This is not inferred from probability tightness alone.
   The required Polish and Borel compatibility instances on `FiniteMeasure E`
   also remain explicit model/carrier obligations.
6. **Tails and levels.** Supply the eventual uniform real high-mass tail
   estimate for `Λ_R` and `N`, every positive-level finiteness bound for `N`,
   and `N {mass = λ} = 0` at the chosen `λ`. Stable total-mass tail arithmetic
   can justify these only after the genuine spatial canonical `N` has been
   identified; it is not donated by the Dirac projection.
7. **Composition.** The production adapter must choose `w = massWindowCcb`
   for each `0 < a < M`, apply the two raw-moment adapters and normalized
   weighted-law theorem to obtain `hwin`, and then invoke
   `tendsto_finiteMeasure_thresholdLaw`. The components prove this
   composition's mathematical content, but no model-specific record freezing
   `M`, `Λ_R`, `N`, or stable-motion identification is contained in this
   packet.

These are genuine remaining inputs, not assertions that conditional FULL is
unconditional. If they are too broad for the coordinator's source-review
standard, the independently checked high-tail and no-atom threshold theorems
still form a substantive PARTIAL component; the exact obstacle is the
model-level instantiation just listed, not the analysis in this file.

## Validation

Run `./build.sh` in this member directory. It uses current production Lake,
Lean 4.35.0, private `-R`, import-matched outputs, and exactly

```
lake env lean -R "$OWN/src" -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true \
  -o "$OWN/out/PercLib/CriticalLRP/I117/Threshold/Basic.olean" \
  -i "$OWN/out/PercLib/CriticalLRP/I117/Threshold/Basic.ilean" \
  "$OWN/src/PercLib/CriticalLRP/I117/Threshold/Basic.lean"
```

It checks forbidden constructs and `sorryAx`, writes only this member
directory, and performs no package-wide build. Production and sibling files
are read-only. The complete successful transcript is `out/strict-check.log`,
with source and artifact hashes beside it.
