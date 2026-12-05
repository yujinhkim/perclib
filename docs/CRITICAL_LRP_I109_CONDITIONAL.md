# I.1.9 — conditional high-dimensional superprocess assembly

## Recommendation

**Conditional FULL for I.1.9 only at the precise scope of
`PercLib.CriticalLRP.LevyAnalysis.I109.theorem_I_1_9_standardCoupling`.**
This is not an unconditional canonical-model instantiation, and it does not
promote I.1.17, I.5.32, I.5.33, I.5.34, or I.5.49 beyond their existing scope.
Every input listed under “Remaining inputs” is still required and unproved by
this packet unless production already proves it separately.

The production integration candidate is exactly:

```
src/PercLib/CriticalLRP/LevyAnalysis/I109/Basic.lean
  -> PercLib/CriticalLRP/LevyAnalysis/I109/Basic.lean
```

It is self-contained and imports production modules only. The other component
files and `scripts/assemble_basic.py` are provenance and are not required when
integrating `Basic.lean`.

## Source statement checked

Read directly from the attached `tom1.pdf`, pp.11–12, and from the I.5.4 proof
on paper-tex lines 2774–2862. The target at fixed $\lambda>0$ is weak
convergence of
$$\eta(R)^{-1}\mathbb P_{\beta_c}\bigl(|K|\ge\lambda\zeta(R),
  \zeta(R)^{-1}\sum_{x\in K}\delta_{x/R}\in\cdot\bigr)$$
onto the canonical integrated superprocess excursion restricted to total mass
at least $\lambda$. The Gaussian/stable alternative and all three HD scale
regimes are retained. I did not substitute I.1.7’s volume tail, I.1.17’s
critical-dimensional theorem, or a scalar-profile limit.

`finiteScaledClusterMeasure_mem_massBarrier` proves the exact finite-cluster
threshold equivalence `mass ≥ lam ↔ |K| ≥ lam * ζ` at positive `ζ`.
`normalizedClusterLaw` uses the actual `ENNReal.ofReal (η R)⁻¹` weight.
`uncutThresholdLaw` is the restriction of that measure to the closed mass
barrier. `standardCutoffCoupling M r` is the production shift coupling whose
first coordinate is `M.cutLaw r` and whose added configuration is shifted from
the cutoff to the full critical kernel. The standard-coupling capstone uses
`r = σInv (s * R)`; `unionConf` supplies its uncut coordinate.

`CanonicalCandidate.sourceGreen` uses `stableGreenEReal` with the actual source
norm in the stable branch and `transportedGreenReal` with the identified
positive-definite covariance, covariance root, and Jacobian in the Gaussian
branch. `momentFormula` is the exact source (I.1.11), with compact nonnegative
tests and `canonicalMomentDiagram`’s non-plane labelled-tree coefficient
`2^(2n-2)`. `FarScalePackage.regime` is `HD M`, not `HDplus`/Hydro.

## New compiled mathematics

1. **Joint-marginal cutoff-to-uncut transfer.**
   `tendsto_uncut_of_coupled_marginals` proves the three-$\varepsilon$ step from:
   * exact equality of the uncut and cutoff marginals of one supplied joint
     family;
   * fixed-`s` inner limits and the outer limit of those inner limits; and
   * for every `ε>0`, a positive fixed `s₀`, then for every `s≥s₀`, eventual
     joint functional error `<ε` as `R→∞`.

   No coupling is inferred from convergence of the separate marginals, and no
   uncut convergence rate is assumed. The source specialization uses
   `cutoffFunctionalExpectation` for the uncut/cutoff expectations, and
   `cutoffFunctionalExpectation_eq_I533` proves it is definitionally the
   accepted I.5.33 cutoff expectation for `untruncatedObservable`.
   `uncut_singleObservable_tendsto_of_I533_and_coupling` records the literal
   single-observable transfer to `canonicalExpectation`.

2. **Finite-threshold weak convergence from moments.**
   `tendsto_finiteThreshold_of_moments` takes bounded mass-windowed mixed
   threshold moments, support above a positive mass threshold, positive target
   mass, and tightness of the *normalized* laws. A continuous mass ramp derives
   total-mass convergence; eventual nonzero normalization is proved, and the
   production `I117.RandomMeasure` separating-algebra theorem gives weak
   convergence of the normalized laws. Mathlib’s normalization theorem then
   gives weak convergence of the finite measures. No weak-limit or abstract
   moment-determinacy premise is supplied.

3. **Actual finite cluster carrier.**
   `finiteScaledClusterMeasure` uses the genuine I.5.33 scaled counting measure
   on finite clusters and a cemetery-zero default otherwise. Its underlying
   measure is proved equal to I.5.33’s measure on every finite cluster, and its
   mass is proved exactly `|K|/ζ`. Almost-sure critical finiteness is an
   explicit input to the source-facing assembly rather than a hidden theorem.

4. **Exact measure/finite-measure adapter.**
   `integral_uncutThresholdLaw` pulls the mass-barrier restriction through the
   empirical map using measurability, rewrites the restricted source integral
   as its threshold indicator, and uses critical almost-sure finiteness to
   identify the integral with the literal `η⁻¹`-weighted uncut expectation.
   There is no totalized-ENNReal cancellation.

5. **Complete mixed-moment and weak-limit assembly.**
   `uncutThresholdMoments_tendsto_of_coupling` derives every bounded
   mass-windowed mixed **uncut** threshold moment from the cutoff threshold
   double limit and the joint error. It does not take uncut moments as input.
   The remaining theorems feed these derived moments into the finite-measure
   weak-limit theorem and attach the three exact scale packages.

`FarScaleAsymptotics` preserves the distinct alternatives:
* $\alpha>2,d>6$: `ζ ~ cζ R^4`, `η ~ cη R^(-2)`;
* $\alpha=2,d≥6$: `ζ ~ cζ R^4 (log R)^(-2)`, `η ~ cη R^(-2) log R`;
* $\alpha<2,d>3α$: `ζ ~ cζ R^(2α)`, `η ~ cη R^(-α)`.

## Remaining inputs — visible, narrower than the target, and unproved here

### A. `N : CanonicalCandidate M D`

The candidate canonical excursion measure is supplied, not constructed. Its
fields require: zero-measure nullity; the actual spatial labelled-tree moment
formula; finite and positive mass at every positive threshold; no atom at each
positive total-mass level; and a nonzero finite constant in the exact
$\lambda^{-1/2}$ threshold tail. The stable/Gaussian displacement data `D` are
also inputs. The Dirac total-mass carrier is not used as a substitute for this
spatial object.

### B. `S : FarScalePackage M ζ η`

`S.regime`, `ζ→∞`, `η→0`, and the three-branch asymptotics are returned from
the preceding scale input, not reproved. Nonnegativity requires `0 < ζ R` and
`0 ≤ η R` for the source-facing threshold adapter.

### C. Carrier and topology coherence

`ThresholdCouplingInputs.empirical_measurable` requires measurability of each
finite rescaled-cluster map; `critical_finite` requires almost-sure critical
finiteness. The outer `BorelSpace (FiniteMeasure (Ec M.d))` and
`PolishSpace (FiniteMeasure (Ec M.d))` compatibility instances remain explicit;
they are not inferred from the total-mass model.

### D. `ThresholdCouplingInputs.doubleLimit`

For each bounded continuous mass window `g` with `g 0 = 0` and every tuple of
nonnegative bounded continuous spatial tests, this supplies all fixed-positive-
`s` inner limits of the **cutoff** threshold functional and the outer `s→∞`
limit to the canonical threshold moment. Discharging it requires the existing
I.5.33 input packages, relaxation of compact mass windows, mixed-moment
polarization, and the canonical no-atom/tightness threshold step. It is not the
uncut weak limit and does not assume the uncut threshold moments derived here.

### E. Joint coupling identities and fixed-`s` functional error

`uncutMarginal` and `cutoffMarginal` identify the two exact marginals of the
standard shift coupling. `error` requires the fixed-`s`, eventual-in-`R` bound
on the joint *functional* error, uniformly in the displayed way for every
window/test tuple. Deriving it from (I.5.49) still needs the local Lipschitz or
moment-domination control for those observables; the scalar added-mass tail
alone is not claimed to suffice. These fields do not assert convergence of the
uncut law.

### F. `ThresholdCouplingInputs.tight`

This is genuine tightness of the normalized finite threshold measures. It must
be obtained from I.5.32’s weighted two-parameter tightness together with the
threshold-mass normalization/control. Probability tightness alone is not
silently promoted to weighted uniform truncation.

No item is called `hTarget`; no field asserts the final uncut moment limit or
weak limit. If the coordinator judges that D–F are not yet adequately narrowed
by source proofs, the independently useful compiled fallback is the
joint-marginal transfer plus finite-threshold weak-convergence theorem and
carrier adapter, with the full-row recommendation accordingly reduced to
PARTIAL rather than any source or coefficient change.

## Verification

Production was read-only throughout; no checkout, reset, commit, package-wide
build, `lake clean`, or production file write was run. The attached PDF,
current paper text, coverage row, and current I.5.33/I.1.17/I.5.32 sources were
used, including uncommitted production integrations.

Run `./validate.sh` in this member directory. It uses current production Lake
and the exact focused command:

```
lake env lean -R "$OWN/src" \
  -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true \
  -o "$OUT/Basic.olean" -i "$OUT/Basic.ilean" \
  "$OWN/src/PercLib/CriticalLRP/LevyAnalysis/I109/Basic.lean"
```

It also rejects `sorry`, `admit`, `native_decide`, global `axiom`, and
`sorryAx`. The script performs no package-wide build and needs no import
overlay because `Basic.lean` imports production modules only.

**Final run: `./validate.sh`, exit status 0.** The exact complete successful
output is `strict-check.log`. All fourteen substantial exported theorems have
`#print axioms` audits there, and every audit contains only `propext`,
`Classical.choice`, and `Quot.sound`.

Final source SHA-256:

```
03c8aafeb7570da696cc0ea9dadeca29540bc6ae073f8c97dba6bcd312d34644  src/PercLib/CriticalLRP/LevyAnalysis/I109/Basic.lean
```
