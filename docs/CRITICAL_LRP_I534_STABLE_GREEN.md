# I.5.34 stable Green integration — compiled partial, not FULL

## Source scope checked

I read Lemma I.5.34 and its proof in Hutchcroft, *Critical long-range percolation I*,
arXiv:2508.18807v1. The statement is
`N[|μ[φ]|^p] ≤ C(φ)^p p!` for every continuous compactly supported real `φ`
and every integer `p ≥ 1`. The proof reduces to compact-set mass moments and
then cites the branching-random-walk diagram arguments [9,11], saying that they
extend to superprocesses. It does not construct the canonical excursion measure
in that proof and does not give a stable heat-kernel estimate.

The Brownian comparison in production was not reproved. The new work concerns
only the stable representative and exact time integration.

## Compiled exports

`PercLib/CriticalLRP/LevyAnalysis/I534/StableGreen/Basic.lean` proves:

1. `stableGreenEReal_eq_integral_ae_global`.
   For `0 < α < 2` and `α < d`, production's real source-stable Green density
   equals the ordinary positive-time Bochner integral of
   `piInfETransitionReal` **globally almost everywhere**. This lifts
   `SourceSpace.stableGreenEReal_eq_integral_ae` from compact sets to
   `MeasureTheory.volume` using `compactCovering` and `ae_restrict_iUnion_iff`.
   No values are chosen on null sets.

2. `lintegral_Ioi_le_riesz_of_two_bounds`.
   For `0 < α < d`, nonnegative `A,B`, positive `R`, and `f : ℝ → ℝ≥0∞`, if
   `f t ≤ ofReal (B*t*R^(-d-α))` on `Ioc 0 (R^α)` and
   `f t ≤ ofReal (A*t^(-d/α))` on `Ioi (R^α)`, then
   `∫⁻ t in Ioi 0, f t ≤ ofReal ((B/2 + α*A/(d-α))*R^(α-d))`.
   The proof is an exact interval split and the two power integrals. In
   particular, the exponents are preserved, with no logarithmic loss:
   `R^(2α)*R^(-d-α) = R^(α-d)` and
   `(R^α)^(1-d/α) = R^(α-d)`.

`PercLib/CriticalLRP/LevyAnalysis/I534/StableGreen/Audit.lean` prints axioms
for both exports. All are exactly `[propext, Classical.choice, Quot.sound]`.

## Exact remaining Green-comparison blocker

The missing analytic input is an actual theorem for production's continuous
stable density `piInfEDensity`: there are finite source-dependent `A,B` such
that for every positive `t` and nonzero `x`,

```
piInfEDensity S hα hα2 t x ≤ A*t^(-d/α)
piInfEDensity S hα hα2 t x ≤ B*t*‖x‖^(-d-α).
```

Production already proves the first bound in
`abs_piInfEDensity_le_time_rpow`; the second, off-diagonal bound is absent.
The first bound alone cannot control the small-time Green integral at `x ≠ 0`.
The new scalar theorem is precisely the final time-integration step once both
bounds are proved; it does not assume those bounds as hypotheses on the stable
process and consequently is not advertised as a stable comparison.

The needed estimate is standard but nontrivial. Bogdan, Sztonyk and collaborators'
*Transition density estimates for jump Lévy processes* (arXiv:1006.5602), in the
literature discussion after its main theorem, records the Głowacki–Hebisch result:
if `ν(dx)=|x|^(-α-d)g(x/|x|)dx` with bounded `g`, then
`p_t(x) ≤ C min(t^(-d/α), t*|x|^(-d-α))`. This was checked against the primary
HTML source. Production's stable Levy density is `‖x‖ρ(x/‖x‖)^(-d-α)`, with the
source norm continuous and positive on the Euclidean unit sphere; thus its angular
factor is bounded. Formalizing the heat-kernel theorem and this instantiation is
the outstanding analytic work, not merely invoking `stableGreenEJointDensity` as
an abstract Riesz kernel.

There is also a representative/interface distinction. `stableGreenEJointDensity`
is a Radon–Nikodym representative and its fixed-time continuous-density identity
is almost-everywhere. Arbitrary RN representatives cannot be expected to satisfy
a pointwise Riesz bound at every point. A completed diagram proof must either use
an almost-everywhere comparison and transport it through the translation-invariant
finite spatial integrals, or use a fixed measurable time-integral representative.
The new global identity supplies the genuine real-valued a.e. interface but does
not by itself prove that tree-diagram transport. No false pointwise claim for an
arbitrary RN representative is made.

## Canonical-moment blocker (separate)

No canonical excursion measure was constructed, no `HasCanonicalMomentFormula`
instance was proved, and no repeated-`N`-moment estimate is claimed. After the
Green comparison, the existing labelled source tree assembly would still require
an actual canonical `N` satisfying formula (I.1.11) with the same stable Green
kernel. A candidate abstract diagram functional is not a substitute. Signed
compactly supported tests also remain outside the nonnegative diagram component.
Accordingly this artifact is a compiled partial and I.5.34 is not FULL.

## Verification and logs

Toolchain: production `lake env lean --version` reports Lean 4.35.0. I did not
modify production, run a package-wide build, clean Lake, or change dependencies.

Both files were checked with `warningAsError=true`, `autoImplicit=false`, and
`weak.linter.mathlibStandardSet=true`, own `-R`, and import-matched outputs
`.../StableGreen/Basic.olean` and `.../StableGreen/Audit.olean` (plus `.ilean`).
The downstream check used a symlink overlay wholly inside own `.build` so the
4.35 module loader resolved own `PercLib` artifacts before production artifacts;
production was read-only. The effective focused commands were:

```
lake env bash -c 'export LEAN_PATH="$1/.build:$LEAN_PATH"; lean \
  -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true -R "$1" \
  -o "$1/.build/PercLib/CriticalLRP/LevyAnalysis/I534/StableGreen/Audit.olean" \
  -i "$1/.build/PercLib/CriticalLRP/LevyAnalysis/I534/StableGreen/Audit.ilean" \
  "$1/PercLib/CriticalLRP/LevyAnalysis/I534/StableGreen/Audit.lean"' _ "$OWN"
```

`Basic` used the identical flags with `Basic.olean`/`Basic.ilean` and its `.lean`
path. Both commands exited 0. `strict-Basic.log` is empty (no diagnostics).
`strict-Audit.log` contains only the two accepted axiom reports. A scan of own
`PercLib` found no `sorry`, `admit`, `native_decide`, or custom `axiom` token.

No source error was found in Lemma I.5.34, so no erratum is asserted. The
identifiers in the final gaps are mathematical and formalization gaps, not a
literal counterexample to Hutchcroft's statement.
