# Source comparison: Corollary I.4.8 (p.37)

## Verdict

**FULL for the assigned arbitrary-normalized-source Corollary I.4.8 target.**
The final theorem preserves the actual infinite-lattice statement and keeps
exactly the two already-named probabilistic inputs `SubcriticalFiniteMean` and
uncut critical-mean divergence. Compact absolute continuity, the a.e. cutoff
ODE, moment finiteness, normalization, and the extended-real liminf conversion
are proved here or in the accepted handoff. No analytic target assumption is
left visible in arbitrary form.

This verdict does not assert sharpness, critical-mean divergence, or any other
paper row. In particular it is not a promotion of Lemma I.4.1 or Proposition
I.4.2.

## Exact source statement

Hutchcroft, *Critical long-range percolation I*, arXiv:2508.18807v1, Corollary
I.4.8, supplied PDF p.37 (production `.scratch/source/paper-tex.txt`,
lines 963--967):

```text
liminf_{r -> infinity} r^(-alpha) E_{beta_c,r}|K| >= alpha / beta_c .
```

The proof says only that `E_{1,r} >= 0` and `E_{0,r} -> 0`, for arbitrary `d`
and `alpha`. The implicit model is the normalized model of Definition I.1.3.
The preceding analysis uses sharpness through strict cutoff domination to make
the infinite-volume Russo/moment calculations finite, and uses divergence of
the uncut critical first moment when passing the reciprocal ODE to infinity.

## Formal theorem and every retained input

`PercLib.CriticalLRP.I48General.liminf_cutMassAt_of_sharpness` has the
conclusion

```lean
((M.α / (M.betaCrit : ℝ) : ℝ) : EReal) ≤
  liminf (fun r : ℝ =>
    ((r ^ (-M.α) * (M.cutMassAt r 0).toReal : ℝ) : EReal)) atTop
```

for `M : SourceModelData`, with precisely

```lean
hsub : M.SubcriticalFiniteMean
htop : M.uncutMean M.betaCrit = ⊤
```

as hypotheses beyond `M`. The first is the named finite uncut mean at every
strictly subcritical intensity. The second is the actual uncut critical first
moment, not zero critical percolation probability and not a finite-window
surrogate. `betaCrit > 0` is derived from `htop`. Exactly these same two named
inputs were exposed by the accepted predecessor; this submission removes its
additional compact-AC and standardized-a.e.-ODE premises.

The `EReal` liminf is intentional: it also handles an infinite liminf without
the totalized real-liminf convention. Cutoff moments are proved finite before
`ENNReal.toReal` is used. The normalization is the literal normalized source
norm and source `rpow`; there is no canonical-power or finite-window kernel.

## What is discharged

`SourceModelData` supplies positive `alpha`, positive dimension, the unit-volume
normalized source norm, nonnegative antitone differentiable `K`,
`K r = ∫_{s>r} |deriv K s|`, and the normalized measurable logarithmic error for
`|deriv K|`. The source tail envelope is obtained from `M.exists_deriv_bounds`.

`hsub` supplies all fixed-positive-radius cutoff moments through the strict
subcritical domination theorem `cutMoment_ne_top_of_subcritical_first`. It is
used only where the source's cutoff analysis invokes sharpness. No proof of
`hsub` itself is claimed.

The accepted corner-safe liminf module supplies
`I48Completion.liminf_cutMassAt_of_sharpness_of_ac_ae`: given compact AC and the
standardized ODE, it derives positivity, divergence of the real cutoff mass,
`0 ≤ E1 ≤ 1`, `E0 -> 0`, and the sharp EReal constant. This submission proves
both of its model inputs rather than passing them as hypotheses.

## New proof of the integrated Russo identity and AC/ODE

1. `intervalIntegral_sMomentInfFlux_singleton_eq_cutTwoPoint_sub_of_kdiff`
   applies the established no-continuity theorem
   `intervalIntegral_infFluxOf_eq_sub` to the singleton indicator. Finite-edge
   Russo differentiation needs only `K_diff`; dominated convergence of integrated
   window fluxes needs no `ContinuousAt (deriv K)` and no continuity of the limit
   flux. The conclusion is the actual infinite-lattice two-point increment.
2. `lintegral_tsum_sMomentInfFlux_eq_ofReal_sub_of_kdiff` and
   `intervalIntegral_tsum_sMomentInfFlux_eq_sub_of_kdiff` sum those identities
   using the existing vertex exhaustion, Tonelli convergence, and measurable
   window fluxes. Neither finite-vertex Russo continuity nor locally uniform
   flux convergence is assumed.
3. `intervalIntegral_rhsScalar_eq_sub_of_offCornerWindow_of_subcritical`
   identifies the summed infinite-lattice flux with `rhsScalar` and proves the
   off-corner interval identity with moments furnished by `hsub` and interval
   bounds from `M.exists_deriv_bounds`. Finite edge windows are only an
   approximation device in the proof; no finite-window law replaces the
   infinite-lattice cutoff law.
4. `exclScalar_eq_zero_of_nonpos` computes the off-support value. Then
   `measurable_exclScalar_of_subcritical` and
   `measurable_rhsScalar_of_subcritical` use right continuity of the excluded
   mass and `measurable_deriv`, not `C¹` regularity.
   `intervalIntegrable_rhsScalar_of_subcritical` adds the compact moment/weight
   bound needed by primitive consistency.
5. `integral_rhsScalar_eq_sub_of_cornerRadii_of_subcritical` applies
   `SmwywszgoM5.integral_eq_sub_of_offCorner` to the finite corner set on the
   full closed interval. This is the actual attained-radius treatment: continuity
   glues the primitive identity across corners; no two-sided corner derivative
   is asserted.
6. `ac_ae_cutMassReal_ode_tail_of_subcritical` obtains compact AC from the
   integral representation and the a.e. derivative by Lebesgue differentiation,
   then standardizes it using `rhsScalar_eq_ode_at`. No AC or ODE appears as an
   assumption. The final `liminf_cutMassAt_of_sharpness` composes this with the
   accepted EReal comparison.

For additional corner verification, the auxiliary theorem
`oneSided_cutMassReal_of_attained_of_subcritical` explicitly gives the strict
left and closed right derivative values and their positive activation-shell
discrepancy under its stated tail regularity. The final liminf does not depend
on that stronger auxiliary regularity.

## Remaining premises and gaps (complete list)

For the final I.4.8 theorem, **only `hsub` and `htop` remain**, exactly listed
above. They are named inputs from the predecessor/source analysis and are not
silently discharged. There are no remaining AC, ODE, `C¹`, excluded-mass
continuity, summed-flux continuity, finite-moment, normalized-error,
measurability, HD, triangle, Hydro, or first-moment-asymptotic premises.

Out of scope: proving `hsub`, proving `htop`, proving `E1 -> 0`, proving an
upper first-moment bound, the full Proposition I.4.2 asymptotic/log-error, and
the false every-attained-radius two-sided derivative of Lemma I.4.1. No such
claims are made here and no other row is promoted by this file.

Forbidden replacements were not used: no `cutoffPiFamily`, no finite-window law
as the infinite-lattice conclusion, no `toReal ⊤ = 0` inference, no `disjSet`
for `apartSet`, and no unproved Proposition-I.4.2/HD/hierarchical/limiting-
process premise. No `sorry`, `admit`, `native_decide`, or custom axiom occurs.

## Validation

From this member directory, `./build.sh` runs exactly

```bash
lake env lean -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true \
  /absolute/private/path/to/Basic.lean
```

after `cd` to the read-only production worktree merely to select Lake's
environment. It runs no package-wide build and writes only `build.log` here.
The successful log reports only `propext`, `Classical.choice`, and `Quot.sound`
for every printed target, including `liminf_cutMassAt_of_sharpness`.


## Production integration

The audited file is now `PercLib/CriticalLRP/Analysis/Cutoff/I48Source.lean`. The strict production check repeats the final theorem and intermediate integrated-Russo results. The older analytic-history document `docs/CRITICAL_LRP_I48.md` is retained unchanged.
