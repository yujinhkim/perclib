# Proposition I.4.2: complete arbitrary-source first-moment assembly

## Result and scope

`Analysis/Cutoff/I42/Capstone/{Main,Audit}.lean` integrates the accepted
`smx7zten5/m1` capstone. Its public statement is

`PropositionI42Source.propositionI42_of_phase_disjunction`.

**I.4.2 is now FULL at the normalized-source, named-producer scope.** This is
the sixth new FULL result under the explicit 40-to-70 target, raising the
actual ledger to **46 FULL / 24 PARTIAL / 5 NOT FORMALIZED**: 24 additions
remain. No independent main-model instantiation, near-critical bound,
percolation sharpness proof or later theorem is implied by this implication.

Given `hsub : M.SubcriticalFiniteMean` and
`htop : M.uncutMean M.betaCrit = ⊤`, and one of

1. $3\alpha < d$;
2. $d=3\alpha$ together with genuine `Hydro M`;
3. finite actual open triangle plus $(M.nablaTail r).toReal \to 0$,

it proves $M.cutMassReal r / ((\alpha/\beta_c)r^\alpha)\to1$. Separately,
$3\alpha<d$ **or** finite actual open triangle plus
`IsLogErrorFunction (nablaTail).toReal` implies
`IsLogErrorFunction M.p2H`. No H-log assertion is made for the marginal Hydro
alternative. These are the two clauses of the paper, not a strengthened
third-phase hypothesis for the basic normalized limit.

## Case-3 log-error argument

The old wrapper needed a stronger `Analysis.LogRadialBound`; this capstone
uses only the actual tail log error assumed by the statement.

1. `isLogErrorFunction_cutE1_of_nablaTail` uses the proved two-scale bound
   $$cutE1(r)\le 2^d\left(2^d(\nabla_0 r^{-d/2}+\nabla_{\sqrt r})\right)$$
   eventually, with the finite actual open triangle supplying $\nabla_0<∞$.
2. The first summand is a negative power, and $\nabla_{\sqrt r}$ remains a
   logarithmic error by the verified positive-power composition. Closure under
   addition and constant multiplication gives the exact majorant. Global
   `CutoffDefect.measurable_cutE1` and finite-moment/nonnegativity produce the
   full `IsLogErrorFunction` of the genuine `PivotFlux.cutE1 M`.
3. `isLogErrorFunction_p2H_of_triangle_logTail` combines the defect with the
   unconditional `cutE0` log error using the exact `1-(1-E0)(1-E1)` formula
   and an eventual constant bound. This yields the composite ODE error as a
   log-error function, not merely a convergence-to-zero hypothesis.
4. Compact absolute continuity and the arbitrary-source a.e. Russo/ODE capstone
   feed `CornerSafe.first_moment_error_logIntegrable_ae`; exact algebra
   identifies the resulting normalized error with `M.p2H` on a positive tail.

Thus no desired `p2H` or `cutE1` log property, pointwise radial rate,
`LogRadialBound`, `hT3`/`hgap`, finite-window substitution or infinite-real
cancellation is introduced. The sharper source log-error type includes the
zero limit, supplied by the real first-moment asymptotic.

Cases 1 and 2 use the completed `PropositionI42Source.caseOne/caseTwo`
capstones, including their named phase-inputs. Cases 3 and the basic
three-alternative wrapper use the completed `caseThree` producer. The open
triangle tail and criticality remain named source-model inputs; none is
manufactured from HD or from the desired error statement.

## Validation

Source: arXiv:2508.18807v1, Proposition I.4.2 and its proof (text lines
858--876 and 1108--1110). Production base
`02feb43807cc159ad3ae2fb37bae8b8dfab7a480`, Lean 4.35.0. Independent
capstone and separate-axiom audit:
`.scratch/ongoing-validation/i42-capstone-review.log`. Migrated strict build:
`.scratch/ongoing-validation/i42-capstone-integrated-focused.log`.
The three audited exports have only `propext`, `Classical.choice`, and
`Quot.sound`. Migration changed imports and added the audit docstring only.

Subsequent `lake build --wfail PercLib` and
`python3 scripts/check_import_closure.py PercLib --exclude-quarantined`
passed with **2,107 modules**, recorded in
`.scratch/ongoing-validation/i42-capstone-parent-build.log`.
The earlier incomplete branch discussion is retained only as documented
history in `CRITICAL_LRP_I42_DEVELOPMENT_HISTORY.md`.
No production-wide final mirror/axiom dump, dashboard, release, commit, push,
PR or CI action is claimed.
