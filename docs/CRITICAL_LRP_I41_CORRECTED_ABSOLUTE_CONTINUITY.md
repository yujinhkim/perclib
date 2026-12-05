# Lemma I.4.1: arbitrary-p compact/tail a.e. Russo correction

## Exact promotion boundary

`Analysis/Lemma_I_4_1_Corrected/{Main,Obstruction}.lean` integrates the accepted
`smx809dpc/m1` corrected critical-law package.

**I.4.1 is FULL only at its explicitly corrected critical-law, arbitrary-p,
compact-interval/tail absolute-continuity and almost-everywhere Russo scope.**
This is the ninth new numbered FULL item, giving
**49 FULL / 21 PARTIAL / 5 NOT FORMALIZED**, with **21 remaining** toward 70.
It is not a verbatim promotion of the paper's every-intensity,
every-positive-radius two-sided display.

The literal source writes the identity for every `0 ≤ β ≤ β_c` and every
`r>0`. The corrected capstone is explicitly at the actual critical
`M.cutLaw r`/`M.cutProb r`. It does not claim the arbitrary-intensity
`cutMomentAt β` generalization or any attained-radius derivative. The original
incomplete-development row and every-β/r discussion are retained explicitly
as history in `CRITICAL_LRP_I41_DEVELOPMENT_HISTORY.md`.

## Genuine arbitrary-p statement

The four positive exports handle every `p : ℕ`, `1 ≤ p`, with:

1. `ac_and_ae_toReal_cutMoment_of_firstMoment_asymptotic`: arbitrary positive
   compact `r₀ ≤ R`, a genuine normalized first-moment limit and nonnegative
   compact coefficient bound;
2. `exists_toReal_cutMoment_regularity_tail_of_firstMoment_asymptotic`: the
   produced positive tail threshold, `Measurable markedDeriv` and the actual
   `AbsolutelyContinuousOnTail` and restricted-a.e. derivative packages;
3. their `_of_phase_disjunction` counterparts, with hsub/htop and the accepted
   I.4.2 disjunction, producing hP solely from
   `propositionI42_of_phase_disjunction`.

The function is the genuine real cutoff moment `(M.cutMoment p r).toReal`.
Almost everywhere on the stated positive interval/tail, its `HasDerivAt` value is

$$\beta_c|K'(r)|\sum_{\ell=0}^{p-1}\binom p\ell\,
  mixedExclR(\mathrm{cutProb}\,r,\,0,\ell+1,p-\ell,B_r).$$

`mixedExclR` is the real shadow of the actual infinite cutoff expectation of
`clusterVol 0^(ℓ+1) * Σ_{y∈B_r} 1(y∉K) * clusterVol y^(p-ℓ)`.
The complement indicator is not `disjSet`, and `E1Sign.ballF` is the same
finite incarnation of the closed source ball. The coefficient is
`(M.betaCrit : ℝ) * |deriv M.K r|`; the coefficient normalization is supplied
by the proved `coeffRHS/rhsScalar` sign bridge.

Higher moments are finite from the normalized first moment via the ordinary
tree bound. Infinite flux/resampling and arbitrary monotone exhaustive edges
are supplied by the established Russo code, and dominated window convergence
plus finite-corner primitive gluing give compact AC and a.e. differentiation.
No `toReal`-infinite subtraction, fake window law, attained-corner use or
I.4.20-circular invocation is made. The exact identity is not confused with
an independently missing stronger asymptotic/log-error statement.

## Literal obstruction is retained

`literal_every_positive_radius_differentiability_false` preserves the formal
negation of `∀ r > 0, ∃ L, HasDerivAt sourceModelWitness.cutMassReal L r` for
the normalized source witness under its explicit positivity and subcritical
finite-mean inputs. This is a real first-moment attained-radius obstruction
from unequal strict-left/closed-right shells, not a fabricated general
second-moment counterexample. It directly rules out presenting the old literal
quantifier clause as the promoted result.

## Validation

Source: arXiv:2508.18807v1, I.4.1 (paper text lines 815--846).
Production base `02feb43807cc159ad3ae2fb37bae8b8dfab7a480`, Lean 4.35.0.
Independent original rebuilds: `.scratch/ongoing-validation/i41-corrected-review.log`.
Migrated strict rebuilds:
`.scratch/ongoing-validation/i41-corrected-integrated-focused.log`.
The four derivative theorems and obstruction all have only `propext`,
`Classical.choice`, `Quot.sound`. Migration added only module docstrings and
parent imports.
Subsequent `lake build --wfail PercLib` and import-closure passed with
**2,114 modules**:
`.scratch/ongoing-validation/i41-corrected-parent-build.log`.
No global mirror, final whole-project axiom dump, dashboard, release, commit,
push, PR or CI action is claimed.
