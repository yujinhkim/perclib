# Theorem I.1.6: final HD and sharp-alternative capstones

## Promotion

`Analysis/ClusterVolumeTail/I16Assembly/Final/{Main,HD,Audit}` integrates
`smx7zten5/m2`. The final exports are

* `TheoremI16.theorem_I_1_6_of_HD` at the source's three HD alternatives;
* `TheoremI16.theorem_I_1_6_of_sharp_alternatives` for
  $3\alpha<d$ or the finite-triangle/tail-log/sharp-error package;
* `normalized_secondMoment_of_limit` and
  `h420_of_three_alternatives`, the exact downstream normalizing helpers.

**This is the seventh new numbered FULL result, so the ledger is now
47 FULL / 23 PARTIAL / 5 NOT FORMALIZED and 23 additions remain to 70.**
It is a promotion of Theorem I.1.6 at explicitly named analytic/critical
input scope, not a claim that its canonical probabilistic producers or
later random-process theorems are established.

The vendored member copy of `I42Capstone.lean` is byte-identical to the
accepted producer, whose unique production home remains
`Analysis/Cutoff/I42/Capstone/Main.lean`; it was not duplicated in integration.

## Public assumptions and HD scope

`theorem_I_1_6_of_HD` takes:

* `hsub : M.SubcriticalFiniteMean` and
  `htop : M.uncutMean M.betaCrit = ⊤`;
* `hfin : ∀ᵐ ω ∂M.criticalLaw, clusterVol ω 0 ≠ ⊤`, the actual almost-sure
  finiteness/extinction of the uncut critical cluster;
* the literal `Orchestration.HD M` disjunction;
* `hVolTail` which, given finite actual open triangle, produces some
  `C ≥ 0` and actual uncut `P_{βc}(|K|≥n) ≤ C n^(-1/2)` with natural n≥1.

The third alternative needs that envelope only for the cited Case-3
decorrelation and second-moment comparison. The HD(1) branch uses no such
envelope. None is inferred to hold from Burton–Keane uniqueness, from HD
alone, or from the desired tail ratio.

The bare Hydro-only $d=3\alpha$ alternative of I.4.20 is **not** silently added
here: I.4.15 supplies regular variation, not the positive constant limit that
I.1.6 requires. For HD(2)/(3), produced adapters supply finite open triangle
and genuine tail log error; `isLogErrorFunction_p2H_of_triangle_logTail`
now supplies the sharp I.4.2 error. No desired `p2H` premise remains in the
final HD shell.

## Returned statement

One positive `A` is shared by all outputs:

* for every `p ≥ 1`, the real ratio
  `(M.cutMoment p r).toReal / I16rhs M A p r → 1`;
* the corresponding genuine `ℝ≥0∞` ratio
  `M.cutMoment p r / ENNReal.ofReal (I16rhs M A p r) → 1`;
* the actual uncut tail ratio
  `M.tailProb n / ((α/βc) √(2/(π A)) (1/√n)) → 1`;
* the actual normalized size-biased cutoff laws `modelSB` converge weakly
  to `Anchor.Qinf = map(z↦z²)(gaussianReal 0 1)`, the $\chi^2_1$ law.

`I16rhs` is literally the source formula
$(2p-3)!!A^{p-1}(\alpha/\beta_c)r^{(2p-1)\alpha}$. The scaled moment
normalization uses sharply different constants: if I.4.15 writes
$A_2=\lim E|K|^2/r^{3\alpha}$ and $c=\alpha/\beta_c$ then
$A=A_2/c$ and $E|K|^2/E|K|\sim A r^{2\alpha}$. A2/(α/βc) is therefore
proved rather than left at zero by denominator totalization.

The moment inputs are all discharged by the accepted I.4.2, I.4.15 and
I.4.20 propositions. Finiteness of the cutoff moments at all subcritical
radii comes from hsub. Restoration is **proved** by
`SmxM7.exists_restoration_I35` through the already completed I.3.1 machinery;
it is not an extra hypothesis. `I16_of_moment_asymptotics` and the actual
size-biased probability-measure construction then give the $\chi^2_1$ limit.

This final clause is the finite distribution statement in Remark I.1.7, not a
claim about integrated superprocesses, canonical excursion measure, CRT weak
convergence, or any other row.

## Validation

Source: arXiv:2508.18807v1, Theorem I.1.6 and Remark I.1.7 (paper text lines
139--155), with source HD at lines 125--131. Production base
`02feb43807cc159ad3ae2fb37bae8b8dfab7a480`, Lean 4.35.0.
Independent ordered rebuild of I.4.2, I.1.6 Main/HD and separate Audit:
`.scratch/ongoing-validation/i16-hd-review.log`.
Migrated focused build:
`.scratch/ongoing-validation/i16-hd-integrated-focused.log`.
The public capstone, sharp-alternative version, normalization helpers, I.4.2
log producer and restoration all have only `propext`, `Classical.choice`,
`Quot.sound`. Migration used the canonical I.4.2 import and added docstrings.

Subsequent `lake build --wfail PercLib` and import-
 closure succeed with **2,110 modules**:
`.scratch/ongoing-validation/i16-hd-parent-build.log`.
This is not a global source/mirror audit, public release, GitHub action,
dashboard update or main-model sharpness/existence claim.
