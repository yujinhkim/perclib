# Source comparison: Proposition I.4.2, Cases 1 and 2 interfaces

## Scope and classification

This is direction A, a supporting arbitrary-source interface, **not** a claim that all
of Proposition I.4.2 is complete. Case 3 (the triangle condition) is outside this
submission. There are exactly two public result declarations, in `Main.lean`:
`PropositionI42Source.caseOne` and `PropositionI42Source.caseTwo`.
No helper, canonical specialization, or conditional wrapper is counted as a separate
source theorem.

The source text used for the comparison is Hutchcroft, *Critical long-range
percolation I*, arXiv:2508.18807v1: Proposition I.4.2 and its proof (pp. 34 and 40),
Lemmas I.4.9 and I.4.10 (pp. 37--39), and Lemma I.4.13 (p. 40). The comparison was
made against the exact source at
`.scratch/critical-lrp-orchestration/.scratch/source/paper-tex.txt` (especially source
lines 858--886, 971--1042, and 1108--1111). The supplied PDF hash was also checked as
`c6fa1e85ebe807d99d03417030eb6b6b8e153bd4b357b60c4e6538cc921e22a3`.

## Arbitrary model and retained inputs

Both theorems quantify over an arbitrary `M : SourceModelData`. They use `M.ball`,
`M.S`, the normalized source norm, and `M.cutMassReal`; there is no
`Witness.sourceModelWitness`, special metric, finite-window replacement, or canonical
power-law specialization.

Visible phase-transition inputs are:

* `hsub : M.SubcriticalFiniteMean` in both cases, used by the arbitrary-intensity
  sharpness/finiteness analysis and the completed bootstraps;
* `htop : M.uncutMean M.betaCrit = ⊤` in both cases, used to obtain `0 < βc` and the
  critical cutoff-mass divergence needed by the exact first-moment ODE solution;
* `h3α : 3 * M.α < M.d` only in Case 1;
* `hd : M.d = 3 * M.α` and the bare `hH : Hydro M` only in Case 2.

The `htop` input is not passed to the new Lemma I.4.10 defect theorem. It is necessary
for the normalized-limit interfaces: at zero intensity the cutoff mean is identically
one, while the normalizer contains `α / βc`, so the normalized source conclusion is
not meaningful without the critical-input restriction. This is the same critical-mean
divergence used by the accepted first-moment ODE analysis. No `Case2HD`, HD two-point
estimate, triangle condition, `hFtwo` premise, or critical-tail premise is introduced.

## Case 1 mapping

`caseOne M h3α hsub htop` first applies the completed arbitrary-source theorem
`PowerLawI42.sourceModel_lemma_I_4_9 M h3α hsub htop`. Its conclusion contains:

1. an eventual radius `R ≥ 1`, cutoff finiteness, and the literal factor-two bound
   `cutMassReal r ≤ 2 * α / βc * r^α`;
2. the literal exact-16 estimate
   `cutE1 r ≤ 16 * α^3 / βc^3 * r^(3α-d)`;
3. the normalized limit `cutMassReal r / ((α/βc) * r^α) → 1`;
4. `Analysis.IsLogErrorFunction M.p2H`.

Items 1--3 are the source's Lemma I.4.9 estimates and Proposition I.4.2 asymptotic.
For item 4, the proof uses the **composite** error
`I420Case3.cutError M = 1 - (1-cutE0)(1-cutE1)` returned by I.4.9. It derives compact
absolute continuity and the arbitrary-source a.e. ODE from finite moments, then invokes
`CornerSafe.first_moment_error_logIntegrable_ae`. This is the source's use of (I.4.7)
and Lemma I.4.13, not an assumption about `M.p2H`. The final eventual algebraic
identification is with the literal
`M.p2H r = (M.cutMoment 1 r).toReal / ((α/βc) * r^α) - 1`, and the result includes both
logarithmic integrability and convergence to zero.

No Case-1 source clause assigned to direction A is excluded.

## Case 2 mapping

`caseTwo M hsub htop hd hH` contains:

1. an eventual radius `R ≥ 1`, cutoff finiteness, and the same factor-two critical
   bound from the additive I.4.10 bootstrap;
2. `PivotFlux.cutE1 M → 0`, proved directly by
   `LemmaI410.tendsto_cutE1_of_hydro M hsub hd hH`;
3. the normalized first-moment limit above.

The critical bound is obtained from
`LemmaI410Assembly.critical_bound_of_add_delta_source_of_ac_ae`, with its AC and a.e.-ODE
inputs discharged using `I49AllSubcritical.ac_ae_cutMassRealAt_ode_of_moments` at every
intensity up to `βc`. The normalized limit is then proved from the composite-error
limit and `CornerSafe.first_moment_asymptotic_ae`; it is not a premise.

**Excluded:** logarithmic integrability of `M.p2H` in Case 2. Proposition I.4.2 states
that extra assertion only for `d > 3α`, or in the triangle case with a logarithmically
integrable triangle tail. Remark I.4.4 specifically warns against assuming it in the
marginal regime. Case 3 is also excluded, as stated above.

## Verification

`build.sh` performs only a focused `lake env lean` invocation on `Main.lean`, with
`warningAsError`, `autoImplicit=false`, and the Mathlib standard linter set. The file
contains `#print axioms` for both public theorems. The accepted run reports only
`propext`, `Classical.choice`, and `Quot.sound`. There is no `sorry`, `admit`,
`native_decide`, custom axiom, or changed production file.


## Production integration

The two-theorem arbitrary-source interface is at `Analysis/Cutoff/I42/Cases12.lean`. It is consumed by the full I.4.14 capstone and is intended for downstream I.4.15/I.4.20 work. Proposition I.4.2 itself remains PARTIAL because Case 3 is not included here.
