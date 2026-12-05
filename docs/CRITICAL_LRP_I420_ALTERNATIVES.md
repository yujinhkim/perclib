# Proposition I.4.20: three-alternative FULL assembly

## Result and promotion

`VolumeMoments/HigherMoments/I420/Alternatives/{Main,Audit}.lean` exposes
`PropositionI420.propositionI420_of_three_alternatives`.
`smx7zfs3x/m2` submitted this assembly; it was accepted after source review,
independent strict compilation and an axiom audit, then rebuilt in production.
Both modules are registered in `PercLib/CriticalLRP.lean`.

**This promotes I.4.20 to FULL at its explicit named-input scope.**
It is the fourth new numbered FULL row under the **40 → 70 FULL** campaign
target (43 before this promotion, **44 now**; **26 still required**). It does
not prove downstream Theorem I.1.6, I.5.21, or any other numbered item.

For every integer `p ≥ 1`, the export proves the actual source cutoff-moment
statement

$$E_r|K|^p\sim(2p-3)!!\left(\frac{E_r|K|^2}{E_r|K|}\right)^{p-1}E_r|K|,
\qquad E_r|K|^p\in RV((2p-1)\alpha).$$

The numerator on the Lean left side is `(M.cutMoment p r).toReal` at the
actual normalized source. The coefficient is `VolumeMoments.M (p - 1)`, whose
definition is `∏_{i < p-1}(2i+1)=(2p-3)!!`; `M 0=M 1=1`, and `M 2=3`.
`Analysis.RegularlyVaryingAtTop` has exact index `(2p-1)α`.

## Named alternatives

The theorem arguments are:

* `hsub : M.SubcriticalFiniteMean` and
  `htop : M.uncutMean M.betaCrit = ⊤`;
* one of:
  1. `3 * M.α < M.d`;
  2. `M.d = 3 * M.α` and the genuine `Hydro M`;
  3. finite actual open triangle, `(M.nablaTail r).toReal → 0`, and
     `∃ C ≥ 0, M.CriticalVolumeTail C`.

The third tail is the actual **uncut critical**
`P_{β_c}(|K_0| ≥ n) ≤ C n^(-1/2)` for every `n ≥ 1`, not a cutoff or
susceptibility proxy. The open-triangle vanishing-tail consequence is kept as
a named input because this generic interface has not produced it from
finiteness. hsub, htop and this volume tail are not manufactured from HD.

Case 1 and Case 2 use `CaseTwo.propositionI420_cases12_of_sharpness`, hence the
completed case-specific I.4.2/I.4.20 packages. Case 3 uses
`HigherMomentRusso.case3_moment_asymptotic_all_of_triangleTail`, then a checked
algebraic identification of `mixedMoment` with the exact displayed
normalization. First-moment limits, second-moment regular variation, moment
finiteness, positivity and Russo regularity needed in the induction are
provided internally by those branch capstones. Case 2 gets only regular
variation of the second moment, not an unproved sharp power-law limit. There
is no invocation of a future/global I.4.20 to obtain its own decorrelation.

## Remaining producer obligations and non-claims

The theorem does not construct the subcritical finite mean, uncut critical-mean
divergence, Hydro, finite triangle, tail decay or the critical volume tail.
Those inputs remain at the correct place in its signature. The independent
I.4.15-style FULL policy accepts the complete implication under these explicit
named inputs; it does not assert that those producers follow from dimension or
HD alone. Main-theorem instantiations remain conditional on source inputs.
`I.4.2` is not promoted merely by supplying a consumer, and no final count is
derived from proof scripts, wrappers or swarm status.

## Validation

Source: Hutchcroft, *Critical long-range percolation I*, arXiv:2508.18807v1,
Proposition I.4.20 and its proof (paper text lines 1342--1350 and 1424--1508).
Production base `02feb43807cc159ad3ae2fb37bae8b8dfab7a480`, Lean 4.35.0.
Independent staged build:
`.scratch/ongoing-validation/i420-three-alternatives-review.log`.
Migrated strict build and axiom report:
`.scratch/ongoing-validation/i420-alternatives-integrated-focused.log`.
The migration added only module docstrings and production import paths.
The report for `propositionI420_of_three_alternatives` contains exactly
`propext`, `Classical.choice`, `Quot.sound`.

Subsequent `lake build --wfail PercLib` and
`python3 scripts/check_import_closure.py PercLib --exclude-quarantined`
passed with **2,104 modules**, captured in
`.scratch/ongoing-validation/i420-alternatives-parent-build.log`.
No production-wide final axiom dump, mirror, dashboard or release check is
claimed. No commit, push, PR or CI action was performed.
