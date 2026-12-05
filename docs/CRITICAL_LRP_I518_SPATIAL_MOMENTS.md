# Lemma I.5.18 — verified advance and exact remaining gap

**Status: PARTIAL, not a FULL-row promotion.** The new results close the
arbitrary-order finite-moment/regularity clause and both strict-Case-1
mixed-window error limits at the actual infinite normalized cutoff law. The
ratio-one ODE in all four source regimes is not proved.

## Source audited

Hutchcroft, arXiv:2508.18807v1, Lemma I.5.18 (paper pp. 72–79). In particular,
(I.5.21) has two excluded even trinomial indices and a separate odd-exponent
part; the strict `d>3α` mixed error is normalized by
`|B_r| χ_r max(F_{p,r},r^(2p)χ_r)`. Cases 2/3 use (I.5.25)–(I.5.29), not the
strict-Case-1 estimate. The literal two-alternative I.5.10 is not used.

## Proved in `SpatialMoments.lean`

For `F_{p,r,u} = M2.displacementMoment M p r u`:

* `directional_pow_le_clusterVol_toReal`: on a finite cluster, the simple-path
  estimate gives `‖x‖ ≤ r |K|` under the radius-`r` cutoff.
* `higher_spatialMomentENN_le`: if `〈v,u〉² ≤ C ρ(v)²`, then the genuine
  untruncated observation is at most
  `ofReal(C^p r^(2p)+1) |K|^(2p+1)`, including infinite clusters in `ℝ≥0∞`.
* `higher_displacementMoment_le` is the corresponding cutoff expectation bound.
* `higher_displacementMoment_ne_top_of_cutMoment`,
  `_of_one`, and `_of_subcritical_first` prove arbitrary-order directional
  finiteness, respectively from the range-derived volume moment, the first
  cutoff volume moment, or strict-subcritical first-moment sharpness.
* `exists_higherDisplacementMoment_ac_flux_of_subcritical_first`: for every `p`
  and `u`, the actual untruncated real displacement moment has compact absolute
  continuity on positive tail windows, its canonical spatial flux is interval
  integrable and obeys the FTC identity, and it is the a.e. derivative. There is
  no assertion of two-sided differentiability at attained cutoff corners.

## Proved in `CaseOneError.lean`

* `clusterVol_sq_mul_higherSpatialMomentENN_le`: the genuine three-point
  specialization of proved I.5.9 gives
  `E[|K|² F_p] ≤ 3 · 3^(max(2p,1)) χ⁴ F_p`.
  All powers and suprema are evaluated on the same infinite cutoff law.
* `higherMixedSpatialRemainder_le_treeGraph`: replacing `|K∩B_r|≤|K|` preserves
  exactly this bound for the windowed numerator.
* `higherMixedSpatialRatio_le_of_one`: with denominator
  `r^d χ max(F_p,r^(2p)χ)`, the normalized spatial error is at most
  `3·3^(max(2p,1)) χ³/r^d`.
* `tendsto_higherMixedSpatialRatio_of_caseOne`: under `d>3α`, the actual
  `SubcriticalFiniteMean`, and genuine uncut critical-mean divergence, the
  normalized spatial numerator tends to zero. Proposition I.4.2 supplies its
  usual normalized first-moment comparison; the squeeze majorant is a constant
  multiple of `r^(3α-d)`.
* `higherVolumeWindowRatio_le_of_one` and
  `tendsto_higherVolumeWindowRatio_of_caseOne`: the same two steps for the other
  source error `r^(2p) connMass`, using the proved `E|K|³≤3χ⁵` bound. Its
  normalized limit is likewise zero.

These are little-o results for real, finite quantities, backed by ENN bounds;
there is no `toReal ⊤=0` cancellation, finite-window substitution, hDistinct,
hSecond, cutoffPiFamily, disjSet/apartSet substitution, or refuted I.5.10 use.

## Precise clauses still missing for FULL I.5.18

1. The exact arbitrary-order restored-cluster Russo display (I.5.21): oriented
   mass transport, the exclusion indicator, the two excluded even terms, and
   the signed odd trinomial group must be identified with the canonical flux
   whose AC/a.e. derivative is now proved.
2. Restoration/covariance comparisons and weighted source-ball Riemann sums
   must turn that exact display into `higherODERhs`, with errors bounded by the
   two mixed-window groups above. The error limits alone do not supply this
   identity or the final nonzero-denominator ratio-one argument.
3. The `d=3α` Hydro boundary still needs the genuine distinct-window
   four-point estimate. It is not inferred from strict Case 1 or from the false
   printed two-alternative I.5.10.
4. Cases 2/3 still require the signed error displays (I.5.25)–(I.5.27),
   weighted two-fold convolution estimates (I.5.29), the radial lower moment,
   and transfer from radial errors to every direction.
5. Consequently `Lemma_I_5_18_statement M p u` and its all-regime ratio-one
   conclusion remain unproved. No conditional wrapper is presented as FULL.

## Verification

`SpatialMomentsAudit.lean` audits seven exports and `CaseOneErrorAudit.lean`
audits nine. `i518-axioms.log` reports exactly `propext`, `Classical.choice`,
and `Quot.sound` in all 16 reports. `check.sh` performs only the four focused
checks, with own `-R`, strict warning flags, and import-matched outputs under
`build/PercLib/.../I518/*.olean`. `build-spatial-moments.log`,
`build-case-one-error.log`, and `i518-axioms.log` record successful checks. No
package-wide build was run.
