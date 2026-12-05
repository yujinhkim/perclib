# Case 3 of Proposition I.4.20: all-order assembly

## Result and proof status

`VolumeMoments/HigherMoments/I420/CaseThree/Basic.lean` supplies the remaining
all-order **Case-3 handoff** on arbitrary normalized, loop-safe
`Orchestration.SourceModelData`. It is a substantive composition with the
actual infinite cutoff model; source balls and edge exhaustions are windows in
its estimates, not replacement finite-volume models.

For each `p ≥ 1`, the theorem
`HigherMomentRusso.case3_moment_asymptotic_all_of_russo` gives both
`mom p / mixedMoment p → 1` and regular variation of `mom p` of index
`(2p−1)α`, where `mom p` is the genuine real cutoff cluster moment and
`mixedMoment p` is the source double-factorial normalization. The `p=1` and
`p=2` bases and all higher stages are included. This is the exact source
first-order statement, not an upper estimate or the direct decorrelation input
alone.

## What is discharged internally

* From the normalized first-moment asymptotic, finite first and all higher
  cutoff moments are obtained by the ordinary tree-moment bounds.
* The uncut critical volume tail and finite second moments give the eventual
  second-moment lower comparison.
* The genuine Case-3 `TailRoute` then gives second-moment regular variation of
  index `3α`; `h2` is not taken as an assumption.
* `case3_hAend_hAmid_cutPoly_source_of_tail_of_first` supplies direct endpoint
  and middle decorrelation using the source normalized cutoff model and finite
  triangle/vanishing tail. The separate critical volume-tail input is used, not
  the false pointwise `ell=3` route.
* An arbitrary-edge exhaustion, midpoint reflection and `secondInduction_all_of_three`
  supply the complete source moment assembly. Higher-moment measurability,
  compact AC and exact a.e. binomial Russo derivatives are discharged from the
  first-moment asymptotic with window finite moments; no every-attained-radius
  differentiability is assumed.

The module also offers `case3_moment_asymptotic_all_of_derivative`, with the
regularity data exposed for reuse, rather than presenting those inputs as
completed when they are subsequently discharged.

## Adapters and what remains open

`case3_moment_asymptotic_all_of_case3HDLarge` derives finite triangle and tail
from the genuine `Case3HDLarge` distance premise. It does not use the defective
short-distance logarithm. The adapter
`case3_moment_asymptotic_all_of_case3HDLarge_of_susceptibilityBound` derives the
uncut power-half critical volume-tail from the named near-critical
`SusceptibilityBound`. That is precisely the external mean-field estimate
`χ_β ≤ K/(β_c−β)` for `β<β_c`; it is not claimed to follow automatically from
this project.

The main retained hypotheses remain:

* `hP`, the actual Proposition-I.4.2 Case-3 normalized first-moment asymptotic;
* finite triangle and vanishing triangle tail (or the large-distance adapter);
* the critical volume-tail envelope (or the explicitly named susceptibility
  bound, whose un formalized reference proof is not treated as a theorem here).

The companion `Analysis/Cutoff/I42/CaseThree` now derives `hP` from
subcritical finiteness/critical-mean divergence and finite triangle/vanishing
tail, and combines all three normalized first-moment branches. Its HD and
susceptibility-bound all-moment wrappers remove hP above. Those named
susceptibility/tail inputs and non-normalized error log assertions remain, and
the alternatives are not wrapped with a misleading phase-disjunction shortcut. **I.4.20 therefore remains PARTIAL**, not FULL. The completed Case-1
result and conditional Case-2 consumer remain separate contributions.

## Verification

The member file was independently rebuilt under production Lean 4.35.0 with the
required strict flags. The emitted `CaseThree.olean` was then imported by
`Audit.lean`, so its signatures and all four axiom reports check the compiled
artifact—not only textual claims. Both checks passed and report only `propext`,
`Classical.choice` and `Quot.sound`. The migrated production module and audit
pass as well. A missing module-header scope terminator appeared during
migration was corrected without changing any theorem statement or hypothesis.
