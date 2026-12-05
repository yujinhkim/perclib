# Proposition I.4.20: completed Case-2 all-order assembly

## Result

`VolumeMoments/HigherMoments/I420/CaseTwo/Basic.lean` supplies the previously
missing all-order assembly for the second alternative of Proposition I.4.20,
`d = 3α` and `(Hydro)`, on every arbitrary normalized `M : SourceModelData`.
`CaseTwo.propositionI420_caseTwo` takes only:

* the normalized first-moment limit
  `(M.cutMassAt r 0).toReal / ((M.α/M.betaCrit) r^α) → 1`;
* equality `d = 3α`;
* `(Hydro M)`.

For every integer `p ≥ 1`, it proves the exact double-factorial/moment-ratio
limit and regular variation of index `(2p−1)α`:

$$M_p(r)/\{M(p-1)[(M_2(r)/M_1(r))^{p-1}M_1(r)]\}\to1,$$

with the real power `(p:ℝ)−1` used by production. `VolumeMoments.M (p-1)` is
the required double factorial `(2p−3)!!`. The leading `M_p` is the actual
`M.case1Mom p` family, definitionally the ordinary-cutoff higher
moment shadow and proved equal to `(M.cutMoment p r).toReal`. It is not a
finite-window, displaced or capped substitute.

The cases `p=1,2` are handled explicitly by the second induction, including
indices `α` and `3α`. Higher moments derive finite-moment, measurability,
compact-AC and a.e. Russo-derivative inputs internally through the completed
higher-moment Russo interface.

## The actual new sixth-moment input

`CaseTwo.sixthMomentMixed_of_treeGraph` instantiates the completed general
Lemma I.4.16 at `q = 6`, `k = 2` for the genuine normalized loop-safe cutoff
law `M.cutProb r`. Full additive translation invariance is proved for that law.
The resulting estimate is

$$M.cutMoment(6,r)\le945\,M.cutMoment(2,r)^2\,M.cutMoment(1,r)^5.$$

The coefficient is `VolumeMoments.M 5 = 9!! = 945`, with exponent
`2q−1−3k = 5`. This uses the source's general mixed tree-graph inequality
rather than changing a coefficient or repeating a discarded hub/four-arm
construction.

`regularlyVarying_two_of_firstMoment` then derives second-moment regular
variation of index `3α` from this sixth-moment input, the normalized
first-moment limit and the corner-safe Russo AC/a.e. derivative package. That
RV theorem is fed to the all-order Case-2 induction; no standalone `h2`,
`hac`, `hae` or finite-moment hypothesis remains in the all-p capstone.

## Case-1/Case-2 disjunction and I.4.15 clause

`propositionI420_cases12_of_sharpness` combines Case 2 with the established
Case-1 capstone for `d > 3α`. Its sharpness-facing interfaces retain exactly
`M.SubcriticalFiniteMean` and `M.uncutMean M.betaCrit = ⊤`, because these are
inputs to the existing Proposition-I.4.2 first-moment producers. They are not
claimed consequences of translation invariance, zero percolation or Hydro.

`propositionI415_caseTwo_of_sharpness` separately derives Case-2 second-moment
regular variation of index `3α`. It deliberately does not assert
`E|K|^2 ∼ A r^{3α}` with a positive constant: that extra normalization is not
part of the paper's Case-2 conclusion.

## Remaining scope

This closes Case 2 after a normalized first-moment limit and combines it with
Case 1, but does not establish the triangle Condition alternative of
Proposition I.4.20 or the two named phase-transition assumptions. Nor does it
complete the Phase-3 all-p assembly or every error-log property cited by the
paper. **I.4.20 and I.4.15 remain PARTIAL**, and there is no FULL promotion or
dashboard change.

## Verification

The member source was independently rebuilt with strict Lean 4.35.0 flags
before acceptance. The migrated Basic/Audit modules also build in production,
and all six principal declarations report only `propext`,
`Classical.choice`, and `Quot.sound`.
