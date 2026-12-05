# I.5.13 expectation gaps: Direction A handoff

## Scope and source fidelity

Source: Hutchcroft I, Lemma I.5.13 proof, PDF pp. 66--67, production
`.scratch/source/paper-tex.txt` around lines 1972--2018.

## Integrated production packet

Reviewed packet: `.ultramath/smx7e82y4/m1` at base
`02feb43807cc159ad3ae2fb37bae8b8dfab7a480`. It was independently rebuilt
before acceptance. Production now contains this packet at
`Analysis/GyrationMoments/I513/ExpectationGaps/{Basic,Main,Audit}.lean`;
all three modules are imported from `PercLib/CriticalLRP.lean`. The migrated
module and its reported production paths supersede the isolated scratch paths
below. The focused production build and strict Audit check passed; its log is
`.scratch/ongoing-validation/i513-expectation-gaps-production-focused-build.log`.
All 14 principal axiom reports use only `propext`, `Classical.choice`, and
`Quot.sound`. After migration, `lake build --wfail PercLib` and
`python3 scripts/check_import_closure.py PercLib --exclude-quarantined` also
passed, with all 2,029 current production modules in closure; the log is
`.scratch/ongoing-validation/i513-expectation-gaps-parent-build.log`.
This does not change I.5.13's PARTIAL status.

This development proves the **first two separated-minus-independent expectation
comparisons** using the completed source-event Lemma I.4.12.  It does not use
production's weaker four-point all-connected majorant for the upper comparison.
All terms use an arbitrary normalized `SourceModelData M`, its exact `M.ball r`,
and its actual normalized loop-safe infinite-volume law `M.cutLaw r`.  There is
no finite-window law, signed ENNReal subtraction, direct-resolvent substitute,
or new analytic premise naming the desired gap.

Files:

- `I513ExpectationGaps/Basic.lean`: all new definitions.
- `I513ExpectationGaps/Main.lean`: proofs only.
- `I513ExpectationGaps/Audit.lean`: axiom audit.

Namespace: `PercLib.CriticalLRP.Orchestration.I513.ExpectationGaps`; model
theorems are in its nested `SourceModelData` namespace.

## Exact definitions

For `M : SourceModelData`:

- `fiveArmCore M r x y z` is the `(a,b)`-sum of
  `τ(0,a) τ(a,x) τ(a,b) τ(y,b) τ(b,z)` at `M.cutTwoPointE r`.
- `fiveArmWeighted M r q y` is the `(x,z)`-sum of
  `fiveArmCore M r x y z * ENNReal.ofReal (q x)`.
- `firstFiveArmGap M r u` sums this diagram with unit `q`, outer weight
  `ballWeight M.S.ρ r y * qWeight u y`.
- `secondFiveArmGap M r u` uses `q x = dotR u x ^ 2` and outer source-ball
  weight `ballWeight M.S.ρ r y`.

`fiveArmCore_source_order` rewrites `τ(y,b)` to the paper's `τ(b,y)` using
`M.cutTwoPointE_comm`.  The theorems `firstFiveArmGap_eq_source_order` and
`secondFiveArmGap_eq_source_order` expose the literal sum order
`x, z, a, b, y`, with the last sum restricted to `y ∈ B_r`.

## Proved declarations

### Probabilistic factorization, with no finiteness hypotheses

- `cutLaw_twoCluster_gap_apart`: specializes
  `I411.twoCluster_gap_apart` to `M.cutProb r`; this is the genuine `apartSet`
  bound, written using `pairDisjSet = apartSet`.
- `independentWeighted_le_separatedWeighted_add_fiveArmWeighted`: generic
  weighted Lemma I.4.12 comparison.
- `firstLeading_le_firstSeparated_add_firstFiveArmGap` and
  `secondLeading_le_secondSeparated_add_secondFiveArmGap`: the first two source
  comparisons.  The existing `firstSeparated_le_firstLeading` and
  `secondSeparated_le_secondLeading` supply the other sides.
- `firstLeading_le_firstSeparated_add_sourceFiveArm` and
  `secondLeading_le_secondSeparated_add_sourceFiveArm`: the same two bounds as
  single literal source-order fivefold-sum inequalities.  The first has weight
  `qWeight u y`; the second has weight `qWeight u x`.

### First analytic transfer and finiteness

- `dotR_sq_le_uNormSq_mul_sqEuclid`,
  `qWeight_le_uNormSq_mul_sqEuclid`: Cauchy--Schwarz with the explicit constant
  `I58.uNormSq u`.
- `firstFiveArmGap_le_uNormSq_mul_firstFiveArm`: bounds the directional gap by
  `ENNReal.ofReal (I58.uNormSq u) * I513.firstFiveArm M r`, preserving the
  source-ball restriction.
- `firstFiveArmGap_ne_top_of_firstFiveArm_ne_top`: the required finiteness
  consequence.
- `exists_firstFiveArmGap_error_bound`: under exactly the visible premises
  `M.Case2HD ∨ M.Case3HD`, `M.SubcriticalFiniteMean`, and
  `M.uncutMean M.betaCrit = ⊤`, transfers the completed first-five-arm estimate.
  Eventually, for a positive constant `C`, the gap is at most
  `ENNReal.ofReal (‖u‖₂² * (C * (r^(d+3α) * (log r)^(-2))))`.

### Real absolute-value forms

- `abs_firstLeading_toReal_sub_firstSeparated_le_firstFiveArmGap`: assumes only
  `M.cutMoment 1 r ≠ ⊤` and finiteness of the first diagram; the latter is
  discharged by the preceding analytic theorem eventually.
- `exists_firstExpectationGap_error_bound`: derives the normalized first-moment
  limit from the same named HD/subcritical/divergence premises, proves first
  moment and diagram finiteness before `toReal`, and gives eventually
  `|firstLeading.toReal - firstSeparated.toReal| ≤`
  `‖u‖₂² * (C * (r^(d+3α) * (log r)^(-2)))`.
- `abs_secondLeading_toReal_sub_secondSeparated_le_secondFiveArmGap`: for
  `0 ≤ r`, assumes `M.cutMoment 1 r ≠ ⊤` and
  `secondFiveArmGap M r u ≠ ⊤`.  Both finiteness premises are used before
  `toReal`; no `toReal ⊤ = 0` shortcut is used.

The existing production identities `firstSeparated_eq_lintegral_volumes`,
`secondSeparated_eq_lintegral`, `firstLeading_toReal`, and
`secondLeading_toReal` identify these named terms with the source expectations.

## Honest remaining gaps

- The second analytic `x`-weighted five-arm estimate is **not** proved here;
  it is Direction B's task.  Consequently its real expectation estimate keeps
  the explicit analytic finiteness premise `secondFiveArmGap M r u ≠ ⊤`.
  This premise is not used for the proved ENNReal probabilistic inequality.
- No second pure-polynomial/triangle/spatial-moment remainder, no cross-term
  estimate, no final I.5.13 ODE, and no FULL roadmap row is claimed.
- The first calibrated estimate consumes the existing I.5.12/first-five-arm
  chain; it does not manufacture sharpness, tail decay, finite moments, HD, or
  critical divergence.

## Successful focused commands

Set:

```bash
P=/workspace/nucleus/work/projects/p-80652143d93744198f28e95ad14b4477/repo/.scratch/critical-lrp-orchestration
O=/workspace/nucleus/work/projects/p-80652143d93744198f28e95ad14b4477/repo/.ultramath/smx7e82y4/m1
cd "$P"
LP=$(lake env printenv LEAN_PATH)
```

The extra module root and `LEAN_PATH` are needed only because the new files live
outside production, as required.  Each of these focused commands exited 0:

```bash
lake env lean --root="$O" -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true \
  -o "$O/I513ExpectationGaps/Basic.olean" \
  "$O/I513ExpectationGaps/Basic.lean"

lake env env LEAN_PATH="$O:$LP" lean --root="$O" \
  -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true \
  -o "$O/I513ExpectationGaps/Main.olean" \
  "$O/I513ExpectationGaps/Main.lean"

lake env env LEAN_PATH="$O:$LP" lean --root="$O" \
  -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true \
  "$O/I513ExpectationGaps/Audit.lean"
```

No package-wide build was run.  A scan of the new `.lean` files found no
`sorry`, `admit`, `native_decide`, or `axiom` declaration.

Every declaration printed by `Audit.lean` depends only on:

```text
[propext, Classical.choice, Quot.sound]
```
