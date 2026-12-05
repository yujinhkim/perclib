# I.5.11: corrected eventual Case-2/Case-3 lower spatial moments

## Integration and classification

The reviewed `.ultramath/smx7u053k/m4/I511Eventual` packet is now integrated as
`Analysis/GyrationMoments/I511Eventual/{Basic,Main,Audit}.lean`. It is imported
from `PercLib/CriticalLRP.lean`. The new capstone `I511.lemma_I_5_11_eventual`
and both source-model wrappers use only the standard foundational axioms, as do
the checked small-radius obstructions. The independent source review log is
`.scratch/ongoing-validation/i511-eventual-review-focused-build.log`.

This is **FULL for the explicitly corrected eventual Case-2/Case-3 statement**
used by the source's subsequent analysis, not a literal unrestricted all-radii
proof. It does not extend to HD+ Cases 1 or 4, which do not belong to the printed
Lemma I.5.11, and it does not promote downstream I.5.2/I.5.7/I.5.13. The
small-radius source witness does not by itself instantiate the full HD/phase
premises, so it is not overstated as a direct counterexample to the complete
fully-hypothesized lemma: the repair records the source's actual eventual
argument rather than manufacturing an all-r convention.

## Original packet report


## Outcome and exact FULL/PARTIAL scope

**FULL for the corrected eventual statement, in both regimes actually covered by
Lemma I.5.11.**  `I511.lemma_I_5_11_eventual` proves, for arbitrary normalized
`SourceModelData M`, every natural `p`, and assumptions

- `M.Case2HD ∨ M.Case3HD`;
- `M.SubcriticalFiniteMean`;
- `M.uncutMean M.betaCrit = ⊤`,

that there are a positive constant and an explicit large-radius threshold beyond
which the actual cutoff-cluster radial `2p`-moment is bounded below by the
appropriate source order.  In Case 2 this is
`b * r ^ (((p : ℝ) + 1) * M.α)`; in Case 3 it is
`b * r ^ (((p : ℝ) + 1) * 2) * (Real.log r) ^ p`.
The constants may depend on `p`, as permitted by `⪰_p`.  The source quantifier
`p ≥ 1` is included; proving the also-valid natural-`p` formulation is not an
added hypothesis.

The conclusion is the genuine ENNReal lintegral over `M.cutLaw r` of the cluster
sum of `(dot (toVec z) (toVec z)) ^ p`, i.e. the squared Euclidean radius to the
power `p`.  There is no replacement moment, replacement law, finiteness
assumption, tail convention, or real conversion of an infinite value.

**The unchanged printed all-`r ≥ 1` statement is not promoted to FULL.**  The
initial interval remains obstructed at the arbitrary-normalized-model level by
the checked exact-power-law witness.  Thus a ledger entry for the valid eventual
form can be FULL, while a literal all-radii entry must remain PARTIAL with the
source/normalization caveat below.

Cases 1 (`d > 3α`) and 4 (`d = 3α < 6` plus hydrodynamic condition) are not
hypotheses or conclusions of source Lemma I.5.11.  No extension to those regimes
is claimed.  In particular, a normalized first-moment lower bound alone does not
supply the far-mass estimate needed by this proof in Case 1; deriving one from
later I.5.7/I.5.2 asymptotics would be circular and was not done.

## Declarations

All new declarations are in namespace
`PercLib.CriticalLRP.Orchestration.I511`, in `I511Eventual/Main.lean`.

1. `exists_cutMoment_one_lower_data_of_tendsto` converts a normalized
   first-moment limit into a positive eventual lower comparison at the real
   `M.cutMoment 1 r`.  Finiteness used for `ENNReal.ofReal_toReal` is obtained by
   the existing `cutMoment_one_ne_top_of_asymptotic`, not assumed separately.
2. `exists_case2_radial_moment_expectation_lower_of_asymptotic` gives the all-`p`
   Case-2 bound from that explicit first-moment input.
3. `exists_case3_radial_moment_expectation_lower_of_asymptotic` gives the all-`p`
   Case-3 bound, retaining exactly `(log r)^p`.
4. `exists_case2_radial_moment_expectation_lower_of_case2HD` removes the rate
   premise by applying `I512.tendsto_cutMassReal_ratio_of_HD23` with literal HD(2)
   and the two named phase inputs.
5. `exists_case3_radial_moment_expectation_lower_of_case3HD` does the same for
   literal HD(3), including its `d = 6`, `α = 2` constraints.
6. `lemma_I_5_11_eventual` is the disjunctive source-facing capstone.

The proof route is `NearFar` (actual near/far cluster-mass decomposition),
`NearMass` (HD near-mass bounds), `Radius` (the literal choices
`R = c r^(α/2)` and `R = c r sqrt(log r)`), and `FirstMomentHD` (normalized first
moment from HD and phase inputs).  `Main.lean` does not import I.5.13 and invokes
no I.5.2 or I.5.7 result.

## Small-radius source difference

`Analysis/GyrationMoments/SmallRadius`, re-audited here, proves that on the exact
power-law `sourceModelWitness` with normalized norm `2‖·‖∞`, the subtractive
cutoff kernel and every positive radial spatial moment vanish for all `r ≤ 2`.
Consequently:

- Case-2 pointwise positive lower bounds fail there, including at `r = 1`;
- Case-3 positive lower bounds fail for every `1 < r ≤ 2`, since `(log r)^p > 0`;
- `sourceModelWitness_radial_moment_expectation_pos_of_two_lt` separately proves
  an edge-derived positive summand for `r > 2` when `β_c > 0`.

These results independently substantiate why the new wrapper is eventual.  They
do **not** by themselves prove that the witness also satisfies all of HD(2)/HD(3)
and the two phase-transition hypotheses, so this report does not overstate them
as a counterexample to the fully hypothesized paper lemma.  They do refute an
unrestricted all-radii generalization at the actual arbitrary normalized source
interface and rule out filling the initial interval by convention.

## I.5.13 consumer audit

- `I513.exists_gyrationMoment_lower_case2` and `_case3` are the existing `p = 1`
  specializations.  Their normalized first-moment limit is explicit, not hidden;
  the new declarations generalize the same actual lower-bound input to every `p`.
- Final `SecondFiveArm` and `CrossTerms` wrappers expose exactly
  `Case2HD ∨ Case3HD`, `SubcriticalFiniteMean`, and uncut critical-mean
  divergence, deriving the normalized limit with the same `FirstMomentHD`
  theorem.  No Case-1 hypothesis or extra Case-2 `α ≥ 2` condition is present.
- `CrossTerms.gyrationMoment_ne_top_of_one` uses exact coordinate displacement
  finiteness from finite `M.cutMoment 1 r`; final real-valued cross estimates
  derive that finiteness from the normalized limit before `toReal`.  The radial
  lower bound itself is not used to manufacture finiteness.
- The separate documented coefficient-error obstruction for Case 2 with `α < 2`
  is unaffected; the lower moment does not erase a factor `r^(2-α)`.

## Source

- Hutchcroft, *Critical long-range percolation I*, arXiv:2508.18807v1,
  Lemma I.5.11, supplied PDF p. 64.
- `.scratch/source/paper-tex.txt` lines 1902–1909 (statement), 1911–1927
  (near/far proof).  The statement explicitly says “If Case 2 or 3 of (I.5.1)
  holds”.  The proof uses `R = c r^(α/2)` in Case 2 and
  `R = c r sqrt(log r)` in Case 3 and concludes `R^(2p) r^α`.
- Production read-only base and checked HEAD:
  `02feb43807cc159ad3ae2fb37bae8b8dfab7a480`.

## Focused validation

Lean v4.35.0.  No package-wide build was run, and production files were not
modified.  With `W` this member directory and `P` the production checkout, the
following checks all exited 0:

```bash
cd "$P"
lake env lean -R "$W" -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true \
  -o "$W/I511Eventual/Basic.olean" "$W/I511Eventual/Basic.lean"
LEAN_PATH="$W:$LEAN_PATH" lake env lean -R "$W" \
  -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true \
  -o "$W/I511Eventual/Main.olean" "$W/I511Eventual/Main.lean"
LEAN_PATH="$W:$LEAN_PATH" lake env lean -R "$W" \
  -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true "$W/I511Eventual/Audit.lean"
```

`I511Eventual/audit-output.txt` records all six new theorem audits and the three
principal small-radius counterexample/scope audits.  Every declaration depends
only on `propext`, `Classical.choice`, and `Quot.sound`.  A source scan found no
`sorry`, `admit`, `native_decide`, or custom `axiom` declaration in the new Lean
files.  `Basic.lean/Main.lean/Audit.lean` are present; the two `.olean` files are
focused outputs only inside this member directory.

## Remaining gaps

Only the literal small-radius assertion and any optional extension beyond the
source's two regimes remain.  No missing all-`p` Case-2/Case-3 large-radius
model input remains in `lemma_I_5_11_eventual`.  This work does not claim
I.5.12, I.5.13, I.5.2, I.5.7, or the later scaling-limit results.
