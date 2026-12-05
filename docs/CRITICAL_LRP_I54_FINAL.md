# Corrected Corollary I.5.4 — conditional FULL capstone

The coordinator independently accepted this corrected conditional statement,
reran the focused strict check, and checked all three standard-only axiom
reports. `Final.lean` is now imported from `PercLib/CriticalLRP.lean`; the
multi-packet parent build and import closure passed at 2,212 modules. The named
I.2.13 and Hydro distinct-window inputs remain explicit and unproved
canonically; the literal `r^(-2)` comparison remains refuted, not FULL.

## Recommendation

**Recommend FULL at precisely the corrected, explicitly conditional scope below.**
This is not a recommendation to promote the literal printed `r^(-2)` statement,
and it is not a claim that the retained predecessor gaps have been proved for a
canonical model.

The new production-shaped module is
`PercLib/CriticalLRP/Analysis/GyrationMoments/I54/Final.lean`.
It adds a substantive all-HD+ assembly beyond the existing all-HD+ normalized
comparison in `I54/Assembly.lean`: one common pair of positive constants controls both the
corrected normalized average and the unnormalised source-ball mass, and a second
export gives both spatially averaged `η = 2 - α` formulations.

## Exact theorem scope

For arbitrary normalized `M : SourceModelData`, the main theorem
`I54.corrected_corollary_I_5_4_of_spatialTwoPointAverage_and_basisDistinctSecondWindowLimit`
assumes:

1. `HDplus M` and `M.α < 2`;
2. the existing named phase inputs `M.SubcriticalFiniteMean` and
   `M.uncutMean M.betaCrit = ⊤`;
3. exactly the named Theorem-I.2.13 predecessor
   `M2I215.SpatialTwoPointAverage M`, namely
   `∃ C > 0, ∀ r ≥ 1, sourceBallMass M r ≤ C*r^M.α`;
4. only in the regime `d = 3α < 6` with `Hydro M`, the existing named predicates
   `∀ i : Fin M.d, DistinctSecondWindowLimit M (Pi.single i 1)`.
   This is an implication scoped to that regime, not an all-regime or
   all-direction premise.

It proves `∃ c C : ℝ, 0 < c ∧ 0 < C` such that for every real `r ≥ 1`, with the
same `c,C`, both

```
c*r^(-d+α) ≤ normalizedSourceBallAverage M r
             ≤ C*r^(-d+α)
```

and

```
c*r^α ≤ sourceBallMass M r ≤ C*r^α.
```

Here `normalizedSourceBallAverage M r = (r^d)⁻¹ * sourceBallMass M r` and
`sourceBallMass M r = ∑ x ∈ (M.finite_ball r).toFinset, M.tau x`.  Thus the
statement is at the actual uncut critical source law, not a finite-window law.
It asserts two-sided `Θ`-comparisons, not ratio-one asymptotics or regular
variation.

The companion theorem
`I54.corrected_spatiallyAveragedEta_I_5_4_of_spatialTwoPointAverage_and_basisDistinctSecondWindowLimit`
rewrites the exponents as `-d + 2 - (2-α)` and `2 - (2-α)`.  This is the
source's spatially averaged `η = 2 - α` conclusion in both normalized and
unnormalised forms.

## Regime coverage and proof content

The existing strict/boundary split is used without alteration:

- HD alternative 1 is strict Case 1, `3α < d`.
- At `α < 2`, HD alternative 2 also implies `3α < d` because `d > 6 > 3α`.
- HD alternative 3 forces `α = 2` and is therefore outside this corollary's
  hypothesis `α < 2`.
- The only remaining HD+ alternative is `d = 3α < 6` with `Hydro`; its lower
  bound uses exactly the coordinate-basis `DistinctSecondWindowLimit` inputs.

The upper side uses only `SpatialTwoPointAverage`.  There is no `hSecond`,
external-majorant-decay substitute, global-volume-sum substitute, pointwise
profile assumption, or new assumption equivalent to the target comparison.
The genuinely new step in `Final.lean` multiplies the normalized comparison by
the positive factor `r^d`, proves the real-`rpow` exponent identities, and
obtains both mass comparisons with the original common constants.  The η-form
is then derived without changing any probabilistic input.

This assembly consumes the current production `I54/Assembly.lean`; it neither
relabels that file as FULL by itself nor claims a new proof of I.2.13 or of a
pairwise-distinct window limit.

## Source fidelity and retained erratum

The supplied PDF was checked directly at printed pages 54–55.  Corollary I.5.4
prints

```
r^(-2) * ∑_{x∈B_r} P_{β_c}(0 ↔ x) ≍ r^(-d+α),   α < 2, r ≥ 1.
```

The extracted production source at `paper-tex.txt` lines 1578–1597 agrees.  Its
proof instead cites I.2.13 for `∑_{B_r} τ ≲ r^α` and derives a matching lower
ball-mass comparison from cutoff mass concentration and the first moment.
Those inputs support the repaired `r^(-d)` spatial average used here.

The false literal statement remains separately refuted by the unchanged
production theorem
`I54.not_literal_squaredSourceBallAverage_upper`: if `d-α > 2`, the diagonal
`τ(0)=1` prevents the printed `r^(-2)` upper comparison.  `Final.lean` prints
its axioms again as a compatibility check.  No literal FULL claim is made.

## Validation

Run from this member directory:

```
./validate.sh
```

The script uses the current production Lake environment read-only and invokes

```
lake env lean -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true -j 1 -R <member-root> \
  -o <member-root>/.buildlib/PercLib/CriticalLRP/Analysis/GyrationMoments/I54/Final.olean \
  -i <member-root>/.buildlib/PercLib/CriticalLRP/Analysis/GyrationMoments/I54/Final.ilean \
  <member-root>/PercLib/CriticalLRP/Analysis/GyrationMoments/I54/Final.lean
```

The focused check passed on Lean 4.35.0.  It was not a package-wide build.
The exact output is in `logs/Final.strict.log`; both substantial new exports and
the retained counterexample depend only on `propext`, `Classical.choice`, and
`Quot.sound`.  There is no `sorry`, `admit`, `native_decide`, custom/global
axiom, or `sorryAx`.

Source SHA-256 at validation:
`52236352750b9743259f67b2f6424ee40a275200ff462c8ee566a220c511832a`.

## Suggested ledger wording

**I.5.4 — FULL at the proved corrected `r^(-d)` normalization and explicit
conditional scope.** `I54/Final.lean` assembles every HD+ alternative at `α<2`
at the actual uncut critical source law.  With named `SubcriticalFiniteMean`,
uncut critical-mean divergence, the genuine I.2.13 `SpatialTwoPointAverage`
input, and basis `DistinctSecondWindowLimit` inputs only in the `d=3α<6` Hydro
boundary, it proves one common-constant two-sided comparison for both
`r^(-d)∑_{B_r}τ` and `∑_{B_r}τ`, together with the spatially averaged
`η=2-α` forms.  This does not prove those predecessor gaps canonically.  The
literal printed `r^(-2)` comparison remains refuted by
`not_literal_squaredSourceBallAverage_upper` and is not promoted.
