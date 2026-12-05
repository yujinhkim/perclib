# Lemma I.4.11 — source comparison

## Coordinator integration decision

This packet is integrated as **FULL** under the same named-sharpness convention
as Lemma I.4.7. `cutE1_nonneg_and_ofReal_le_of_sharpness` supplies the complete
printed comparison, including its sign, at the actual arbitrary normalized
critical cutoff law. `SubcriticalFiniteMean` remains a visible source input;
it is not claimed as proved. The member's more conservative promotion
recommendation below is retained as the original submission report.

## Verdict

**Do not promote I.4.11 to FULL on the present production base.**  The overlay
proves the complete source algebra at the actual model, with nonnegativity and
normalization, but its real-valued conclusion still consumes the named external
sharpness hypothesis `M.SubcriticalFiniteMean`.  Production does not prove that
hypothesis.  This is the only remaining model-level dependency in the main
extended-real comparison; it is not evidence of a defect in the printed lemma.

The current ledger says that the two-copy rewriting is missing.  That part of
the ledger is stale: it was already present in lower-level modules and is now
also exposed at the source model by `source_exclMass_eq_apartSum`,
`source_diagram_eq`, and `source_remainder_le`.  The genuine ledger gap is the
sharpness/finite-mean input, not the event or the diagram.

## Exact source

Hutchcroft, arXiv:2508.18807v1, Lemma I.4.11 (PDF p. 39) states, for every
`r > 0`,

```text
E1,r <= |B_r|^-1 * sum_{x in B_r} nabla(0,x).
```

The proof (p. 40) rewrites the numerator as the sum of two-point/doorway
differences, applies I.4.12, collapses the five-factor diagram to
`nabla(0,y) (E|K|)^2`, and divides by `|B_r| (E|K|)^2`.

The projection used here is the exact text in production
`.scratch/source/paper-tex.txt`, lines 1041--1080, from the supplied PDF with
SHA256 `c6fa1e85ebe807d99d03417030eb6b6b8e153bd4b357b60c4e6538cc921e22a3`.
Definition I.1.5 (line 93) gives strict subcritical domination of each cutoff
law.  Section I.4.1 (line 840) explicitly calls sharpness a standard input for
infinite-volume moment calculations.

## Clause audit

| Source clause or required operation | Formal target | Audit |
|---|---|---|
| Actual `apartSet` excluded expectation | `source_exclMass_eq_apartSum` | Exact `apartSet` sum at `M.cutLaw r`; no `disjSet` substitution. |
| Five-factor diagram equality | `source_diagram_eq` | Exact countable sums, both mean factors, actual cutoff window triangle. |
| Numerator remainder and uncut comparison | `source_remainder_le` | Exact `ncard`, excluded mass and squared cutoff mean.  The cutoff triangle is dominated by the uncut critical triangle.  Subtraction is explicitly ENNReal truncated subtraction. |
| Finite real source inequality and sign | `cutE1_mem_Icc_of_sharpness` | Gives `0 <= cutE1` and the printed real quotient when the triangle constant is finite.  The first, second and joint window moments are not separately assumed. |
| Printed comparison without a triangle-finiteness assumption | `ofReal_cutE1_le_of_sharpness` | Keeps the ball sum in `ENNReal`.  If it is `top`, the inequality is trivially true.  If finite, `ENNReal.ofReal_le_ofReal` transports the exact real comparison. |
| Nonnegativity together with that comparison | `cutE1_nonneg_and_ofReal_le_of_sharpness` | No extra triangle or second/third-moment premise. |
| First cutoff moment | `cutMoment_one_ne_top_of_subcritical` | Uses strict subcritical domination and the explicitly named sharpness premise.  At `betaCrit = 0` it computes directly in the empty product law. |

The source uses the **uncut** open triangle on the right.  The overlay does not
silently replace it by the cutoff triangle: `source_remainder_le` contains the
separate comparison to `BallAverage.openTriangleNabla`.

The source normalization is also preserved: `cutE1` is the real `VolumeMoments.cE1`
at the actual cutoff statistics, the denominator uses `(M.ball r).ncard`, and
the ball sum is `BallAverage.ballSum`, not a normalized ball sum or an `r^d`
substitute.

## Remaining gap, precisely

`cutMoment_one_ne_top_of_subcritical` consumes

```text
M.SubcriticalFiniteMean :=
  forall beta < M.betaCrit, M.uncutMean beta != top.
```

This is the sharpness statement that the uncut mean is finite throughout the
strictly subcritical phase.  Production's `SharpnessEndpoint/Main.lean`
explicitly identifies this as unproved and notes that zero percolation
probability does not imply it.  The overlay does not infer it from HD, from an
ODE, from finite boxes, or from vanishing percolation probability.

Consequently:

* all source algebra and conversion steps are proved;
* no finite cluster moment is inserted as an opaque local premise;
* the one standard probabilistic literature input is visible in the signature;
* a FULL row under only Definition I.1.3/I.1.5 still requires a proof or an
  independently accepted formalization of that sharpness theorem.

No source correction is claimed.  The finite-real branch never evaluates
`toReal top`, and the extended branch never interprets that junk value as a
proof of the source inequality.

## Validation

`build.sh` checks production revision
`02feb43807cc159ad3ae2fb37bae8b8dfab7a480`, then runs only

```text
lake env lean -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true I411Source.lean
```

from production's environment.  It does not invoke a package build.  Every
`#print axioms` report in `build.log` is exactly `propext`, `Classical.choice`,
and `Quot.sound`.  There is no `sorry`, `admit`, `native_decide`, or custom
axiom.  All source files are in this member's private overlay; production was
not modified.
