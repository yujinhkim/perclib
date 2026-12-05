# I.4.18: Case-3 model completion and the $\ell \ge 4$ erratum

## Integration and ledger disposition

Reviewed packet `.ultramath/smx7u053k/m3/I418Case3` is integrated at
`Analysis/Polygon/CaseThree/{Basic,Main,Audit}.lean`. All three modules are
imported from `PercLib/CriticalLRP.lean`. The original member was accepted after
independent strict checks at base
`02feb43807cc159ad3ae2fb37bae8b8dfab7a480`; its log is
`.scratch/ongoing-validation/i418-case3-review-focused-build.log`.

The source's literal interval `ell ≥ 3` is false: at `ell = 3`, the threefold
diagonal is at least one, whereas the advertised RHS under account vanishing tail
has limit zero. This packet proves the **valid repaired `ell ≥ 4` statement**,
which also covers the source's later use at `ell = 7`. I.4.18 is therefore
classified **FULL with explicit $\ell\ge4$ erratum**, not FULL for the literal
ell=3 endpoint. The endpoint theorem and the three capstones use only standard
axioms. This does not promote I.4.2/I.4.15 or any other row.

## Original packet report


## Outcome and exact scope

**FULL for the source-valid repaired statement:** at an arbitrary normalized
`SourceModelData`, the cutoff polygon bound and diagonal supremum identity are now
proved for every `ell ≥ 4` and every real `r > 0`, with uniform `c,C > 0`, in both
of the following model forms.

1. `exists_uniform_source_polygon_bound_of_caseThree_all_radii` takes the actual
   finite open triangle and vanishing triangle tail, together with the explicitly
   named `SubcriticalFiniteMean` and uncut critical-mean divergence inputs.  It
   **derives** the normalized first-moment limit using
   `PropositionI42Source.caseThree`; that limit is not a hypothesis of the new
   theorem.
2. `exists_uniform_source_polygon_bound_of_case3HDLarge_all_radii` takes actual
   large-distance Case-3 (HD), with the same two criticality inputs.  The existing
   HD convolution chain supplies the finite triangle and its tail.  No finite
   triangle is inferred from zero percolation, and no cutoff or `toReal`
   convention is used to manufacture criticality.
3. `exists_uniform_source_polygon_bound_of_case3HDLarge_all_radii_logError`
   packages the same bound with
   `IsLogErrorFunction (fun r => (M.nablaTail (r^c)).toReal + r^(-c))`
   for the *same* `c` as the bound.  This proves both decay and logarithmic
   integrability of the polygon factor from the actual HD tail.

The required source bound is literally

```text
polyK (M.cutTwoPoint r) ell 0 x
  ≤ C * ((M.nablaTail (r^c)).toReal + r^(-c))
      * ((M.cutMassAt r 0).toReal)^(ell-3)
```

and the conclusion also gives
`(⨆ x, polyK (M.cutTwoPoint r) ell 0 x) = polyK (M.cutTwoPoint r) ell 0 0`.

**Source error, not a proved case:** the printed statement also lists `ell = 3`.
That instance is false: reflexivity makes the threefold diagonal at least one,
whereas the displayed right-hand side tends to zero under tail decay.  The audit
therefore also prints `SourceModelData.not_source_ell_three_bound` and
`one_le_polyK_three`.  No `ell = 3` decay theorem is claimed here; the separate
constant uncut-triangle comparison already in production is unaffected.

**No other numbered result is newly claimed FULL.**  Proposition I.4.2 Case 3 and
the analytic polygon assembly are checked existing dependencies, not results
re-proved by this direction.  The ledger recommendation is to mark I.4.18 FULL
only with the explicit `ell ≥ 4` erratum and the named model hypotheses above.
If a ledger entry means the literal printed `ell ≥ 3` display, that literal claim
must remain classified as false, never FULL.

## Declarations and files

- [Basic.lean](I418Case3/Basic.lean): arbitrary-source triangle/ODE instantiation
  and its `Case3HDLarge` specialization.
- [Main.lean](I418Case3/Main.lean): the same-constants logarithmic-error form.
- [Audit.lean](I418Case3/Audit.lean): axiom reports for all three declarations and
  the retained `ell = 3` obstruction.
- [build.sh](build.sh): focused strict checks only, writing outputs under this
  member directory.

There are no new mathematical definitions, replacement probability laws,
`disjSet` substitutes, finiteness assumptions, black-box tails or moments,
`native_decide`, custom axioms, `sorry`, or `admit`.

## Exact sources and dependency route

Production base: `02feb43807cc159ad3ae2fb37bae8b8dfab7a480`, Lean 4.35.0.
Statement and proof: `.scratch/source/paper-tex.txt`, lines 1288–1324 (Lemma
I.4.18, supplied PDF p. 46).  The first-moment input is the triangle route of
Proposition I.4.2; the polygon proof uses the near/far split and the lower
comparison `E|K| ⪰ r^alpha`.

The proof route in the checked modules is:

```text
Case3HDLarge
  → openTriangleSelf_lt_top_of_case3HDLarge
  → isLogErrorFunction_nablaTail_of_case3HDLarge
  → PropositionI42Source.caseThree
       (actual cutoff absolute continuity + a.e. ODE + hsub + htop)
  → normalized first-moment ratio → 1
  → exists_uniform_source_polygon_bound_of_triangle_first_moment_all_radii
  → new arbitrary-model and HD model capstones.
```

The logarithmic companion additionally uses the proved
`Analysis.isLogErrorFunction_nablaTail_add_rpow_neg`, which is the source's
power-rescaling argument, not an assumed tail bound.

## Focused validation and axioms

Run `bash build.sh` from this directory.  It captures production's `LEAN_PATH`,
then runs exactly three independent commands of the form

```bash
lake env lean -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true \
  -o I418Case3/Basic.olean I418Case3/Basic.lean
```

(and the corresponding `Main` and `Audit` files).  All three passed on Lean
4.35.0.  No package-wide build was run and no production file was written.

Every audit entry reported exactly:

```text
[propext, Classical.choice, Quot.sound]
```

There are no additional axioms and no remaining model-side gap for the stated
`ell ≥ 4` Case-3/HD scope.  The original `Case3HD` hypothesis can be converted to
`Case3HDLarge` by the already checked `case3HDLarge_of_case3HD`; this does not
assert the source's problematic short-distance logarithmic display anywhere it
was not assumed.
