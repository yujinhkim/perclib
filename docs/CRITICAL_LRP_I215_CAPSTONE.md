# Corollary I.2.15: paired cutoff and uncut median assembly

## Result

`Tightness/I215/Capstone/Final/{Main,Audit}.lean` contains the coordinator's
checked capstone

`Tightness.corollary_I_2_15_of_spatialTwoPointAverage`.

Given exactly `M2I215.SpatialTwoPointAverage M`, it returns two inequalities:

* a positive constant with, for every `r ≥ 1`,
  `(M.Mr r : ℝ) ≤ C * r^((d+α)/2)`;
* a positive constant with, for every `r ≥ 1`,
  `(M2I215Uncut.MrCrit M r : ℝ) ≤ C * r^((d+α)/2)`.

The two bounds isolate the actual cutoff `M.Mr` and uncut `MrCrit` quantities.
The universal `up-to-constants` nature of the source allows separate constants;
the already proved members use matching formulas. There is no substitution of
`r^d`, a finite-torus median, a free-floating square-root tail, or an arbitrary
median carrier for the actual percolation balls.

**I.2.15 is promoted to FULL at this named-predecessor scope**, the eighth
new FULL result under the explicit target of 70. Actual ledger:
**48 FULL / 22 PARTIAL / 5 NOT FORMALIZED**, with **22** additions still needed.

## Why the predecessor is not circular

`M2I215.SpatialTwoPointAverage M` literally asserts

```lean
∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
  ∑ x ∈ (M.finite_ball r).toFinset, M.tau x ≤ C * r ^ M.α.
```

This is the ball-averaged two-point bound stated as Theorem I.2.13, including
its constant, constant sign and every-radius quantifier. It is **not** renamed
median or volume-tail output. The older Theorem-I.2.13 canonical producer
is still incomplete; the named hypothesis in this corollary makes that
obligation visible. The `2≤α` Case-2 adapter is only one partial producer,
and the elementary `α≥d` non-vacuity bound does not prove the general regime.

The two already formalized ingredients do the remaining corollary work:
`M2I215.Mr_le_rpow_of_spatialTwoPointAverage` proves the cutoff bound, and
`M2I215Uncut.MrCrit_le_rpow_of_spatialTwoPointAverage` proves the uncut
bound. Their proof uses the explicit ball average, critical two-point rows,
cutoff-to-uncut domination, median/quantile identities and finite real
conversions. The capstone merely pairs their exact outputs; it does not
turn a partial predecessor into an unconditional theorem or replace direct
probabilistic inputs by shadow laws.

Other source items are unaffected, especially I.2.13/I.2.14 and hydro's
`Mr/r^((d+α)/2) → 0` refinement. This gives one named row, not the whole
universal two-point picture.

## Validation

Source: arXiv:2508.18807v1, Corollary I.2.15, with the predecessor statement
I.2.13. Production base `02feb43807cc159ad3ae2fb37bae8b8dfab7a480`,
Lean 4.35.0. Local capstone and its separately imported audit pass strict
focused compilation in
`.scratch/ongoing-validation/i215-local-capstone-review.log`. The capstone
and both underlying median estimates print only
`propext`, `Classical.choice`, `Quot.sound`.
The migrated check is
`.scratch/ongoing-validation/i215-capstone-integrated-focused.log`.

Subsequent `lake build --wfail PercLib` and
`python3 scripts/check_import_closure.py PercLib --exclude-quarantined`
passed with **2,112 modules**, recorded at
`.scratch/ongoing-validation/i215-capstone-parent-build.log`.
No production-wide mirror, global final axiom dump, dashboard, release,
push, PR or CI completion is claimed. Accepted dirty-tree work and the
unrelated existing workflow edit remain untouched.
