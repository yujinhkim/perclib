# Hydro retained-x: exact split reduction and verified obstruction

## Accepted partial scope and end of run

`smx7zngud` has closed with **two accepted PARTIAL packets**, not a solved
Hydro mixed remainder and no FULL promotion. `m2` completed the coincident-index
reduction; `m1` supplies this exact reduced shape and obstruction analysis.

Production integrates
`Analysis/GyrationMoments/I57HydroMixed/{GlobalFirstMixed,RetainedReduction}.lean`.
The merged `Audit.lean` imports them and now contains **43 audited declarations**:
24 from the initial mixed package, 12 from the diagonal package and seven from
this one. All are standard-only. The independently executed
`scripts/i57_retained_k4.py` records exact symbolic counterexample evidence;
it is not itself a Lean theorem or a percolation counterexample.

The ledger remains **49 FULL / 21 PARTIAL / 5 NOT FORMALIZED**, with 21 new FULL
additions required toward 70. `hSecond`, `hDistinct`, `hG` and complete
normalized Hydro ODE control are still open.

## Formal split reduction

For any countable vertex type, decidable equality and independent-edge profile,
`rootedFourPointNineBound_eq_missingX_add_retained` proves exactly

```text
N(o,y,z,x) = 2*A0 + 2*A1 + A2 + 2*D + E + F.
```

Here `A i = rootedFourPointSplit p o y z x i`,
`D = rootedFourPointSplit p o z x y 0`,
`E = rootedFourPointSplit p o z x y 2`,
and `F = rootedFourPointSplit p o x y z 2`.

`rootedSplit_zxy_one_eq_yzx_zero`,
`rootedSplit_xyz_zero_eq_yzx_one`, and
`rootedSplit_xyz_one_eq_zxy_zero` show two of the retained families are
literally the completed missing-x shapes, while another two are the common D.
`rootedSplit_zxy_two_eq_xyz_two_swap` and
`sum_rootedSplit_zxy_two_eq_xyz_two` identify the E and F families after
interchanging the two window terminals. Thus only D and one E/F summed shape
remain beyond the already integrated three missing-x terms.
These are genuine probability-product identities. No first moment, dimension
or Hydro assumption is needed and no desired new majorant is assumed.

## Genuine weighted first mixed moment

`clusterVol_mul_spatialMomentENN_le_four` proves at every actual cutoff law,
radius and direction:

$$E\left[|K|\sum_{x\in K}\langle x,u\rangle^2\right]\le4\chi_r^2 F_u(r).$$

It is the `n=2`, exponents `(0,2)` specialization of the already proved weighted
tree-graph inequality `I59.weighted_labelled_sum_le`, with all model
identifications explicitly checked. No additional hypothesis is introduced and
there is no name-collision with the established `27 χ^4 F` estimate for
`E[|K|²Σ〈x,u〉²]`.

## Exact four-vertex obstruction to the shortcut

The persistent script `scripts/i57_retained_k4.py` enumerates all 64 subsets
of the six K4 edges symbolically. With `z–x` sure-open and the other five edges
independently open with probability `t`, it computes components and exact
probability polynomials and verifies

```text
D = F = A0 = A2 = T3 * c^2,
A1 = T3^2,
E = c^2 * d,
```

with `T3` the actual three-point probability, `c` the actual two-point
connection to the supernode `{z,x}`, and `d` the two-point connection `0↔y`.
The exact limits are

```text
c/t → 2, d/t → 1, T3/t^2 → 8,
E/t^3 → 4, (A0+A1+A2)/t^4 → 128,
t*E/(A0+A1+A2) → 1/32.
```

Consequently `E/(A0+A1+A2) ∼ 1/(32t)` is unbounded. This **disproves the naive
pointwise absorption of retained E into the completed three missing-x families**;
it is not a counterexample to hSecond, hG, Hydro or Lemma I.5.7. It is a
four-vertex finite independent-edge calculation, not a `SourceModelData`
asymptotic assertion.

## Source/proof issue left explicit

The printed I.5.10 two-alternative statement is already refuted in the main
source-fidelity work. Applying it in the I.5.7 Case-2 spatial calculation omits
retained four-point shapes; the valid higher Gladkov bound has all ordered
three-partitions. Expanding both retained triples with three-point Gladkov
puts centres in the ball only at the cost of residual `|B_r|χ_r` diagrams.
Since `|B_r| ~ r^(3α)` and `χ_r ~ r^α`, those factors are `O(r^(4α))`, **not
necessarily `o(r^(4α))`**, so the existing window limits are insufficient.
A further weighted translation that changes the fixed ball also invalidates
the tentative floating-root weight shortcut. That shortcut is not used.

The mathematically correct conclusion is a **gap in the displayed proof**,
not that I.5.7 is false. To finish:

1. control normalized residual distinct-point D and E/F contributions;
2. combine them with the accepted diagonal wrapper and finite-sum Tonelli bounds;
3. retain finiteness preconditions before all real conversions.

No remaining residual normalized limit is treated as a compiled theorem.

## Validation

Independent original strict build and audit:
`.scratch/ongoing-validation/i57-hydro-retained-review.log`.
This also reruns the exact K4 script and records its polynomial limits.
Migrated focused files and merged 43-declaration audit:
`.scratch/ongoing-validation/i57-hydro-retained-integrated-focused.log`.
Persistent script output: `.scratch/ongoing-validation/i57-retained-k4.log`.
Final `lake build --wfail PercLib` and import-closure pass with **2,117
modules**: `.scratch/ongoing-validation/i57-hydro-retained-parent-build.log`.
No production-wide final mirror/axiom dump, dashboard, release, commit, push,
PR or CI check is claimed.

## Follow-up retained-spatial estimates from `smx9k2mqq/m9`

The separately reviewed `RetainedSpatial.lean` packet is **PARTIAL**. It proves
both nested three-point Gladkov factorizations for the retained `D` and `E/F`
split products, with combined constant `8^(1/2)`. At the actual `M.cutProb r`
law, `weighted_retainedZeroSplit_le` and `weighted_retainedTwoSplit_le` sum the
unrestricted weighted spatial vertex using the proved three-centre spatial-arm
estimate. The preceding section's anticipated borderline factor is now an
actual theorem, not merely a power-counting calculation.

The explicit external diagrams use exponents `(1/2,1/4,1/4)`. Two proved
finite-Hölder bounds, `retainedZero_external_le` and
`retainedTwo_external_le`, bound each by `|B_r|χ_r`. The capstones
`sum_weighted_retainedZeroSplit_le` and
`sum_weighted_retainedTwoSplit_le` consequently bound each complete two-window
family by

$$\sqrt{8}\,|B_r|\chi_r\,\bigl(4\max\{F_u(r),C r^2\chi_r\}\bigr).$$

At `d=3α`, with the established ball-volume and first-moment asymptotics, the
factor `|B_r|χ_r` has order `r^(4α)`. These capstones therefore give only a
borderline majorant, **not** the required normalized little-`o`. Nor does the
calculation exhibit a counterexample to Lemma I.5.7: the missing gain could be
specific to the off-diagonal sums. The exact original
`I54Boundary.DistinctSecondWindowLimit M u` remains open; it is not replaced by
an assumption that either external majorant tends to zero.

The coordinator independently reran the member's strict focused check and all
ten foundational-dependency reports, and separately checked the migrated
source. The staged migration log is
`.scratch/integration-smx9k2mqq-m9/logs/RetainedSpatial.migrated.log`.
The module uses no new definitions, weakened source statement, or hidden
normalized-decay premise. This follow-up does not change the statement-level
ledger status.

The imported parent `lake build --wfail PercLib` and import closure passed at
2,200 modules. Full source-matched validation then exited zero: package build,
all listed strict elaborations, whole-package foundational-dependency checks
with no `sorryAx`, 71 Python tests, and import/semantic/source-restitution
guards. The validation log and marker are respectively
`.scratch/verification/smx9k2mqq-current-source-validation.log` and
`.scratch/verification/current-validated-state.json`. The exact Lean-source
digest is `0efd00593f05784d777ab37b666ebf18e081184013e27fb7a0179c9bf473dcde`.
The general dependency-graph test deliberately retains an open-input fixture;
its expected classification is not treated as proof of those inputs.
