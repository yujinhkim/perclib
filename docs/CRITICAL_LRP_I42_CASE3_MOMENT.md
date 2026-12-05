# Arbitrary normalized Case 3 of Proposition I.4.2 and moment consumers

## Normalized first-moment Case 3

`Analysis/Cutoff/I42/CaseThree/Basic.lean` proves
`PropositionI42Source.caseThree`: for arbitrary normalized source data,

* `Tendsto (PivotFlux.cutE1 M) atTop (𝓝 0)`; and
* the cutoff mass normalized by `(α/β_c) r^α` tends to one.

The normalized hP is a **conclusion**, not an input. Retained are
`SubcriticalFiniteMean` and uncut critical-mean divergence, plus a finite
`openTriangleSelf` and vanishing real-valued `nablaTail`.

The triangle bound `nablaTail_le_self` shows that the tail is finite at every
radius. `tendsto_nablaTail_of_toReal` therefore uses
`ENNReal.tendsto_toReal_iff` legitimately, without a `toReal ⊤` cancellation.
The signed cutoff-defect estimate yields `cutE1 → 0`, then the existing E0
limit, composite-defect limit, critical divergence and
`CornerSafe.first_moment_asymptotic_ae` supply the normalized limit. A
finite-window compact-AC/a.e. critical ODE is used, not a derivative at every
attained radius. `caseThree_of_case3HDLarge` derives the triangle/tail inputs
from the proved large-distance HD package without asserting HD itself or the
criticality inputs.

This proves the main normalized Case-3 assertion rather than deferring hP.
It is not a new proof of the named sharpness, criticaltail, or other error-log
assertions, which remain separate.

## Normalized phase disjunction

`normalized_of_phase_disjunction` composes the existing Case-1 and Case-2
first-moment consumers with the new Case-3 theorem: either `d > 3α`, or
`d = 3α` plus `Hydro`, or finite triangle plus vanishing tail. It returns the
main normalized first-moment limit, not an unproved collection of all
error-log statements. This is a valid phase-disjunction handoff, not a claim
that the remaining model instantiations are complete.

## All-order moment consumers

Four higher-moment wrappers now remove hP from the preceding Case-3
all-order assembly. They retain its exact `mixedMoment` ratio tending to one
and regular-variation index `(2p−1)α` for every `p ≥ 1`:

* triangle/tail and explicit subcritical/divergence plus `CriticalVolumeTail`;
* `Case3HDLarge` with the same phase/tail inputs;
* triangle/tail with an explicit `SusceptibilityBound`;
* large-distance HD with that named susceptibility bound.

`subcriticalFiniteMean_of_susceptibilityBound` proves the first phase input
immediately from `β < β_c` and the mean-field bound; it is not deduced from
HD(3) or zero percolation. `exists_criticalVolumeTail_at_source` supplies the
critical tail using the finite-source two-intensity comparison at the actual
infinite law. There is no finite-window replacement. The named bound itself
(`χ_β ≤ K/(β_c − β)` for `β < β_c`) and htop are not discharged, so these remain
conditional I.4.20 Case-3 assemblies, not FULL promotions.

## Verification

`verify.sh` was run independently. It builds the module with the required
strict Lean 4.35.0 flags, imports the emitted module via a package-complete
overlay, and audits all nine declarations with exactly `propext`,
`Classical.choice` and `Quot.sound`. The forbidden-construct scan passes.
Production now contains the same proof and audit, and both build successfully.
