# Hydro mixed second window: completed coincident-index component

## Accepted partial scope

`smx7zngud/m2` was accepted after independent review and strict compilation.
Its `Diagonal.lean` and axiom-only `Audit.lean` are integrated under
`Analysis/GyrationMoments/I57HydroMixed/`. The audit is a **single merged file**
covering all 24 declarations from the earlier mixed-component packet plus all
12 new diagonal declarations (36 total). That avoids replacing the older audit
by a file of the same name, and each export uses only `propext`,
`Classical.choice`, `Quot.sound`.

**This is a completed diagonal reduction, not hSecond, hG or a FULL promotion.**
The source ledger remains **49 FULL / 21 PARTIAL / 5 NOT FORMALIZED**, with 21
additional FULL rows needed toward 70. The retained-x distinct four-point
families were subsequently investigated; the other member has now closed with
an exact reduction plus a checked obstruction, not hSecond. See
`CRITICAL_LRP_I57_HYDRO_RETAINED.md`.

## Coincident decomposition

The original finite-ball weighted four-point expansion has an exact split into:

* a part with all of `0≠y`, `0≠z`, `0≠x`, `y≠z`, `y≠x`, `z≠x`;
* its complement, covered by six equality families: `y=z`, `y=0`, `z=0`,
  `x=y`, `x=z`, and `x=0`.

`windowedSpatialSecond_eq_distinct_add_diagonal` proves the lintegral identity
with that exact split, not an inequality used to elide cases.
`weighted_diagonal_le_three_oneBall_add_two_twoBall` proves the complete
non-distinct part is at most `3A + 2C`, where

* `A = Σ_{a∈B_r}Σ_x〈x,u〉² P_r(0,a,x connected)`;
* `C = Σ_{a,b∈B_r}〈a,u〉² P_r(0,a,b connected)`.

The `x=0` term vanishes because its spatial weight is zero. Overcounting
multiple equalities is deliberate. All finite-set identifications and reindexings
are formal, including `x=z` requiring an exchange of `a,b`.

## Bounds and actual normalization

The new three-point cutoff estimate uses native Gladkov, without any distinctness
premise. After identifying quarter-power arms in the existing weighted three-arm
lemma, one-ball and two-ball diagrams are bounded by (up to universal constants)

$$A \le 4\sqrt8\,D_C \sqrt{|B_r|\chi_r},\qquad
C \le \sqrt8\,\chi_r\sqrt{\left(\sum_{a\in B_r}〈a,u〉²\right)F_u(r)},$$

where `D_C = max(F_u, ofReal(C r²) χ)`.

The unweighted ball weight is not silently replaced by `F`: the quadratic
comparison gives `Σ_{a∈B_r}〈a,u〉² ≤ C r² |B_r|`. The remaining cancellation
uses `F ≤ max(F,r²χ)` and `r²χ ≤ max(F,r²χ)` exactly. No false ball-membership
assumption is applied to an unrestricted weighted vertex.

The residual factor obeys, from a real normalized first-moment limit `hP` and
`d=3α`,

$$\sqrt{|B_r|\chi_r}/r^{4α}\longrightarrow 0.$$

Notice that `|B_r|`, `χ/r^α` and `d=3α` leave an exponent of
`(d+α)/2−4α = −2α`, not the desired Hydro `o(r^{-2α})` from median decay.
Hydro is therefore not needed or claimed on the diagonal packet.

`...tendsto_weighted_diagonal_toReal_div_fourAlpha_max` then proves
`Diagonal.toReal/(r^(4α) max(F,r²χ)) → 0`, with all required finiteness before
real conversion. No `toReal`-infinity cancellation is used.

## Exact remaining obligation

`secondWindow_tendsto_zero_of_distinct` proves the actual second-window limit
from the normalized limit of the literal all-pairwise-distinct four-point sum.
That `hDistinct` is the remaining input; it contains the genuinely retained-x
off-diagonal partitions. Once both pieces are supplied, the already accepted
`mixedSpatialRatio_tendsto_zero_of_secondWindow` may derive `hG`, and the Hydro
ODE may consume it. Neither step is claimed prematurely in this packet.

## Validation

Production base `02feb43807cc159ad3ae2fb37bae8b8dfab7a480`; Lean 4.35.0.
Original strict build and audit:
`.scratch/ongoing-validation/i57-hydro-diagonal-review.log`.
Migrated strict build:
`.scratch/ongoing-validation/i57-hydro-diagonal-integrated-focused.log`.
The migrated audit originally collided with the older 24-result audit's
filename. It was merged to retain **all 36 reports**, then checked separately in
`.scratch/ongoing-validation/i57-hydro-merged-audit-repair.log`.
The final full `lake build --wfail PercLib` and import-closure pass with
**2,115 modules**, recorded in
`.scratch/ongoing-validation/i57-hydro-diagonal-parent-build.log`.
No final mirror, dashboard, global axiom dump, release, commit, push or CI
action is claimed.
