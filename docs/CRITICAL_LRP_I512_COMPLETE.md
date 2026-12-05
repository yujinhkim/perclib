# Lemma I.5.12 — source comparison

## Source and status

- Production: `.scratch/critical-lrp-orchestration`, HEAD
  `02feb43807cc159ad3ae2fb37bae8b8dfab7a480` plus accepted integrations;
  Lean 4.35.0.
- Exact source: production `.scratch/source/paper-tex.txt`, lines 1928–1971,
  arXiv:2508.18807v1, supplied PDF page 65, SHA256
  `c6fa1e85ebe807d99d03417030eb6b6b8e153bd4b357b60c4e6538cc921e22a3`.
- Starting point: accepted partial global assembly `.ultramath/smx5sdcfh/m7/`.

**Status: FULL Lemma I.5.12 for arbitrary normalized `SourceModelData`, with
its phase-transition inputs explicit.**  The final theorem `lemma_I_5_12`
retains exactly the literal `M.Case2HD ∨ M.Case3HD`, the named
`M.SubcriticalFiniteMean`, and `M.uncutMean M.betaCrit = ⊤`.  It does not use a
canonical witness, a specialized metric, a normalized first-moment premise, or
an added dimensional/`α` restriction.  No clause of I.5.12 is excluded.

This is not a claim of the general triangle alternative of Proposition I.4.2.
The stronger HD(2)/HD(3) assumptions of I.5.12 themselves provide the triangle
and tail bounds needed here.

## Literal statement checked

For every such `M`, the conclusion has a positive constant independent of `r`
and `z`, and bounds both exact existing sums `weightedTriangleX M r z` and
`shiftedWeightedTriangleX M r z`, corresponding to `‖x‖₂²` and `‖y-x‖₂²`.  It
holds for **every** `2 ≤ r` and every `z ∈ M.ball r`, with source envelope

```
1                              if 8 < d
Real.log r                     if d = 8
r ^ (α / 2)                    if d = 7
r ^ α * (Real.log r) ^ (-2)   in Case 3 (d = 6, α = 2).
```

The exact cutoff law and arbitrary source norm are unchanged.  The second
diagram follows by the proved cutoff translation identity, not by a surrogate
diagram.  There is no finite-window replacement, `cutoffPiFamily`,
`disjSet`-for-`apartSet`, or `toReal ⊤` shortcut.

## The printed radius defect and its repair

The source requires `R ≥ 2r` in its near/far split and later takes
`R = r^(α/2)` in dimensions seven and eight.  Theorems
`rpow_div_two_lt_self_of_alpha_lt_two` and
`not_two_mul_le_rpow_div_two_of_alpha_lt_two` prove that for `1 < r` and
`α < 2`, `r^(α/2) < r`, so this choice cannot satisfy `2r ≤ R`.  At `α = 2`
the unscaled choice also lacks a constant factor.  This is a proof defect, not
a counterexample to the lemma.

The new dimension-seven argument uses the existing general near/far theorem,
which permits `‖z‖ ≤ qR`, rather than its restrictive `R ≥ 2r` corollary.  Set
`T = r^(α/2)` and `A = 1 + ‖z‖`.

1. For `A ≤ T`, choose `R = 4T`, `q = 1`.  The coarse near estimate and the
   first moment give orders `T` and `T⁻¹ r^α = T`.
2. For `T < A`, choose `R = (1/4) A^(2/3) T^(1/3)`, `q = A/R`, equivalently
   `R = (1/4) A^(2/3) r^(α/6)`.  Then `1/4 ≤ R ≤ A/4`.
   The new frozen near estimate is

   ```
   Σnear Wt 3 0 ‖x‖ * Wt 3 0 ‖z-x‖
     ≤ 8 * ballShellConst 7 4 0 * A^(-3) * (1+R)^4.
   ```

   It freezes the first kernel at shifted radius `A/2` and applies
   `ball_shell_bound_centred` to the second.  The optimized real bounds are
   `A^(-3)(1+R)^4 ≤ 625T` and `(1+A/R)^2 R^(-1) ≤ 256T⁻¹`.
   Since `r^α = T²`, the total is `O(T)` in both branches.

No `2 ≤ α`, exclusion of Case 1, `d = 3α`, `Case2HD`-versus-Hydro substitution,
or stronger two-point hypothesis is introduced.  The intermediate theorem
`weightedTriangles_seven_all_alpha_of_moment_upper` is uniform in every `z`;
the final source-ball quantifier is restored exactly.

## Proposition-I.4.2 input is derived, not assumed

The auxiliary `lemma_I_5_12_of_asymptotic` exposes the normalized first-moment
limit as `hP` for downstream reuse, but the FULL theorem does **not** retain it.
`FirstMomentHD.lean` derives the limit from the actual HD alternatives:

- HD(2): `openTriangleSelf_lt_top_of_case2HD` and the arbitrary-source power
  radial bound feed the existing `isLogErrorFunction_cutE1_of_case2HD`.
- HD(3): `openTriangleSelf_lt_top_of_case3` and
  `logRadialBound_openTriangle_of_case3` feed
  `CutoffDefect.isLogErrorFunction_cutE1_unconditional` at exponent two.

In either case `cutE1 → 0`; with `cutE0 → 0`, the genuine composite cutoff
error tends to zero.  The arbitrary-source `AllSubcritical` compact AC/a.e. ODE
and `CornerSafe.first_moment_asymptotic_ae` then yield

```
M.cutMassReal r / ((M.α / M.betaCrit) * r^M.α) → 1.
```

`SubcriticalFiniteMean` supplies the critical cutoff finiteness used by this
ODE and positivity at finite radii.  `htop` supplies the critical cutoff-mass
divergence.  These are the named phase-transition inputs visible in the final
signature, not new HD, hydro, critical-tail, triangle, hierarchical, or process
facts.  The proof does not assume a global first-moment result for another HD
branch.  In particular, it does not assert or need the general triangle case
left open by the separate Proposition-I.4.2 Case-3 formalization.

## Completed declarations and regimes

- `NearSharp.lean`: finite-lattice and arbitrary-source frozen near estimates.
- `SevenArithmetic.lean`: radius compatibility and optimized real-power bounds.
- `SevenAllAlpha.lean`: both small/large-`z` branches and both exact triangles
  in dimension seven for every positive `α`.
- `FirstMomentHD.lean`: normalized first moment derived from HD(2)/HD(3).
- `Main.lean`: global small-radius extension, all four source regimes, and
  final `lemma_I_5_12`.

The accepted `d > 8`, `d = 8`, and Case-3 assemblies are retained.  Eventual
first-moment comparison is extended to every `r ≥ 2` by monotonicity and a
finite endpoint.  Remaining source-clause exclusions: **none**.  General
Proposition I.4.2 outside these HD alternatives is outside this theorem and is
not claimed.

## Validation

Run `./build.sh`.  It sequentially runs only the five focused modules with

```
lake env lean -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true ...
```

using the production environment and writing overlays solely in this member
directory.  `build.log` is the output.  Every exported result has
`#print axioms`; all reports contain only `propext`, `Classical.choice`, and
`Quot.sound`.  There is no `sorry`, `admit`, `native_decide`, custom axiom, or
production/git/toolchain edit.


## Production integration

The five modules are integrated under `Analysis/GyrationMoments/WeightedTriangle/I512/`. Older partial near/far and radius documents remain unchanged; this new report records the full arbitrary-source theorem and its corrected dimension-seven argument. The production package chain and focused capstone repeat the strict validation.
