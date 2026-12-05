# I.2.13 / I.2.14 conditional source assembly


## Recommendation

- **I.2.14: conditional FULL at the explicit large-distance external-input scope below.** The final theorem proves the literal all-`x ≠ y` two-sided statement, not merely a spatial consequence. It is not an unconditional canonical-model instantiation.
- **I.2.13: PARTIAL.** The packet adds the pointwise-upper and HD Case-3 routes, the matching lower spatial consequence for `α < 1`, and a four-regime disjunctive assembly. It does not formalize the general external averaged estimate from [76] in the remaining non-HD range `1 ≤ α < d`.

No source correction is required. PDF p. 27 was cross-checked directly. The source has exactly `∑_{x∈B_r} P(0↔x) ≼ r^α` for `r ≥ 1`, and, when `α < 1`, `P(x↔y) ≍ ‖x-y‖^{-d+α}` for every `x ≠ y`.

## Final I.2.14 capstone and all extra premises

`i214_and_i213_of_largeDistanceBounds` takes a `SourceModelData M`, `hα1 : M.α < 1`, arbitrary real `R`, positive `c,C`, and the following **two external one-sided large-distance estimates**:

- `hLargeLower`: for every `z` with `R ≤ M.S.dist 0 z`,
  `c * dist(0,z)^(-d+α) ≤ twoPoint βc 0 z`;
- `hLargeUpper`: for those same `z`,
  `twoPoint βc 0 z ≤ C * dist(0,z)^(-d+α)`.

These are the remaining external analytic/lace-type inputs. No global two-sided comparison, `SpatialTwoPointAverage`, or theorem-wrapping input structure is assumed. There is **no separate `β_c > 0` premise**: `exists_nonzero_dist_ge` constructs a nonzero lattice point past every source-norm radius, and `betaCrit_pos_of_large_lower` shows that the lower estimate forces positive critical intensity.

The conclusion contains:

1. positive `a,A` with the literal lower **and** upper comparison for `twoPoint βc x y`, for all `x ≠ y`, using `M.S.dist x y` and exponent `-d+α`;
2. `M2I215.SpatialTwoPointAverage M`;
3. a positive `a` such that `a*r^α ≤ ∑_{x∈B_r} tau x` for every `r ≥ 1`.

The short-distance argument is proved, not assumed. On `(B_R).erase 0`, `exists_pos_mul_le_of_finite` takes a positive minimum ratio. `twoPoint_pos_of_betaCrit` proves off-diagonal positivity by one direct open edge in the support graph. `exists_twoPoint_comparison_of_large_anchored` combines these finite bounds with the large-distance inputs, and `exists_twoPoint_comparison_of_large` transports the result to arbitrary pairs by translation invariance. The matching spatial lower bound then uses production `I214.exists_sum_tau_lower_of_i214_lower`.

## I.2.13 components

- `spatialTwoPointAverage_of_pointwiseUpper`: an anchored pointwise upper power law with `α < d` implies the full source-ball estimate. `exists_tau_le_wt_of_pointwiseUpper` handles `ρ < 1`, `ρ ≥ 1`, and the origin explicitly. The proof uses `CriticalLRPConv.srcNorm_ball_shell_bound` at shell parameter `α` and log exponent zero, then `(1+r)^α ≤ 2^α r^α`. It uses the actual normalized source norm and uncut critical law.
- `spatialTwoPointAverage_of_i214_upper`: specializes that result to `α < 1`.
- `spatialTwoPointAverage_of_caseThree`: uses the existing genuine Case-3 estimate on `B_{2r}` and `r ≥ 3`, where `(log r)⁻¹ ≤ 1`; the generic `spatialTwoPointAverage_of_large_ball` handles all smaller radii using the fixed finite ball and `τ ≤ 1`.
- `spatialTwoPointAverage_of_externalRegimes`: exactly four alternatives: `d ≤ α`; `α < 1` with pointwise upper input; HD Case 2 with `d > 6`, `2 ≤ α`, and its pointwise input; or `Case3HD`.

The `d ≤ α` branch is theorem-complete from production cardinality bounds and `τ ≤ 1`. The pointwise upper bound conjectured for all `α < d` is **not** asserted unconditionally. The existing arbitrary-dimensional `RandomBoxExit` decomposition is not claimed to imply the missing two-sided pointwise estimates; its subsequent analytic induction remains a genuine gap.


## Files and validation

- Source: `Basic.lean` (560 lines, `module`, `public import`, `@[expose] public section`, production docstrings).
- Reproducible command: `build.sh`.
- Exact successful output: `build.log` (`exit status: 0`).
- Every exported theorem has `#print axioms`; every audit reports only `propext`, `Classical.choice`, and `Quot.sound`.
- No `sorry`, `admit`, `native_decide`, custom/global axiom, production edit, reset, package-wide build, or canonical instantiation was used. Earlier counterexamples and source caveats were not changed.

Validation was focused compilation of this source with the required strict flags. Full production integration and package-wide validation remain coordinator tasks.
