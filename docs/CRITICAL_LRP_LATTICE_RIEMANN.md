# Weighted lattice-ball Riemann sums on the source norm

## Integration note

The reviewed source is now at `Analysis/LatticeBallRiemann.lean` in production.
It imports the migrated `PercLib.CriticalLRP.LatticeGeometry` API (and its
`FiniteVolume` namespace). The seven reported capstones use only `propext`,
`Classical.choice` and `Quot.sound` under independent strict compilation.
This is generic normed-unit-cell analysis, not an instantiation of
arbitrary `SourceModelData`, a full big-O packaging theorem or a percolation
moment/ODE theorem. These distinctions remain explicit below.


**Member:** m4 (swarm `smx6stqzi`) · **Source:** Hutchcroft, *Critical long-range percolation I*,
arXiv:2508.18807v1 · **Lean:** 4.35.0 + Mathlib, no `sorry`/`admit`/`native_decide`/custom axioms.

**Deliverable:** `.ultramath/smx6stqzi/m4/lean/LatticeBallRiemann.lean` (968 lines, validates under
the strict flags below, all exported capstones depend only on `propext`, `Classical.choice`,
`Quot.sound`).

**Validation actually run** (from the production root, production tree read-only):

```
lake env lean -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true \
  -o .ultramath/smx6stqzi/m4/lean/LatticeBallRiemann.olean \
  .ultramath/smx6stqzi/m4/lean/LatticeBallRiemann.lean
# exit 0, no warnings, no errors
```

No package-wide build was run; the module only *imports* production
`PercLib.CriticalLRP.LatticeGeometry` and Mathlib.

## 1. The source-norm data is packaged, and its analytic consequences are derived

`SourceNormData d` carries exactly Definition I.1.3's standing data: a function `rho` on
`Fin d → ℝ` with the four norm axioms and the paper's normalisation that the unit ball has
Lebesgue measure one.  Everything else is **proved**, not assumed:

* `SourceNormData.continuous` — `ρ` is continuous (derived from the axioms via the coordinate
  bound `rho_le_sum` / `rho_le_const_mul_norm`);
* `SourceNormData.rho_unit_cube_le` — `ρ ≤ cubeConst` on `[0,1]^d`, where
  `cubeConst = ∑ᵢ ρ(eᵢ)` is the diameter constant `C` of the paper's proof of I.4.6;
* `SourceNormData.exists_lower` — `∃ c > 0, c‖x‖ ≤ ρ x` (compactness of the unit sphere), so that
  `ρ`-balls are contained in boxes and lattice balls are finite (`latticeBall_finite`);
* `SourceNormData.volume_normBall` — `|B_R| = R^d` for the Lebesgue measure, from
  `Measure.addHaar_smul` and the unit-ball normalisation (this is where (∗) enters);
* `SourceNormData.normBall_smul` — `R • B_1 = B_R`.

## 2. The unit-cell tiling of `ℤ^d`

`cell x := x + [0,1)^d ⊆ ℝ^d`, `toReal : (Fin d → ℤ) → (Fin d → ℝ)`:

* `volume_cell : volume (cell x) = 1`; `measurableSet_cell`;
* `cell_disjoint : x ≠ y → Disjoint (cell x) (cell y)`;
* `iUnion_cell : ⋃ x, cell x = univ` (via `cellOf y = ⌊y⌋`), `mem_cell_cellOf`;
* `volume_biUnion_cell : volume (⋃ x ∈ s, cell x) = s.card` (finite disjoint union).

## 3. Lemma I.4.6, sharpened, for an arbitrary source norm — both halves

Paper (p. 36): `|B_r| = r^d ± O(r^{d-1})`, proved there by exactly this cell argument.

* `SourceNormData.ncard_latticeBall_le : |B_R| ≤ (R+C)^d` — cells of points of `B_R` lie in
  `B_{R+C}` and are disjoint of volume 1.
* `SourceNormData.ncard_latticeBall_ge : (R-C)^d ≤ |B_R|` — every point of `B_{R-C}` lies in the
  cell of a point of `B_R` (`normBall_subset_iUnion_cell`).
* `SourceNormData.ncard_latticeBall_sub_pow_isBigO : ∃ K ≥ 0, ∀ R ≥ max 1 C,
  ||B_R| - R^d| ≤ K R^{d-1}` with the explicit `K = d·2C·(1+C)^{d-1}`, via
  `pow_succ_sub_pow_succ_le`.

This is the general-norm big-O remainder that the ledger row **I.4.6 currently lists as open**
(`docs/COVERAGE.md`: "Arbitrary-norm cube tiling and the sharper `r^d ± O(r^(d−1))` remainder, even
in the sup norm, remain open in WS008").  Nothing here uses the sup norm.

## 4. The lattice-versus-Lebesgue comparison (the I.5.18 / I.5.29 mechanism)

`SourceNormData.abs_sum_sub_setIntegral_le`: for `f` locally `ρ`-Lipschitz with constant `L` and
bounded by `M` on `B_{R+C}` and `IntegrableOn f (B_{R+C})`,

```
|∑_{x ∈ B_R} f(x) − ∫_{B_R} f| ≤ L·C·|B_R| + 2·M·(|B_{R+C}| − |B_{R−C}|).
```

The two halves are proved separately:

* `abs_sum_sub_unionIntegral_le` — the exact cell identity
  `∑_{x∈B} f(x) − ∫_{⋃ cells} f = ∑_{x∈B} ∫_{cell x} (f(x) − f)` (via
  `integral_biUnion_finset` and `volume_cell`), each cell bounded by `L·C`;
* `abs_setIntegral_shell_le` — the mass of the shell `B_{R+C} \ B_{R-C}`, using
  `integral_inter_add_sdiff` and `Measure.measure_sdiff`.

## 5. The even directional monomial `⟨y,u⟩^{2m}`

`wmono u m z = (∑ᵢ zᵢ uᵢ)^{2m}`, with

* `abs_sum_mul_le : |⟨z,u⟩| ≤ (∑‖uᵢ‖)‖z‖`;
* `abs_wmono_le`, `abs_wmono_sub_le` (the `abs_pow_sub_pow_le` Lipschitz bound on `‖y‖,‖z‖ ≤ R'`);
* `SourceNormData.latticeBall_wmono_discrepancy` — the fully explicit statement

```
|∑_{x∈B_R} ⟨x,u⟩^{2m} − ∫_{B_R} ⟨y,u⟩^{2m}|
  ≤ (2m·(U/c)·((U/c)(R+C))^{2m−1})·C·|B_R|
    + 2·((U/c)(R+C))^{2m}·((R+C)^d − (R−C)^d),      U = ∑ᵢ‖uᵢ‖,  R ≥ max 1 C,
```

  where `c` is the coordinate lower bound for `ρ` (returned by the theorem);
* `SourceNormData.setIntegral_wmono_normBall` — homogeneity
  `∫_{B_R} ⟨y,u⟩^{2m} = R^{d+2m} ∫_{B_1} ⟨z,u⟩^{2m}` (from
  `Measure.setIntegral_comp_smul_of_pos` plus `mul_pow`), which is the source's normalisation of
  the weighted balls and removes the `u = 0` degeneracy question (the formula is an identity for
  **every** `u`, including `u = 0`, not a vacuous ratio).

## Remaining obligations

**Completed extension:** `Analysis/LatticeBallRiemannAsymptotic` now proves item 1
below, including `IsBigO`, scaled convergence and `IsEquivalent`, and bridges
the actual normalized source model through `toLatticeBallRiemann`. Its
zero-integral and degree-zero cases are handled separately. These analytic
results do not complete item 2 or promote I.5.18/I.5.29. The old explicit plan
is retained as the description of what the extension proved, not as an open
claim. See `docs/CRITICAL_LRP_LATTICE_RIEMANN_ASYMPTOTIC.md`.

1. **The `O(R^{d+2m-1})` packaging for the monomial — now completed.**  Given §5 the two terms are
   `2m C (U/c)^{2m}(R+C)^{d+2m-1}` and `4Cd (U/c)^{2m}(R+C)^{d+2m-1}`, hence
   `≤ (1+C)^{d+2m-1}(U/c)^{2m}C(2m+4d)·R^{d+2m-1}` for `R ≥ max 1 C` — but the formal passage is a
   case split on `m = 0` (where the exponent `2m−1` degenerates) plus `Nat` exponent arithmetic
   (`(2m−1)+d = d+2m−1`, `2m+(d−1) = d+2m−1`).  An attempt at this packaging did not elaborate in
   the time available and was reverted; §5 plus §3 is what is verified.  Any worker redoing it
   should *not* need to redo any analysis.
2. **Percolation-side integration.**  The formula above is the *lattice calculus* input; turning it
   into the ODE of Lemma I.5.18 (resp. the monomial partition identity of Lemma I.5.29) still
   requires the actual cluster-moment asymptotics, the `|K ∩ B_r|`-type error estimates
   (I.5.9/I.5.10) and the HD+ inputs, which are outside direction B.  In particular this module
   proves **nothing** about clusters, moments or the ODE; and it does not supply the missing
   I.5.21/I.5.22 internal limits or the canonical `N` moment formula.
3. Lemma I.4.6 above is complete for the *general norm with unit-ball volume one* and the
   `r ≥ max 1 C` filter.  It does not formalise the paper's "as `r → ∞`" phrasing in `Filter`
   form, but the content is the same statement.

## Two traps for anyone extending this file

* In Lean, `∫ y in s, f y - g` parses as `∫ y in s, (f y - g)`.  Every set-integral subtraction
  must be parenthesised: `(∫ y in s, f y) - g`.  This silently changes theorem *statements*.
* `MeasureTheory.measure_mono` has the measure as an implicit argument; in
  `have h := measure_mono hsub` the measure is undetermined and the instance search gets stuck.
  Always give the expected type.
