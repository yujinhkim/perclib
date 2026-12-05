# Lemma I.5.8: the two mass-transport steps at the actual cutoff law

## Integration note

Production modules: `Analysis/GyrationMoments/I58Transport/{Basic,I58FluxTransport,I58ReflectionLaw,I58ReflectionTransport}.lean`. All 20 capstones passed an independent ordered strict rebuild. This is the precursor transport note. The signed DF cancellation is now supplied by `Analysis/GyrationMoments/I58Cancellation`, alongside independent-product T3/T4 parity; its finite-cluster and `D`-integrability hypotheses remain visible. Other Russo/remainder inputs remain open, and I.5.8 is PARTIAL. See `docs/CRITICAL_LRP_I58_DF_CANCELLATION.md`.


Swarm `smx6qbmks`, member `m1`, direction A (Lemma I.5.8, spatial second moment).
Files (all strict-compiled; `#print axioms` = `propext`, `Classical.choice`, `Quot.sound`):

| file | contents |
|---|---|
| `Defs/Basic.lean` | `ℝ≥0∞`-valued connection indicators `indC`/`indN`, the flux integrands `termA`/`termB`, the fluxes `fluxA`/`fluxB`, the rooted flux, the quadratic weight `qWeight u z = ⟨z,u⟩²` (with `qWeight_neg`), the ball weight `ballWeight ρ r` |
| `I58FluxTransport.lean` | **first transport step** `lintegral_fluxA_eq_fluxB`, its cutoff-law form, the attained-radii facts |
| `I58ReflectionLaw.lean` | point reflection preserves the cutoff law and exchanges clusters |
| `I58ReflectionTransport.lean` | **second transport step (BC)** `lintegral_BC` and its cutoff-law form |

Exact command (from the production worktree `.scratch/critical-lrp-orchestration`):

```sh
M1=.../.ultramath/smx6qbmks/m1
LEAN_PATH="$M1:$LEAN_PATH" lake env lean -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true -R $M1 -o $M1/Defs/Basic.olean $M1/Defs/Basic.lean
# likewise I58FluxTransport.olean, I58ReflectionLaw.olean, I58ReflectionTransport.olean
```

(`check.sh` in this directory runs all four in order and prints the axiom reports;
`LEAN_PATH` must contain `$M1` because `-R` only fixes the module root of the input file.)

## 1. What the source claims, and what is now proved

The proof of Lemma I.5.8 (PDF p. 58) begins with the two displays

    (1/β_c|J'(r)|) d/dr E_r[ Σ_{x∈K} ⟨x,u⟩² ]
      = E_r[ Σ_{x∈K} Σ_{y∈B_r(x)} 1(y∉K) Σ_{z∈K_y} ⟨z,u⟩² ]
      = E_r[ Σ_{x∈K} Σ_{y∈B_r}     1(y∉K) Σ_{z∈K_y} ⟨z-x,u⟩² ]

> "where the second equality follows by using the mass-transport principle to exchange the
>  roles of `0` and `x`."

**Theorem `lintegral_fluxA_eq_fluxB`** (no moment, finiteness, BK or restoration
hypothesis): for every translation-invariant law `μ` on `Config (Z^d)`, every displacement
weight `χ` (the ball `B_r`, closed or strict — no finiteness of the ball is used) and every
spatial weight `Q ≥ 0`,

    ∫ Σ_x 1(0↔x) Σ_w χ w 1(x+w ↮ 0) Σ_z 1(x+w ↔ z) Q z
      = ∫ Σ_x 1(0↔x) Σ_w χ w 1(w ↮ 0) Σ_z 1(w ↔ z) Q (z − x) .

**Theorem `cutLaw_lintegral_fluxA_eq_fluxB`** instantiates it at `M.cutLaw r` for an
arbitrary normalized `SourceModelData`, with `χ = ballWeight M.S.ρ r` (the genuine ball
`{y | ρ y ≤ r}` of the source norm) and `Q = qWeight u` (the genuine `⟨z,u⟩²`).

### Proof

Three ingredients, none of them a finite-model substitute:

1. *Per-`x` invariance of the law*: `μ.map (shiftConfig x) = μ` applied inside the single
   `x`-summand (`lintegral_termA_shift`), which moves the events at `0, x+w, z` to events
   at `−x, w, z−x`.
2. *A pointwise indicator collapse*: `1(0↔−x)·1(w ↮ −x) = 1(0↔−x)·1(w ↮ 0)`
   (`indC_mul_indN_collapse`).  On `0 ↔ −x` the sites `w` and `−x` are connected exactly
   when `w` and `0` are; off that event both products vanish.  This is the entire content of
   "the `y ∉ K` condition moves from the `x`-anchored ball to the origin-anchored ball".
3. *The shear* `(x,z) ↦ (−x, z−x)` of the double cluster sum, an involution of `Z^d × Z^d`
   (`shearPair`), applied through `Equiv.tsum_eq`.

Combining 1–3 gives the per-`(x,w,z)` identity `∫ termA = ∫ termB(−x,w,z−x)`; the shear
reassembles the double sum.  Everything is `ℝ≥0∞`-valued, so no summability hypothesis
appears.

The identity is *uniform in the displacement weight* `χ`: `χ = 1_{ρ ≤ r}` is the closed ball
and `χ = 1_{ρ < r}` the strict ball, and both are proved (`..._strictBall`).
`volume_attainedRadii` and `ae_ballWeight_closed_eq_strict` show that the attained radii
`{ρ y | y ≠ 0}` form a Lebesgue-null set, and that the two conventions agree off it.  The
transport step is therefore valid at *every* radius; the closed-vs-strict (off-corner)
discrepancy of the printed formula (I.5.2) is **not** in this step — it is in the
differentiated statement, whose main terms contain the step functions `r ↦ |B_r|` and
`r ↦ Σ_{y∈B_r}⟨y,u⟩²`.

## 2. The second transport step ("exchange the roles of `0` and `y`")

`VolumeMoments/I58Reflect.lean` establishes that this step is the point reflection
`ρ_y : x ↦ y − x` in the midpoint of `0` and `y` (a per-site symmetry, not a translation),
and derives the comparisons `(BC)` and `(DF)` from an abstract hypothesis `PRefl`.  Here the
model content of `PRefl` is proved for the genuine cutoff law, and `(BC)` itself is proved at
the level of the law.

* `edgeMeasure_map_perm` — the independent-edge law is invariant under *any* permutation of
  the countable edge set fixing the edge-open probabilities (general form of
  `edgeMeasure_shift_invariant`).
* `cutKernel_refl`, `cutLaw_map_reflConfig` — `(M.cutLaw r).map (reflConfig y) = M.cutLaw r`
  for every `y`, where `reflConfig y` is the involution of configurations induced by
  `x ↦ y − x`.  The kernel argument is radiality: `‖(y−x) − (y−z)‖ = ‖z−x‖`.
* `connects_reflConfig_iff`, `cluster_reflConfig` — the reflection is a graph isomorphism and
  `K_{y−x}(ρ_y ω) = ρ_y '' K_x(ω)`; in particular `K_y(ρ_y ω) = ρ_y '' K_0(ω)`.
* **`lintegral_BC`** — for any law invariant under all point reflections, any displacement
  weight `χ` and any even `Q ≥ 0`:

      ∫ Σ_y χ y 1(y∉K_0) |K_0| Σ_{z∈K_y} Q z
        = ∫ Σ_y χ y 1(y∉K_0) |K_y| Σ_{x∈K_0} Q (x − y) .

  These are exactly the two halves of `I58Collapse.exchangeDefect`
  (`|K| Σ_{z∈K_y} q(z) − |K_y| Σ_{x∈K} q(x−y)`), so this is the vanishing of the mean of the
  `Q`-weighted exchange defect — the `(BC)` half of the collapse to (I.5.3), for the
  nonnegative weight `Q = ⟨·,u⟩²` (which is even: `qWeight_neg`).
* **`cutLaw_lintegral_BC`** — the same at `M.cutLaw r` with the ball weight and `⟨·,u⟩²`.
* **`integral_BC_sub_eq_zero`** — the real-valued consequence: if the `ℝ≥0∞` mean is finite,
  the mean of the `(BC)` half of `I58Collapse.exchangeDefect` is zero,
  `∫ (A.toReal − B.toReal) = 0`.  This is the form the collapse to (I.5.3) consumes.

## 3. What is still missing for a FULL I.5.8

These are genuine gaps, not hidden hypotheses:

1. **The Russo derivative itself.**  `d/dr E_r[Σ_{x∈K}⟨x,u⟩²] = β_c|J'(r)|·fluxA` is not
   proved here.  `RussoInf/SpatialExchange` and `RussoInf/SpatialDominated` prove the
   infinite-volume spatial Russo formula for the *truncated* moment conditionally; the
   remaining inputs there are the measurability in the parameter of the window fluxes, the
   finite expected cluster volume (sharpness), and the uniform total-pivotal-mass bound
   `2(Σ_{x∈A}|q x|)·D_r·E_r|K_o| ≤ B`.  Assembling these with `fluxA` above, plus the
   off-corner statement for the differentiated formula, is the next step.
2. **The four displayed remainder estimates** of (I.5.2) (`hR0`, `hR2`, `hR3`, `hR4` of
   `VolumeMoments/I58Remainder.lean`).  They need the two-cluster covariance gap
   (`Correlation/TwoClusterGap.longRange_twoCluster_gap_le`), the restoration Lemma I.2.1
   and the spatially weighted tree-graph inequality I.5.9 at the canonical countable model.
   The transport results here are *upstream* of those; they do not replace them.
3. **The `(DF)` half of the collapse** (the signed linear-moment cancellation). At this
   precursor stage it was not done. The later `I58Cancellation` module now performs that
   reflection-odd algebra at `M.cutLaw`, including integrability transfer and finite-ball
   sums with explicit finite-cluster and `D`-integrability hypotheses; see the successor
   document above. Its independent-product parity is separate, so no remaining covariance
   remainder is inferred from this comparison.
4. **Finiteness of the `(BC)` means.**  `lintegral_BC` is an `ℝ≥0∞` identity, and
   `integral_BC_sub_eq_zero` converts it into the real cancellation *given* the finiteness of
   the mean `E_r[|K_0| Σ_{y∈B_r} 1(y∉K_0) Σ_{z∈K_y}⟨z,u⟩²] < ∞`.  That finiteness is a
   genuine moment hypothesis (it follows from finite second spatial moments under the cutoff
   law, which are exactly what I.5.7/I.5.8 establish, so the two are mutually supporting and
   the ordering has to be chosen with care).  It is not discharged here.

## 4. Errata / source discrepancies preserved

* The source's "for all `r ≥ 1`" in (I.5.2) cannot be a statement about a continuous
  right-hand side at the attained radii: `|B_r|` and `Σ_{y∈B_r}⟨y,u⟩²` jump there.  The
  transport step proved here is radius-uniform, so the discrepancy is confined to the
  differentiated formula; it is recorded, not resolved.
* The source's "mass-transport principle" for the *second* step is a point reflection
  (`I58Reflect`); the label is harmless but the mechanism is symmetry, not conservation.
* A tempting strengthening is **false**: the Russo flux is *not* `E[|K_0| · (origin-rooted
  flux)]` (checked numerically on cycles with asymmetric displacement sets).  Only the
  per-`x` re-rooted forms (`fluxA`, `fluxB` as defined here) are correct.  Likewise the
  abstract finite-model transport hypothesis `hTI` of `I58Nonvacuity` is unsatisfiable and
  must not be reinstated.
