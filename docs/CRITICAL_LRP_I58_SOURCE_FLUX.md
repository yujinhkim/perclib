# Lemma I.5.8, direction C: the total-pivotal-flux bound at the actual source cut-off law

Swarm `smx6stqzi`, member `m2`, direction `d4` (direction C of the task).  Production tree
`.scratch/critical-lrp-orchestration` is read-only for this packet; only its landed modules are
imported.

| file | contents |
|---|---|
| `I58SourceFlux.lean` | **the packet**: 13 declarations at the actual source model, all machine-checked |
| `check2.sh` | the strict ordered validation command for `I58SourceFlux.lean` |
| `out/I58SourceFlux.olean` | artifact produced by `check2.sh` |
| `I58FluxBound.lean`, `check.sh` | **superseded** first attempt, stated at `edgeMeasure (cutoffPiFamily …)` with a retained `hprof`; kept only as a generic-`hprof` artifact.  It is *not* a source result: for the model profile `hprof` fails at the loops (`CutoffFluxMajorant.modelProfile_hprof_fails`).  Nothing below depends on it. |

## 1. The carrier, stated exactly

Everything in the packet is stated for an **arbitrary normalized `M : SourceModelData`**
(`Orchestration/Data/Defs.lean`: dimension `M.d`, exponent `M.α`, norm `M.S`, kernel `M.K` with its
`K_antitone`, `K_diff`, `K_eq_integral` and error-asymptotics fields) and the **actual source law**

* `M.cutLaw r = edgeMeasure (M.cutProb r)` — `Analysis/Cutoff/Deriv.cutLaw_eq_edgeMeasure`, `rfl`;
* `M.cutKernel r = cutRadialSym M.S M.K r = radialSym M.S (cutoffProfile M.K r)` — loop-safe:
  `M.cutKernel_mk r x y = if x = y then 0 else cutoffProfile M.K r (dist x y)`, so the diagonal
  carries `0` and the kernel vanishes on loops exactly as Definition I.1.5 requires;
* `M.cutEdgeDeriv r` — the source derivative weight of
  `Analysis/Cutoff/Deriv.hasDerivAt_cutProb_off`;
* `M.cornerRadii` — the attained radii set (`r ∉ M.cornerRadii` is the off-corner condition);
* `M.cutMoment p r = ∫⁻ clusterVol ω 0 ∂(M.cutLaw r)^p` — the source cutoff moment.

**No `hprof`-type hypothesis on all of `Sym2` appears anywhere.**  Monotonicity in the radius comes
from `M.cutProb_mono` (`Analysis/Cutoff/Continuity`, proved from `M.K_antitone` and the loop-safe
kernel), and the incident degree bound from `M.weight_incident_le`
(`Analysis/Cutoff/OffCorner/EdgeMajorant`), both loop-safe.

## 2. The declarations

### Generic (model-independent) lemmas

1. `I58Source.lintegral_clusterVol_ne_top_of_le` — `π ≤ κ` edgewise and `E_κ|K_o| < ∞` imply
   `E_π|K_o| < ∞` (`ℝ≥0∞`, no moment assumption).
2. `I58Source.ae_hasDerivAt_of_eq_add_integral` — the Lebesgue-differentiation step from an
   integral representation to an a.e. derivative.
3. `I58Source.abs_pivotalFlux_le` — per-edge pivotal bound: for bounded measurable
   cluster-determined `g`, `|pivotalFlux μ g e| ≤ 2m · μ{e touches K_o}`.
4. `I58Source.abs_infFluxOf_le_pivotalWeight` — `|Φ(r)| ≤ ∑'_e |c_e(r)|·2m·π_r(e touches K_o)`.
5. `I58Source.intervalIntegrable_infFluxOf` — hence `Φ` is interval integrable whenever the total
   pivotal weight is.

### The model's own pivotal-rate bound

6. `SourceModelData.exists_pivotalRate_bound` — from `M.exists_error`
   (`|K'(r)| = (1+δ r) r^{-(d+α+1)}`, `δ → 0`) there is `R ≥ 1` with

   ```
   ∀ r ∈ [R, R+1],  (β_c · (−K'(r))) · |B_r|  ≤  β_c · 2 · |B_{R+1}| .
   ```

   This is the scalar input `hDwin` of the flux bound, **derived from the model** (boundedness of
   `δ` on a ray, `r^{-(d+α+1)} ≤ 1` for `r ≥ 1`, and `B_r ⊆ B_{R+1}`), not assumed.

### `hvol` and the total-pivotal-mass bound

7. `SourceModelData.cutVolume_ne_top_of_rightBound` — `hvol` on a whole radius window from the
   **single** finite-moment input `M.cutMoment 1 c ≠ ⊤` at a right bound `c ≥ r`.
8. `SourceModelData.totalPivotalFlux_le` — the paper's uniform total-pivotal-mass bound

   ```
   2 (∑_{x∈A}|q x|) · Dc · E_r|K_0|  ≤  2 (∑_{x∈A}|q x|) · Dc · E_c|K_0|   for all r ∈ I,
   ```

   exactly the `hmass` input of `RussoInf/SpatialDominated` (whose docstring states it is not
   derived from the model), from `M.cutMoment 1 c ≠ ⊤`.
9. `SourceModelData.exists_totalPivotalFlux_le` — the same with the model's own constant
   `Dc = β_c·2·|B_{R+1}|` and `c = R+1`, from `exists_pivotalRate_bound`.

### The spatial Russo formula at `M.cutLaw`

10. `SourceModelData.hasDerivAt_integral_sMomentTrunc_of_topMoment` — pointwise formula

    ```
    HasDerivAt (fun r => E_{M.cutLaw r}[∑_{x ∈ K_0 ∩ A} ⟨x,u⟩²])  Φ(r₀)  r₀,
       Φ(r) = ∑'_e M.cutEdgeDeriv r e · pivot_{M.cutLaw r}(sMomentTrunc q 0 A) e,
    ```

    with `hvol`, the flux domination `hdom` and `hmass` **discharged**.
11. `SourceModelData.intervalIntegral_infFlux_sMomentTrunc_of_topMoment` — the **radius-uniform**
    integrated identity `∫_{[a,b]} Φ = E_{b}[S_A] − E_{a}[S_A]`, with no continuity of `Φ` at any
    radius and no `hunif`.
12. `SourceModelData.ae_hasDerivAt_infFlux_sMomentTrunc_of_topMoment` — the a.e. radius derivative.
13. `SourceModelData.exists_ae_hasDerivAt_infFlux_sMomentTrunc` — the same with `hDc`/`hDwin`
    discharged by the model's own `exists_pivotalRate_bound`, and the interval integrability of `Φ`
    discharged by declaration 5.

## 3. Non-vacuity, stated concretely

Take `R` from declaration 6, any open corner-free window `I ⊆ (R, R+1)` (corner-free is possible
because `M.cornerRadii` is the set of attained radii, a countable set of reals, and one may take
`I` inside a component of its complement intersected with `(R, R+1)`), and `c = R+1 ∉ I`.  Then
`hIc`, `hIpos` hold, `hIcorner` holds by construction, and the only model-level input is
`M.cutMoment 1 (R+1) ≠ ⊤`, i.e. finiteness of the expected cluster volume at one radius — the
paper's sharpness input, in the source interface in which
`SourceModelData.cutMoment_ne_top_of_subcritical_first` derives it from `SubcriticalFiniteMean`
for every order `p ≤ 4` and every positive radius.  No hypothesis of the packet is a target
conclusion, and none is false for the model.

## 4. What remains, exactly

**Update:** `I58RadiusInputs` closes items 1 and 2 below, and
`I58Untruncated` supplies item 3 with an explicit finite right-endpoint full
spatial moment at a dominating law, plus the still-needed ordinary first
cutoff moment (see `CRITICAL_LRP_I58_UNTRUNCATED.md`). These conditions are not
proved from ordinary cluster volume. The descriptions below are retained as
the original dependency ledger. The four remainder estimates and final
assembly remain open; no FULL promotion follows.

1. `hmeasK` — measurability **in the radius** of the window fluxes
   `r ↦ ∑_{e ∈ S_k} M.cutEdgeDeriv r e · pivot_{M.cutLaw r}(cutFun (S_k) (sMomentTrunc q 0 A)) e`.
   The coefficient `r ↦ M.cutEdgeDeriv r e` is measurable in `r`, and the touching-set probability
   `r ↦ (M.cutLaw r).real {e ∈ touchSet · 0}` is monotone in `r` (hence measurable) by
   `M.cutProb_mono`; the open part is measurability in `r` of the parametrised pivot integrals
   `r ↦ ∫ (g∘flip_e − g) d(M.cutLaw r)` (the mark/parameter Fubini argument is not carried out).
2. Interval integrability of the total pivotal weight `pivotalWeightOf 0 (∑|q|) M.cutProb
   M.cutEdgeDeriv` on `[a,b]`; with `hmass` (a uniform bound) this reduces to the same measurability
   question.
3. The untruncated step `A ↑ M.V`: for the quadratic weight the full spatial moment is an infinite
   moment, not a `Finset` limit.
4. The four displayed remainder estimates `hR0`, `hR2`, `hR3`, `hR4` of (I.5.2), the `T3`/`T4`
   assembly, and the constant-`1` restoration form of the two-cluster covariance gap
   (`Correlation/HgapClusterWeights`: constant `2` unconditionally, constant `1` under the
   restoration inequality).
5. `HD+` inputs beyond the single finite moment used here.

## 5. Validation

```sh
sh check2.sh
```

runs, from this directory,

```sh
LEAN_PATH="<production>/.lake/build/lib/lean:$LEAN_PATH" \
lean -DwarningAsError=true -DautoImplicit=false -Dweak.linter.mathlibStandardSet=true \
  -o out/I58SourceFlux.olean I58SourceFlux.lean
```

Lean 4.35.0.  Exit status `0`; `sorryAx` occurrences `0`; `#print axioms` on all thirteen exported
declarations returns exactly `[propext, Classical.choice, Quot.sound]`.  No `sorry`, `admit`,
`native_decide` or custom axiom, and no target conclusion is introduced as a hypothesis.
