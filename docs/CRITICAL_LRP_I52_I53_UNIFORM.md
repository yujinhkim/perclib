# I.5.2 and I.5.3: conditional source assemblies (m5)

## Recommendation

**Recommend conditional corrected FULL for I.5.2 and conditional FULL for I.5.3.**
This is not an unconditional canonical-model instantiation. The only source-level
probabilistic gaps left as premises are the already documented directional lower
comparison and distinct second-window limits, with the regime restrictions stated
below. The first-moment asymptotic is derived from production I.4.2 producers; it
is not a new assumption on either capstone.

## Files

- `M5/I52Uniform/Directional.lean`: I.4.2 handoff, corrected a.e. I.5.7 interfaces,
  all directional regimes and nonzero-direction regular variation.
- `M5/I52Uniform/Main.lean`: actual normalized covariance convergence, positivity,
  unit trace, zero-direction statements, and squared/root gyration conclusions.
- `M5/I53Uniform/Basic.lean`: critical and subdominant vanishing-error a.e. ODE
  consequences, finite-sum regular variation.
- `M5/I53Uniform/Main.lean`: radial spatial package and Proposition I.5.3.
- `M5/Audit.lean`: 25 `#print axioms` checks.
- `build.sh`: serialized strict focused rebuild.
- `I52I53/full-build-console.log`: exact successful build and axiom-audit output.

For integration, place the I52Uniform/I53Uniform directories under
`PercLib/CriticalLRP/Analysis/GyrationMoments/` and change the three internal
`M5.*` imports to the corresponding production module paths. The submitted build
uses the unique top-level `M5` module root so production and packet imports cannot
resolve to the wrong copy.

## I.5.2: statement and source fidelity

### Exported source-facing results

In namespace `PercLib.CriticalLRP.I52Uniform.SourceModelData`:

- `directional_regularlyVarying_of_HDplus`: for each fixed **nonzero** `u`,
  the real second directional moment has RV index
  `max (2*α) (2+α)`, for every HD+ alternative.
- `uniform_lt_covariance_and_xi`: the `α < 2` source-ball covariance, actual
  squared-gyration limit, and both RV conclusions.
- `uniform_two_covariance_and_xi_of_HDplus`: the `α = 2` logarithmic version.
- `uniform_gt_covariance_and_xi_of_HDplus`: positive directional coefficients,
  a polarized actual covariance limit, positive definiteness, unit trace, the
  radial coefficient, and both RV conclusions.
- `uniform_zero_direction_asymptotics`: every relevant displayed ratio is
  identically zero. The identically zero function is **not** declared regularly
  varying. Constants and witnesses are chosen separately for each direction; no
  uniform-direction asymptotic is asserted.

The unscaled directional normalizations are also proved:

- for `α < 2`, with `Q(u) = ∫_B〈y,u〉²dy`,
  `F_u/r^(2+α) → (α²/β_c)Q(u)/(2-α)` and
  `F_u/(r²χ) → αQ(u)/(2-α)`;
- for `α = 2`, `F_u/(r⁴ log r) → (4/β_c)Q(u)` and
  `F_u/(r²(log r)χ) → 2Q(u)`;
- for `α > 2`, a positive `A(u)` is produced with
  `F_u/r^(2α) → A(u)` and `F_u/(r^αχ) → A(u)β_c/α`.

Summing coordinate moments gives `B > 0` and
`ξ₂²/r^α → Bβ_c/α` in the last case. The printed `ξ₂² ~ A r^(2α)` is
inconsistent with the same proposition's `ξ₂ ~ √A r^(α/2)` and with the first
moment. It is therefore **not** revived: the proved correction is the `r^α`
normalization above. The short and critical covariance limits are
`normalizedSourceBallMatrix`, positive definite with trace one. In the long case,
the matrix comes from the actual directional quadratic limits and polarization,
not from an arbitrary matrix existential.

### Exact remaining premises for I.5.2

All capstones retain the existing named `SubcriticalFiniteMean` and
`uncutMean β_c = ⊤` phase inputs. In addition:

1. `DirectionalGyrationLower` is quantified over nonzero directions but required
   only as an implication from `Case2HD ∨ Case3HD`. This is the static eventual
   comparison `c * gyration ≤ F_u` used in the accepted I.5.13/I.5.7 assembly.
2. `DistinctSecondWindowLimit` is required only in the `α < 2` theorem and only
   under the exact marginal-Hydro implication `d = 3α < 6` with `Hydro`.
   It is not replaced by a diagonal or global-volume condition.

For `α ≥ 2`, the fourth HD+ alternative is impossible (`d=3α<6` contradicts
`3α≥6`), so no distinct-window premise is hidden there. The relevant capstones
use HD and its log-error I.5.7 interface. The Hypo `α < 2` branch uses the
vanishing-error interface; it does not invent logarithmic integrability.

Every generic ODE input has one positive tail, compact absolute continuity,
a genuine derivative almost everywhere, and an everywhere-defined measurable
representative. No differentiability claim at every attained cutoff corner is
made. The critical and long cases on HD use `IsLogErrorFunction`; the Hydro
branch retains only the error property actually supplied there.

## I.5.3: statement and source fidelity

### Exported results

`I53Uniform.SourceModelData.gyration_spatial_package_of_basisDistinct` proves,
at `d = 3α`, `2 ≤ α`, and Hydro, that the actual radial numerator `G` satisfies

- `RegularlyVaryingAtTop G (2*α)`;
- `G(r) / r^(α+2) → ∞`.

`I53Uniform.SourceModelData.propositionI53_of_basisDistinct` feeds these to the
existing I.4.2 bridge and concludes at the literal source scope `d = 3α ≥ 6`
with Hydro:

- `sqrt (xi2sq)` is RV of index `α/2`;
- `sqrt (xi2sq) / r → ∞`.

No stronger I.5.2 constant is claimed in this marginal-Hydro setting.

### Exact remaining premise for I.5.3

In addition to hsub/htop, `d = 3α ≥ 6`, and Hydro, the capstone takes

```
∀ i : Fin M.d,
  I54Boundary.DistinctSecondWindowLimit M (Pi.single i (1 : ℝ))
```

at the **actual I.5.3 dimension range** `d = 3α ≥ 6`, not merely `d < 6`.
These are precisely the genuine coordinate-basis second-window inputs needed by
the existing `exists_boundary_exact_error_interface`, whose formal statement
already permits arbitrary `d = 3α`; the source proof says its Case-4 argument
extends to I.5.3 without modification. Basis inputs suffice because the target
is radial: finite sums of positive common-index RV functions remain RV, and one
positive coordinate supplies divergence. There is no HD(2)/(3) two-point input
and no directional-lower premise in this theorem.

The analytical assembly preserves the weaker error convention. For `α > 2` it
uses the existing subdominant-driver a.e. theorem. At `α = 2`,
`critical_driver_properties_ae` proves RV and driver negligibility using only
`Measurable δ` and `δ → 0`, compact AC and a.e. derivatives. **No logarithmic
integrability is added.** The subsequent finite-sum proof uses positive weights
bounded by one and does not assume a common slowly varying limit.

## Verification

Run `./build.sh` from this directory. The completed run exited **0** on Lean
4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`). It invokes, from the current
production Lake environment for each source, the required flags

```
-DwarningAsError=true -DautoImplicit=false -Dweak.linter.mathlibStandardSet=true
```

with the packet's own `-R`, import-matched `.olean` outputs, and no package-wide
build. All four source logs are empty successful compilations. The final audit
contains 25 declarations and every one reports exactly
`[propext, Classical.choice, Quot.sound]`; see
`I52I53/full-build-console.log`. A source scan found no `sorry`, `admit`, custom
`axiom`, `native_decide`, `cutoffPiFamily`, or input-wrapper declaration.
No production file, pin, workflow, integration, ledger, or sibling packet was
modified. Coordinator integration and serialized parent validation remain to be
done.
