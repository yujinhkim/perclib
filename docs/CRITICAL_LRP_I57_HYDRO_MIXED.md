# Lemma I.5.7, Hydro mixed remainder: partial four-point component

## Integration review and status

`smx7yr2o8/m2` was accepted only at its explicitly partial scope after independent
source review, strict focused compilation and its 24-capstone axiom audit.
Production now contains
`Analysis/GyrationMoments/I57HydroMixed/{Base,Holder,Window,Spatial,Asymptotic,WindowLimit,Mixed,Conditional,Audit}.lean`
and `.../FourPoint/{Defs,Main,Spatial}.lean`. All 12 are registered in
`PercLib/CriticalLRP.lean`. The migration added the production-required audit
module docstring. All axiom reports use only the three standard foundational
axioms. No FULL row, no completed Hydro case, and no logarithmic rate is claimed.
The ledger stays **43 FULL / 27 PARTIAL / 5 NOT FORMALIZED**, with 27 targets
remaining toward 70.

The internal `I57CaseFour` namespace is historical. These results are about
`d = 3α` plus Hydrodynamics, not `Case2HD` or `Case3HD`. The source's local
I.5.7 Case-2 label and later Case-4 reference are kept distinct.

## Proved mathematical inputs

For the genuine `M.cutLaw r`, `Mixed.lean` proves:

* exact ENNReal Cauchy–Schwarz splitting of the actual mixed numerator into
  `E(|K|²Σ〈x,u〉²)` and `B = E(|K∩B_r|²Σ〈x,u〉²)`;
* exact finite-window Tonelli expansion of `B` as weighted four-point joint
  connection probabilities;
* for distinct `0,y,z,x`, the actual four-point probability at most
  `√54 √N`, where `N` is the explicit corrected nine-term rooted majorant;
* for the three rooted families which lose the weighted point `x`, a uniform
  estimate with `D = max(F_u,Cr²χ)` after using all three spatial centres
  `0,y,z` in `B_r`, and their summed external factor divided by `r^(4α)` tending
  to zero in `d = 3α` with Hydro and the normalized first-moment limit.

The root theorem is the genuine applied higher-Gladkov transport, not the false
printed two-alternative I.5.10. Weighted spatial-arm statements use only centres
proved to lie in the ball; coincident tuples are not silently added.

`Conditional.lean` proves the literal
`I57Case1Mixed.Orchestration.SourceModelData.mixedSpatialRatio M u → 0`
from `hP`, `d=3α`, `Hydro M`, and the sole named remaining condition

$$B(r).toReal \big/\left(r^{4α}\max\{F_u(r).toReal,r^2χ(r).toReal\}\right)
 \longrightarrow 0.$$

The sharpness wrapper obtains `hP` from real `PropositionI42Source.caseTwo`
under hsub and htop. This is a reduction, not proof of the displayed second-window
condition. The Cauchy cancellation uses the correct maximum, real finiteness,
`d = 3α`, and finite real conversions.

## Remaining obstruction

Six rooted split families retain an unrestricted weighted vertex in one
perched triple, so those summands still cannot use the ball-centre spatial-arm
lemma. **The coincident vertices are now completed** by the independently
accepted and integrated `Diagonal.lean` packet in this directory; see
`CRITICAL_LRP_I57_HYDRO_DIAGONAL.md`. Its `secondWindow_tendsto_zero_of_distinct`
leaves exactly the all-pairwise-distinct input. Hence the actual second-window
limit, unconditional `hG`/ODE instantiation and error rates remain open, but
only the distinct off-diagonal families are now outstanding within this
decomposition. The other member `smx7zngud/m1` is still active on that input.

The merged `Audit.lean` now retains the original 24 axiom reports and the 12
new diagonal reports (36 total), all standard-only.

## Validation

Production base: `02feb43807cc159ad3ae2fb37bae8b8dfab7a480`, Lean 4.35.0.
Independent original staged compile and audit:
`.scratch/ongoing-validation/i57-hydro-mixed-review.log`.
Migrated strict focused compilation and standard-only audit:
`.scratch/ongoing-validation/i57-hydro-mixed-integrated-focused.log`.
The first migrated focused attempt had the member's import names and needed the
production module docstring on `Audit.lean`; that formatting repair was checked.
The subsequent `lake build --wfail PercLib` and import-closure script passed
with **2,102 modules**, recorded in
`.scratch/ongoing-validation/i57-hydro-mixed-parent-build.log`.
No production-wide final mirror, axiom dump, dashboard or release check is
claimed.
