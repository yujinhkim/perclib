# Direct mixed-ratio reduction: one global volume label

## Accepted PARTIAL method, not the full proof-gap fix

`smx9dmjtx/m2` was accepted at its explicitly partial direct-ratio scope and is
integrated at `Analysis/GyrationMoments/I57HydroMixed/{Direct,DirectAudit}.lean`.
The 13 new exports passed independent strict compilation and are standard-only.
The merged overall Hydro audit now has 56 declarations from all earlier accepted
fractions plus this packet.

This does **not** prove hSecond, hG or all of Lemma I.5.7. The ledger remains
**49 FULL / 21 PARTIAL / 5 NOT FORMALIZED**, with target 74 under the current
user instruction. The full parent build and import-closure includes **2,120
modules**. `smx9dmjtx` has ended with two accepted partial solutions: the
random-centre volume half and this direct off-diagonal reduction; neither is
claimed to be a complete proof-gap solution.

## Exact numerator and uncoupled coincidence control

The actual mixed numerator is
`H = E[|K| |K∩B_r| Σ_{x∈K}〈x,u〉²]` at `M.cutLaw`. The module proves the
exact Tonelli expansion with a **global** `y` for `K`, `z∈B_r`, and a global
weighted `x` carrying `〈x,u〉²`. It splits exactly into all-pairwise-distinct
indices and six coincidence families.

For the direct coalesced part,
`mixed_direct_diagonal_le` proves `Diag ≤ 3A + G + R`, where:
- A is the accepted one-ball three-point diagram;
- G is the global first directional moment, bounded by `4χ²F_u`;
- R is the weighted window-centre three-point diagram, bounded by
  `ofReal(C r²) * sqrt(8) χ sqrt(|B_r|χ)`.

The R bound applies the quadratic weight only at genuinely windowed centres,
and uses native three-point Gladkov plus two Cauchy–Schwarz bounds. It does not
call the name-only finite law or `E[K·|K∩B|] ≤ E|K|²` as a substitute spatial
gain. Every necessary finiteness statement is proved before real conversion.

The final normalized diagonal-toReal denominator is precisely
`r^(4α) max(F_u,r²χ)`. All three components vanish using real `hP`, `d=3α`,
and the stated direction comparison, with the accepted
`sqrt(|B_r|χ)/r^(4α) → 0` result and no unsupported median-rate claim.

## Exact remaining input (different from hSecond)

`mixedSpatialRatio_tendsto_zero_of_directDistinct` and its sharpness wrapper
prove the actual cutoff `mixedSpatialRatio` conditional on

$$\sum_{y\in V}\sum_{z\in B_r}\sum_{x\in V}
 \mathbf 1_{\{0,y,z,x\text{ pairwise distinct}\}}
 \langle x,u\rangle^2 P_r(0,y,z,x\text{ all connected})
 \Big/\left(r^{4α}\max(F_u,r²χ)\right)\longrightarrow 0.$$

**The `y` here ranges over all `V`, not just `B_r`** and the numerator is the
actual mixed H, not the second-window `E|K∩B_r|²S`. This is a new unresolved
quantitative input—not the earlier `hSecond`, and not a hidden weakening of the
source lemma. Direct tree/two-hub inspection has not closed it. The proof uses
real `hP`, with the sharpness wrapper preserving hsub/htop/Hydro and deriving
that input through actual Case-2 first-moment machinery. Its eventual bound
`r^dχD ≥ (κ/2)r^(4α)D` is correctly handled rather than silently replacing a
denominator by a constant multiple.

Until that off-diagonal limit is controlled, neither the original proof's D/E
pieces nor this alternate one-global-y complement closes the requested full
repair. Larger strict compilation/axiom reports must not be confused with
mathematical closure.

## Validation

Independent original strict build and 13 axiom reports:
`.scratch/ongoing-validation/i57-direct-ratio-review.log`.
Migrated strict build and merged 56-declaration audit:
`.scratch/ongoing-validation/i57-direct-integrated-focused.log`.
Full parent validation (2,120 modules):
`.scratch/ongoing-validation/i57-direct-parent-build.log`.
No push, PR, commit, generated-FULL claim or release action is implied by this
partial result.
