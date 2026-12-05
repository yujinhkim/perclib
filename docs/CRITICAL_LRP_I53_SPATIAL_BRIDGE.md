# I.5.3: critical-dimensional gyration bridge

## Source statement and proof dependency

Hutchcroft I, Proposition I.5.3 states that if `d = 3α ≥ 6` and `(Hydro)`
holds, then `ξ₂` is regularly varying of index `α/2` and `ξ₂(r)/r → ∞`.
The source proof (`paper-tex.txt`, statement around lines 1570–1575 and proof
around 1892–1898) has two distinct stages:

1. Case 4 of Lemma I.5.7, followed by Lemma I.5.5, gives for
   `F(r) = E_{β_c,r}[Σ_{x∈K} ‖x‖²]`:
   `F ∈ RV_{2α}` and `r^(α+2) = o(F(r))`.
2. Proposition I.4.2 converts these into the two claims for
   `ξ₂² = F/χ`.

The second item is what is newly formalized here. The first item is not
silently replaced by Theorem I.1.15 or by volume moments.

## Formal results

File: `PercLib/CriticalLRP/Analysis/GyrationMoments/I53/Basic.lean`.

* `spatialMoment_package_of_gyration_asymptotic` proves, directly from the
  normalized I.5.7 ODE shape with driver `c*Q*r^(2+α)`, and for **all**
  `2 ≤ α`, that `F ∈ RV_{2α}` and `F(r)/r^(α+2) → ∞`.
  This includes the endpoint `α = 2, d = 6`. The existing convenience theorem
  `tendsto_driver_div_of_two_lt` assumes `2 < α`; this proof instead uses the
  underlying formal `lemma_I_5_5`, whose hypothesis is `2+α ≤ 2α`.
* `propositionI53_of_spatialMoment` takes the two exact spatial consequences
  above on the actual `M2.gyrationMoment`, together with `hsub`, `htop`, `hd`,
  `h6`, and `hH`. It proves regular variation of index `α/2` and divergence of
  the literal production radius `sqrt (M2.xi2sq M r).toReal`.

The second proof uses the actual producer
`PropositionI42Source.caseTwo M hsub htop hd hH`, obtaining
`χ(r) / ((α/β_c) r^α) → 1`, and the accepted first-moment RV adapter in
`Analysis/CriticalDimension/RVFacts`. It then uses the exact identity

```
ξ₂²/r² = (F/r^(α+2)) * (r^α/χ).
```

No two-point upper bound, `I.5.7` assumption, Case-4 volume-moment
asymptotic, finite-window substitute, or target gyration conclusion is used as
a hypothesis. `hfin` is not needed: this argument does not invoke the uncut
volume-tail theorem. No `hT3` or `hgap` is used.

## Precise remaining gap to an unconditional I.5.3

The new declarations are a **PARTIAL bridge**, not a FULL promotion. What is
still needed is the percolation input for Case 4 of Lemma I.5.7 and its
assembly into the two spatial conclusions.

The current production Hydro ODE producer
`I57HydroVolume.SourceModelData.exists_hydro_normalized_secondDisplacementMoment_ode`
makes a key unresolved input explicit:

```
Tendsto (I57Case1Mixed.Orchestration.SourceModelData.mixedSpatialRatio M u)
  atTop (𝓝 0)
```

for every required nonzero direction. The first volume-window ratio is already
proved by `i57FirstVolumeWindowError_tendsto_zero_of_sharpness`; the remaining
mixed-window/diagram input cannot be inferred from I.1.15's volume moments.
After supplying that input, one must assemble the directional AE/AC ODEs into
the radial positivity, differentiability, and normalized-asymptotic interface
used by `spatialMoment_package_of_gyration_asymptotic`. The latter analytic
packaging is standard but is not claimed here.

I.1.15 controls only the denominator `χ`; it does not supply either spatial
hypothesis on `F`. This is the exact dependency identified by the source
proof, not an assertion that the mixed ratio is logically independent of every
possible alternative proof.

## Validation

`./validate.sh` runs, from the production root and with the private `-R` root:

```bash
lake env lean -j 1 -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true -R "$OWN" \
  -o "$OUT.olean" -i "$OUT.ilean" "$SRC"
```

The check passes. Import-matched output is under
`build/PercLib/CriticalLRP/Analysis/GyrationMoments/I53/`, and the log is
`logs/Basic.strict.log`. The audited `#print axioms` output on the production
Lean 4.35.0 toolchain is standard-only:

```
spatialMoment_package_of_gyration_asymptotic: [propext, Classical.choice, Quot.sound]
propositionI53_of_spatialMoment: [propext, Classical.choice, Quot.sound]
```
