# Lemma I.5.32 — conditional uniform tightness assembly

The coordinator reviewed the imported cutoff comparison, exact independent-shift
coupling, source-norm scaling, positive-ζ threshold conversion and three-part
uniform budget, then independently reran the focused strict build. All eight
exports have standard-only axiom reports. This is accepted conditional FULL
source assembly, not production of the added-tail, gyration/scale or uncut-tail
inputs on a canonical model.

## Outcome and ledger recommendation

**Recommend FULL at the explicit conditional source-assembly scope of
`lemma_I_5_32_conditional`, subject to coordinator source review and integration.**
This is not an unconditional canonical-model theorem and does not construct an
excursion measure, a superprocess, or any subsequent internal `R`-limit.

The capstone proves, for every `ε,δ>0`, one common positive `s₀`, mass
multiplier `M`, and radius `R₀`, such that for every `R≥R₀` and `s≥s₀` the
literal normalized joint escape/total-mass probabilities satisfy
`cutoff / η(R) ≤ uncut / η(R)` and `uncut / η(R) ≤ δ`. The cutoff law is
`M.cutLaw (σInv (s*R))`, while the fixed spatial escape radius is `s₀*R`.
Thus this is the actual weighted two-parameter statement, not probability
tightness alone or an eventual capped-tail statement.

Production reviewed read-only: `.scratch/critical-lrp-orchestration`, base
`02feb43807cc159ad3ae2fb37bae8b8dfab7a480`, including the current uncommitted
integrations described by source digest
`1a04e1aaac60fcdd13a6896c1bcfb2dd119c05f84392c9d08981ae48c4117261`.
Lean is 4.35.0. No production or sibling file was modified.

## Files

* `PercLib/CriticalLRP/LevyAnalysis/I532/Conditional.lean`: all statements and
  proofs, with an axiom print for every export.
* `build.sh`: the exact focused strict-check command and own-tree artifact
  paths.
* `strict-Conditional.log`: successful compiler and axiom-audit output.
* `lean-version.log`: pinned compiler identification.
* `source-scan.log`: no `sorry`, `admit`, `native_decide`, custom `axiom`, or
  `opaque` tokens.

The file imports production `I532/TightnessAssembly`, hence also the actual
independent-shift `AddedMass` coupling, `EscapeMoment`, and the existing union
assembly. It adds no definitions.

## Source fidelity and normalization

The PDF, p.93, defines
`μ_R = ζ(R)⁻¹ ∑_{x∈K} δ_{x/R}` and asks for escape mass at threshold `ε` and
total mass at threshold `M`, both normalized by `η(R)⁻¹`. The capstone states
these events directly as

```lean
ENNReal.ofReal ε ≤ (ENNReal.ofReal (ζ R))⁻¹ * clusterVolIn ...
ENNReal.ofReal mass ≤ (ENNReal.ofReal (ζ R))⁻¹ * clusterVol ...
```

The new `ofReal_le_inv_ofReal_mul_iff` proves that these are exactly the
cardinality thresholds `ε*ζ(R)` and `M*ζ(R)` for positive `ζ(R)`, including
infinite cluster mass. No `toReal ⊤ = 0` simplification is used.
`sourceRadius_inv_smul` and `scaled_sourceRadius_escape_iff` prove the actual
source-norm identity `ρ(x/R)=ρ(x)/R` and identify `{x | s₀ ≤ ρ(x/R)}` with the
compiled lattice window `{x | s₀R ≤ ρ(x)}`. The source radius is genuinely
`s₀R`, not an unscaled finite-window proxy.

The printed proof of (I.5.52) mixes `r` with `R` and `s` with `s₀`. The packet
uses the main statement's dimensionally consistent `R` throughout and the
fixed spatial multiplier `s₀` in both the escape ball and the `C/s₀²` error.
This changes no coefficient or exponent in the lemma itself.

## New compiled mathematics

1. `pairMeasure_uncut_escape_le` splits uncut outside mass into cutoff outside
   mass and total added mass at half thresholds.
2. `source_critical_escape_le` transports that inclusion through the exact
   independent-shift coupling: the first marginal is the cutoff law and the
   union marginal is the uncut critical law.
3. `source_critical_bad_div_le_three` adds the direct uncut total-mass tail and
   distributes division by `η`: the uncut joint bad event is bounded by cutoff
   escape + coupled added escape + uncut total mass, all after `η` division.
4. The two spatial-normalization lemmas above identify the source event and
   positive-scale mass normalization.
5. `div_sq_le_third_of_large` makes the gyration term at most `δ/3` when
   `t≥max 1 (3C/δ)`.
6. `lemma_I_5_32_conditional` chooses
   `s₀=max tG (max tA (max 1 (3C/δ)))` and
   `R₀=max RG (max RA RV)`, splits the escape threshold at `ε/2`, allocates
   exactly `δ/3` to each of the three terms, and appends the already proved
   increasing-event cutoff-to-uncut comparison for every `s≥s₀`.

There is no infinite-volume Russo formula, generic moment shortcut, arbitrary
stochastic-domination substitute, or assumed final cluster limit in this
argument.

## Every remaining input (explicit capstone premises)

The named hypotheses are visible in the theorem type; none concerns the joint
bad event or is equivalent to the target theorem.

* **Scale positivity (`hσInv`, `hζ`, `hη`).** On positive arguments,
  `σInv(tR)`, `ζ(R)`, and `η(R)` are positive. These are technical source-scale
  prerequisites, not existence of a canonical model.
* **Added-mass coupling estimate (`hI551`, display I.5.51).** For every
  `a,q>0`, there are positive `t₀,R₀` such that, uniformly for `t≥t₀` and
  `R≥R₀`, the exact cutoff/shift product law's added-cluster tail
  `Added_{t,R}(aζ(R))`, divided by `η(R)`, is at most `q`. This is only the
  added cluster, not the cutoff or uncut joint event. Producing it still needs
  the real-scale capped-moment asymptotics, ghost restoration and uniform
  scale comparisons upstream; those tasks are not claimed complete here.
* **Raw gyration/scale estimate (`hI552`, display I.5.52).** For every `a>0`,
  there are positive `C,t₀,R₀` such that uniformly for `t≥t₀` and `R≥R₀`,

  ```text
  (gyrationMoment M (σInv(tR)) /
      (ofReal(aζ(R)) * ofReal((tR/srcUpperConst M.S)^2))) / ofReal(η(R))
    ≤ ofReal(C/t²).
  ```

  This is a moment/scale ratio, not a cutoff escape-probability assumption.
  The compiled `EscapeMoment` theorem turns it into the escape estimate.
  Deriving this ratio from regular variation and the source first/second
  spatial moments remains an upstream input.
* **Uncut total-volume tail (`hI34`, Remark I.3.4).** For every `q>0`, there
  are positive `mass,R₀` such that for all `R≥R₀`,
  `P_c(|K|≥massζ(R))/η(R)≤q`. This is precisely the one-dimensional mass-tail
  predecessor cited in the final sentence of the source proof. Its canonical
  production is not asserted here.

Thus the remaining work is exactly to instantiate these predecessor estimates
at the source scales, not to redo the conditional union/budget assembly.

## Focused validation

Executed `./build.sh` successfully (exit status 0). No package-wide build was
run. The successful log is:

```text
'PercLib.CriticalLRP.Orchestration.I532.Assembly.pairMeasure_uncut_escape_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PercLib.CriticalLRP.Orchestration.I532.Assembly.source_critical_escape_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PercLib.CriticalLRP.Orchestration.I532.Assembly.source_critical_bad_div_le_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PercLib.CriticalLRP.Orchestration.I532.Assembly.sourceRadius_inv_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PercLib.CriticalLRP.Orchestration.I532.Assembly.scaled_sourceRadius_escape_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PercLib.CriticalLRP.Orchestration.I532.Assembly.ofReal_le_inv_ofReal_mul_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PercLib.CriticalLRP.Orchestration.I532.Assembly.div_sq_le_third_of_large' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PercLib.CriticalLRP.Orchestration.I532.Assembly.lemma_I_5_32_conditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

All exports have exactly the standard foundational axioms. The separate source
scan passed. Full parent validation remains for the coordinator after
integration.
