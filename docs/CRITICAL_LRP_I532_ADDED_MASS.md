# Added-mass coupling for Lemma I.5.32 — PARTIAL

## Production result

`LevyAnalysis/I532/AddedMass/Basic` develops the genuine independent shift
coupling on the actual `SourceModelData`: the first configuration has
`M.cutLaw r`, the insertion has the explicit shifted-edge law, and their union
has `M.criticalLaw`. The ghost event allows hits anywhere in the **added**
cluster `K(ω∪η) \ K(ω)`, including on its intersection with the cutoff cluster.
This is the correct event for (I.5.51), not the older ghost-avoidance event.

The file proves measurability and exact marginals; last-exit block factorization
using complementary edge blocks; and the no-avoidance bound
`Pρ(cluster = K) q_xy G`. It uses exact source-law union measure
`unionMeasure_eq_edgeMeasure`, rather than stochastic domination as a substitute
for a coupling.

## Capped and threshold bounds

The cap is taken shape by shape before summation. Conditional only on almost-
sure cutoff cluster finiteness, the file proves

- the exact finite-shape identity for `min(1, D * |K| * G)`;
- `P(added ghost) ≤ E[min(1, D |K| G)]`;
- at every natural threshold `n`, the ghost-section bound
  `(1 - (1-h)^n) P(|K(ω∪η)\K(ω)| ≥ n) ≤ E[min(1, D |K| G)]`;
- the corresponding real-threshold estimate, using `Nat.ceil` and the correct
  encard conversions, not a finite-window substitute.

The coordinator explicitly audited measurability/decomposition, both coupling
marginals, the per-shape exit estimate, capped integration, ghost-section bound,
and both natural and real tail inequalities. All reports are standard-only:
`propext`, `Classical.choice`, and `Quot.sound`.

## Remaining gap

This is the probability/coupling component, not a proof of uniform tightness.
Regular-variation and scale identifications, suitable choices of `D`, `G`, `n`
and ghost intensity, the uncut escape union assembly, total-mass tail budget,
and uniform-in-radius choices for `s₀`, `M`, `R₀` are still open. The added-mass
result also does not prove canonical excursion measure or any downstream
superprocess convergence. Since the key direction ended without a full assembled
submission, these are coordinator-reviewed helper integrations, not a FULL row
or a new accepted I.5.32 capstone.
