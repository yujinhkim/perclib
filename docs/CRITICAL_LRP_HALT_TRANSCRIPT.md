# Finite halted laws on the full transcript space

Until now, elementary halted entropy results used finite answer prefixes, while the source's
The stopped transcript belongs to `{0,1,∅}^ℕ`. `CriticalVolumeTail/Entropy/HaltTranscript`
constructs that full sequence-space law for a **fixed finite weighted edge box**.

## Padded law, probability and tail

`paddedSeq` sends a lawful finite halt path to its answer words followed by `∅`. It is measurable
and injective: the first `∅` marks the length of the halted path. `haltLaw` is the pushforward
of the accepted normalized halted law, expressed as a finite Dirac sum. `haltLaw_univ` proves
normalization at positive edge weights and positive intensity, and `haltLaw_range` proves that
the finite range of `paddedSeq` has mass one. No probability mass is assigned to nonhalting
sequences, and no nonhalting law is invented.

`haltLaw_atomSet` computes the measure of any image of a halt-path set. For `k ≤ N`,
`haltLaw_tail` identifies the full sequence-space measure of the discovered-volume tail with
exactly the accepted finite-box `evProb` of the root-cluster tail. Here `N` is the stopping
budget and `k` is independently the tail threshold.

`unrestricted_padded_mass` calculates that padding *all* answer prefixes at all depths up to
the finite edge count gives mass `#E + 1`, not one. The lawful halt-path selection is therefore
essential to this proof; it is not an incidental hypothesis in the finite box, where halting
is established by the exploration.

## Measure-theoretic KL and finite marginals

`Analysis/RelativeEntropy/FiniteDirac` proves the KL formula for two finite Dirac laws. Using
an explicit density, strict positivity of reference weights, and `klFun`, it identifies

$$D\!\left(\sum_i a_i\delta_i\;\middle\|\;\sum_i b_i\delta_i\right)
 =\operatorname{ofReal}\left(\sum_i a_i\log\frac{a_i}{b_i}\right),$$

when both probability mass sums are one. The companion
`diracSum_map_absolutelyContinuous` gives absolute continuity after a measurable pushforward.

Applied to lawful halt paths, `klDiv_haltFinite` recovers `ofReal (klHalt β₁ β₂)`. Data processing
then proves `klDiv_haltLaw_le`, the full-depth transcript bound by the same halted divergence.
`klDiv_haltLaw_le_of_marginal_budget` independently derives it from the `pathPrefix n` marginals,
absolute continuity, and the finite-dimensional budget using the general full-depth theorem in
`Analysis/RelativeEntropy/Density`. The orientation is always `D(P_{β₁} ‖ P_{β₂})`.

## Honest limits

The acceptance and documentation scope is a fixed finite box, countable future time, finite
support in that fixed box, and a full-depth KL **inequality**. Equality of this sequence-law KL
with the finite halted KL is not asserted. One-edge witnesses establish non-vacuity for every
`0 < β₁ ≤ β₂`; the equal-intensity zero bound is attained.

There is no theorem stitching the fixed finite-box `haltLaw` family into a projective limit
across different `#E` or vertex windows, and no identification of the ambient canonical window tail
with this finite-box transcript event. The separate
[generalized transcript construction](CRITICAL_LRP_INFINITE_TRANSCRIPT.md) does supply a full law at
infinite edge types from an explicit halting index and edge-read maps, with its cross-cap boundary
proved; it does not turn this finite family into a compatible family or specialize it to the
canonical law. A separate
[infinite/exterior window analysis](CRITICAL_LRP_WINDOW_BRIDGE.md) explains why induced
finite-box tail events are insufficient. Canonical `hEv`, `hChi`, `hwin`, infinite-volume
revealment, `SusceptibilityBound`, and the paper's critical tail remain open.
