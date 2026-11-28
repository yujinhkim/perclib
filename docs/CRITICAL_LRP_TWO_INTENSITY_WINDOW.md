# Greedy plans and finite-window two-intensity comparisons

Two modules complete the next finite layer of the tail comparison.

## Greedy exploration as a fresh query plan

`CriticalVolumeTail/Entropy/GreedyPlan` constructs the plan replaying `LRP.Reveal.step` from the
answer path. It proves freshness to the finite edge count, agreement with the exploration state,
nonrepetition on a configuration path, and disjointness of the active answer-path cylinders.
The principal identity computes `LRP.Reveal.Rev` as a sum of actual `confWeight` masses of those
cylinders, rather than asserting equality with `LRP.rev` by notation. It also computes the event
`{|K| ≥ n}` at the stopping answer path and gives a one-edge example.

The plan continues with fresh padding queries after exploration stops. Consequently its original
relation is `Rev ≤ rev`, with `rev_eq_Rev_add_padding` identifying the exact difference. The
subsequent `Entropy/HaltChain` module proves the finite halted-transcript chain rule without this
padding, and `Entropy/HaltedTail` identifies the normalized halted law, its exact cluster tails,
and its truncated expectation. Neither result constructs an infinite sequence law;
`klPath_le_rev_add_padding` still does not by itself supply that projective construction.
The later `Entropy/HaltTranscript` constructs a normalized full sequence-space law at each
fixed finite edge type, and uses `Analysis/RelativeEntropy/FiniteDirac` for the full-depth KL
bound and finite-prefix computations. This is not yet compatibility across windows. See
[the halted-transcript note](CRITICAL_LRP_HALT_TRANSCRIPT.md).

## Finite box and canonical window interfaces

`CriticalVolumeTail/TwoIntensityWindow` uses the actual homogeneous exploration bound and finite
layer cake to prove `LRP.Reveal.finiteBox_comparison`: on a finite weighted graph, given an
event-level generalised Pinsker inequality `hDM` and transcript entropy budget `hKL`,

$$P_{\beta_2}(|K_0|\ge n)\le
 \left(\frac2n+\frac{4A}{\beta_1}(\beta_2-\beta_1)^2\right)E_{\beta_1}|K_0|.$$

`hDM` and `hKL` remain explicit source inputs, not silently derived conclusions. The two-vertex,
one-edge example discharges them for every $0<\beta_1\le\beta_2$, including strict inequalities,
so the interface has a genuine nontrivial instance.

`CriticalVolumeTail/MonotoneFiniteBox` subsequently replaces `weightAt = A` by `weightAt ≤ A`.
Its final `finiteBox_comparison_halted_le(_sharp)` discharges all finite-box transcript and entropy
inputs; the extended `windowBox` interfaces then carry only `hHom`, `hEv`, `hChi`, and a default
edge. The latter two identities relate the *ambient* window event and integral to the finite box;
exterior-edge accounting is not automatic. See
[the monotone finite-box note](CRITICAL_LRP_MONOTONE_FINITE_BOX.md).

`Window/CylinderLaw` and `Window/ClusterLink` later supply exact finite-edge restricted-law and
conditional cluster identities, while `Window/Bridge` proves the expectation-side domination,
the opposite tail-event inclusion, and a positive-mass exterior witness. These results clarify
why induced boxes do not discharge the ambient `hEv`/`hChi` identities. See
[the window-bridge note](CRITICAL_LRP_WINDOW_BRIDGE.md).

At the canonical infinite model, `twoIntensityTailComparisonENN_of_window` transfers an explicitly
assumed finite-window comparison through the accepted continuity-from-below and monotone-convergence
identities to `TwoIntensityTailComparisonENN`. The real-valued counterpart
`TwoIntensityTailComparisonFinite` includes the necessary `lawSusceptibility β₁ ≠ ⊤` premise.

The following are not proved:

* a compatible projective family of halted laws across windows, or an infinite-edge version;
* identification of an ambient canonical vertex window with a finite edge-box model
  (`hwin`, or the explicit `hEv`/`hChi` identities), including exterior edges;
* `TwoIntensityTailComparison` for the canonical model, `SusceptibilityBound`, or the critical
  $n^{-1/2}$ cluster-volume tail.

The extended predicate retains infinite right-hand sides honestly. By contrast, the older real
predicate's `.toReal` form may vanish at infinite susceptibility; this is why its intended use is
restricted by a finite-susceptibility input such as `SusceptibilityBound`.
