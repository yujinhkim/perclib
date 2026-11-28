# Greedy plans and finite-window two-intensity comparisons

Two modules complete the next finite layer of the tail comparison.

## Greedy exploration as a fresh query plan

`CriticalVolumeTail/Entropy/GreedyPlan` constructs the plan replaying `LRP.Reveal.step` from the
answer path. It proves freshness to the finite edge count, agreement with the exploration state,
nonrepetition on a configuration path, and disjointness of the active answer-path cylinders.
The principal identity computes `LRP.Reveal.Rev` as a sum of actual `confWeight` masses of those
cylinders, rather than asserting equality with `LRP.rev` by notation. It also computes the event
`{|K| ≥ n}` at the stopping answer path and gives a one-edge example.

The plan continues with fresh padding queries after exploration stops. Consequently the proved
relation is `Rev ≤ rev`, with `rev_eq_Rev_add_padding` identifying the exact difference. The
variable-length `{0,1,∅}` halted-transcript chain rule needed to remove this padding is still open;
`klPath_le_rev_add_padding` is not presented as the padding-free source estimate.

## Finite box and canonical window interfaces

`CriticalVolumeTail/TwoIntensityWindow` uses the actual homogeneous exploration bound and finite
layer cake to prove `LRP.Reveal.finiteBox_comparison`: on a finite weighted graph, given an
event-level generalised Pinsker inequality `hDM` and transcript entropy budget `hKL`,

$$P_{\beta_2}(|K_0|\ge n)\le
 \left(\frac2n+\frac{4A}{\beta_1}(\beta_2-\beta_1)^2\right)E_{\beta_1}|K_0|.$$

`hDM` and `hKL` remain explicit source inputs, not silently derived conclusions. The two-vertex,
one-edge example discharges them for every $0<\beta_1\le\beta_2$, including strict inequalities,
so the interface has a genuine nontrivial instance.

At the canonical infinite model, `twoIntensityTailComparisonENN_of_window` transfers an explicitly
assumed finite-window comparison through the accepted continuity-from-below and monotone-convergence
identities to `TwoIntensityTailComparisonENN`. The real-valued counterpart
`TwoIntensityTailComparisonFinite` includes the necessary `lawSusceptibility β₁ ≠ ⊤` premise.

The following are not proved:

* the general stopped-transcript entropy chain rule;
* identification of a canonical vertex window with the finite edge-box model (`hwin`);
* `TwoIntensityTailComparison` for the canonical model, `SusceptibilityBound`, or the critical
  $n^{-1/2}$ cluster-volume tail.

The extended predicate retains infinite right-hand sides honestly. By contrast, the older real
predicate's `.toReal` form may vanish at infinite susceptibility; this is why its intended use is
restricted by a finite-susceptibility input such as `SusceptibilityBound`.
