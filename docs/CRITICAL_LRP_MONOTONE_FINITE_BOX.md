# Monotone finite-box comparisons and canonical window residuals

`Analysis/SecondMomentCase3/CriticalVolumeTail/MonotoneFiniteBox` relaxes the finite-box
incidence hypothesis from homogeneity to the bound

$$0<\!J_e,\qquad \operatorname{weightAt}(v)=\sum_{e\ni v}J_e\le A\quad\text{for every }v.$$

This is the form available to a finite induced graph whose vertices have a common ambient
incident-weight bound: edges leaving the induced vertex set may simply be omitted from the
finite-box sum. The earlier exact equality `weightAt = A` is retained by the older interfaces.

## Finite-box results

`LRP.Reveal.charge_le` is the incidence/charging step. It combines with the finite exploration
to prove `quer_sum_le_min_le`, `revealment_budget_le`, and
`revealment_budget_stopped_le`. Nonnegativity of `A` is derived from its upper bound at the
root, rather than asserted separately.

The finite comparisons are:

* `finiteBox_comparison_of_sourceKL_le` and `finiteBox_comparison_greedy_le`, retaining the
  source's coefficient `4A/β₁` and their explicitly named event/entropy hypotheses;
* `finiteBox_comparison_of_sourceKL_le_sharp` and
  `finiteBox_comparison_greedy_le_sharp`, using the strengthened coefficient `A/β₁`;
* `twoIntensity_tail_le_susceptibility_halted_le(_sharp)`, using the normalized lawful
  halted-path measure;
* `finiteBox_comparison_halted_le(_sharp)`, with no `hDM`, `hKL`, `hEv`, or `hRev`
  hypotheses. These final box theorems require only positive edge weights and intensities,
  intensity order, `n ≥ 1`, the monotone incident-weight bound, and one default edge.

The source-constant and improved families coexist. The improvement is not substituted into a
source-named declaration. The source orientation remains `D(P_{β₁} ‖ P_{β₂})`, with revealment
at `β₁` and the compared tail event at `β₂`.

`iso_*` constructs a three-vertex box with one edge and one isolated vertex. Its incident
weights are `(1,1,0)`, so the old homogeneous hypothesis is false, while the monotone bound
`weightAt ≤ 1` holds and supplies an unconditional comparison. `iso_clusterF` and
`iso_evProb_two` compute a nontrivial cluster event on the same witness.

## Canonical window interfaces and their exact residuals

For a canonical model `M`, `SourceModelData.window_le_of_box(_sharp)` transfers a box inequality
to one vertex window from the ambient-window event identity `hEv₂` and moment identity `hChi₁`.
The `twoIntensityTailComparisonFinite_of_windowBox(_sharp)` and
`twoIntensityTailComparisonENN_of_windowBox(_sharp)` families assemble along a monotone
exhaustion `F`. Their inputs are the per-box `hHom` bound, the tail-mass identities `hEv`, the
expectation identities `hChi`, positive `J`, and a default edge `bD` for every induced box.

These are conditional assembly theorems. Neither `hEv` nor `hChi` identifies the canonical
critical susceptibility with a finite mean or asserts the desired tail conclusion. In particular,
`clusterVolIn ω v W = |cluster ω v ∩ W|` includes connections through edges outside `W`.
Consequently an induced-edge computation alone does not discharge these identities: exterior
edges and boundary vertices must be accounted for.

The module's `ext_cluster_leaves_window` proves only that a concrete root cluster can leave a
window. It does **not** formalize the detailed exterior-cardinality formulas, nor the
lattice-window incident-weight arithmetic. The arithmetic statement in this note explains the
intended monotone hypothesis but is not asserted as a formal lattice theorem.

The later `Window/CylinderLaw`, `ClusterLink`, and `Bridge` results make that point sharper:
they establish restricted-law identities, an expectation-side inequality, and positive-mass
exterior examples, not a finite-box lift of the ambient window tail. See
[the window-bridge note](CRITICAL_LRP_WINDOW_BRIDGE.md).

`TwoIntensityTailComparisonENN` retains infinite susceptibility in `ℝ≥0∞`. The finite-real
consumer `twoIntensityTailComparisonFinite_of_ENN` relies on predicate-level `χ ≠ ⊤`;
`twoIntensityTailComparison_of_finite` additionally assumes global finiteness to recover the
older real predicate. No conversion treats `∞.toReal = 0` as a finite expectation.

## Still open

* the ambient vertex-window to finite-edge-box identities `hEv`, `hChi`, and the older `hwin`;
* compatibility of the finite full-sequence halted laws across windows and any infinite-edge
  projective law; see [the finite transcript note](CRITICAL_LRP_HALT_TRANSCRIPT.md);
* canonical infinite-volume revealment and the canonical `hRev` input;
* induced boxes with no default edge, zero-weight edges, and the full infinite-edge treatment;
* the actual model's `SusceptibilityBound`, its critical $n^{-1/2}$ volume tail, and the
  remaining source results.

Thus this module closes a genuine finite inhomogeneous-box step and isolates the next canonical
inputs; it does not prove Hutchcroft's full paper or an unconditional canonical comparison.
