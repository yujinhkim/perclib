# Halted entropy and full-depth KL bounds

Three accepted packages extend the tail comparison beyond the original finite graph assembly.
They remain distinct from a proof of the canonical two-intensity comparison for long-range
percolation.

## Finite halted-transcript chain rule

`CriticalVolumeTail/Entropy/Halted` supplies the stopping time and halted path encoding.
`Entropy/HaltChain` proves, on every finite edge type with `0 < J e`, that the halted divergence
has an active-prefix chain rule and obeys the revealment bound without an added padding term:

$$D_{\mathrm{KL}}(P_{\beta_1}\Vert P_{\beta_2})\le
 \frac{(\beta_2-\beta_1)^2}{2\beta_1}
 \sum_e J_e\,\mathrm{Rev}_{\beta_1}(T,e).$$

The proof telescopes the path log-ratio, groups the answer-path fibres, and computes each active
conditional divergence by `prefMass_snoc` and `sum_bem_bkl`. Inactive prefixes contribute zero.
`klPath_eq_klHalt_add_padding` instead identifies the full padded plan's discrepancy exactly.
The halted atom law is normalized, and a one-edge example computes a strictly positive divergence.

This completes finite-chain-rule work for positive edge weights. Zero-weight edges, countably
infinite edge sets, and the source model's infinite-volume event remain outside its scope.

## Compatibility of halted paths and the actual tail event

`CriticalVolumeTail/Entropy/HaltedTail` closes the gap that could otherwise be hidden by using two
different transcript measures. The lawful halted paths carry a normalized law whose divergence is
`klHalt`. For each $k\le N$ its tail `disc_card ≥ k` has exactly the same probability as the model's
`clusterF`-tail, and its expectation is $E|K\wedge N|$. This avoids substituting `klPath`, the
entropy of a different full padded plan, for `klHalt`.

The resulting `twoIntensity_tail_le_susceptibility_halted` proves the comparison at the normalized
halted law. `finiteBox_comparison_halted` returns the actual finite-box comparison, with
$E|K\wedge n|\le E|K|$ supplying the final step. The normalised halted entropy input is thus proved
on the same space and for the same event; it is not an additional assumption.

## Full-depth relative entropy from finite restrictions

`Analysis/RelativeEntropy/Cylinder` proves full-depth KL bounds from trimmed measures. For an
absolutely continuous pair on a generated filtration,

$$D(f\Vert g) = \sup_n D(f|_{\mathcal F_n}\Vert g|_{\mathcal F_n}),$$

using conditional densities and Lévy's theorem plus Fatou's lemma. A companion trivial-filtration
counterexample shows that the generating hypothesis is necessary.

`Analysis/RelativeEntropy/Density` also handles the case where only finite-depth densities and a
uniform $L\log L$ budget are given. A density martingale, uniform integrability, and a generating
π-system prove absolute continuity of the full pair and the bound $D(f\Vert g)\le C$. Its
`klDiv_le_of_marginal_budget` form consumes absolutely continuous finite-dimensional marginals
with uniformly bounded divergences on $(\mathbb N\to A)$. The cylinder filtration's generation
result and a nontrivial two-point instance are proved.

These are full measure-theoretic results, not finite-prefix wrappers. The remaining application
step is to identify the project's padded transcript laws and their finite-dimensional divergences
with those general hypotheses. A full law on infinite sequences is not constructed merely by
showing consistency of finite-word families.

## Reference-law Pinsker and the source-oriented assembly

`CriticalVolumeTail/SourcePinsker` supplies the source orientation of generalized Pinsker,
including empty and full events in the countable case. `TailSource` and `CanonicalSource` turn a
relative-entropy bound on the β₁ transcript into a bound on the β₂ event mass:

$$P_{\beta_2}(|K_0|\ge n)\le
 2P_{\beta_1}(|K_0|\ge n)+\frac{4A}{\beta_1}(\beta_2-\beta_1)^2
 \sum_{k=1}^n P_{\beta_1}(|K_0|\ge k),$$

with the usual susceptibility form when $\chi_{\beta_1}\ne\infty$. The canonical versions retain
`hEv`, `hKL`, and `hRev` as explicit premises.

`FiniteBoxSource` derives the earlier `hDM` input. `FiniteBoxEvent` discharges the finite greedy
exploration's event identification, leaving only `hKL`. `OneEdgeInstance` proves the comparison
unconditionally at the two-vertex one-edge model for every $0<\beta_1\le\beta_2$, including the
strict case, and computes its closed form.

The general source-model instantiations of `hEv`, `hKL`, and `hRev`, the padded-law/marginal
identification, the vertex-window/edge-box bridge `hwin`, and the final canonical
`TwoIntensityTailComparison` remain open.
