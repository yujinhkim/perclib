# Infinite-edge revealment charging and Tonelli budgets

`CriticalVolumeTail/Entropy/InfiniteRevealment` lifts the finite-edge charging argument to a
possibly countably infinite edge type. It works in `ℝ≥0∞`, so incident weights and revealment
sums may be infinite without becoming real zero.

For `J : E → ℝ≥0∞`, `Inf.incWeight v` sums `J e` over edges incident to a vertex, and
`Inf.querWeight J Q` sums over the queried set `Q`, which need not be finite. `sum_incWeight`
gives exact double counting over a finite vertex set `S`:

$$\sum_{v\in S}\operatorname{incWeight}(v)
 =\sum_e J_e\,\#(\text{endpoints of }e\text{ in }S).$$

If every queried edge is incident to `S`, `querWeight_le_sum_incWeight` gives the exact
inhomogeneous bound by the total incident weight of `S`. If a common upper bound `A` on incident
weights is available, `querWeight_le_card_mul` gives the more familiar `A · #S`.
`querWeight_eq_iSup_sum` supplies the directed-supremum representation directly, without
interchanging a `tsum` and a limit by assertion.

## Measured finite discoveries and Tonelli

For an arbitrary measure `μ` and countable `E`, `tsum_revealment_eq_lintegral` proves

$$\sum_e J_e\,\mu\{e\text{ is queried}\}
 =\int \operatorname{querWeight}(Q\omega)\,d\mu(\omega),$$

using measurability of each query event and `lintegral_tsum`. This supports the source-direction
budget

$$\sum_e J_e\,\operatorname{Rev}(e)
 \le A\int \#(S\omega)\,d\mu(\omega),$$

under the explicit incidence and per-vertex-bound hypotheses. The module includes this
homogeneous form, an inhomogeneous form whose right side is the integrated incident-weight sum,
a pointwise-majorant form, and fixed-`n` forms for arbitrary measures and probability laws.
The pointwise-majorant and exact inhomogeneous forms do not assert measurability merely because
the function being integrated is displayed in the statement; all actual line-integral measurability
hypotheses needed by their proofs remain explicit.

`Sym2Model.canonical_revealment_budget` states the corresponding result on the canonical edge
type, using `IncidentBound J A` to mean that at each `v`, the sum of `J e` over unordered pairs
`e` containing `v` is at most `A`. This normalization is an input of transitivity/homogeneity,
not a construction of a kernel or a global per-edge upper bound.

## Infinite-edge witnesses and divergence boundary

`StarExample` uses one vertex with infinitely many abstract edges carrying weights
`2^{-(e+1)}`, but not Hutchcroft's lattice edge set. Its incident and queried total weights equal
one; under the explicit product Bernoulli(1/2) law, the weighted revealment sum is one half,
while the displayed bound has right side one. This verifies the inequality and equality
computations, rather than just filling a trivial zero measure.

`MatchingExample` uses unit weights on a perfect matching of `ℕ`. Every vertex has incident
weight one, even though the full revealed edge weight is infinite. Together with the reverse
double-count and `querWeight_eq_top_of_forall_le` / `querWeight_eq_top_of_infinite`, this shows
why finite per-vertex incidence bounds do not make an *untruncated infinite discovered set* have
finite global revealed weight. `matching_incidence_needed` proves that dropping incidence to
the measured finite discovery invalidates the charging inequality.

## Remaining canonical gap

`hQ`, `hS` and `hinc` remain named hypotheses: this file does not construct a measurable
query/discovered-set pair for the actual next-edge exploration. In particular it does not prove
freshness, stopping, or the desired `|disc| = |K_root| ∧ n` identity. Similarly, `IncidentBound`
has not been instantiated for the full source model by this module. Thus this is the general
infinite-edge Tonelli/charging layer, not the canonical decision-tree estimate itself.

No full canonical transcript budget, projective limit, almost-sure halting theorem,
`hEv`/`hChi`/`hwin`, susceptibility bound, or critical $n^{-1/2}$ volume-tail theorem follows
directly from this module. Subsequent modules construct
[the actual next-edge exploration](CRITICAL_LRP_INFINITE_EXPLORATION.md),
[an adaptive prefix law](CRITICAL_LRP_ADAPTIVE_PREFIX.md), and
[a generalized transcript law](CRITICAL_LRP_INFINITE_TRANSCRIPT.md). The remaining canonical work
is to identify their exploration and marginal data compatibly, rather than merely adjoining these
interfaces without transforming their underlying objects.

The earlier unreported `smx0piwjd/m4/RevealmentInfinite.lean` is not silently consulted as a
formal source of truth. The accepted module was independently elaborated from its actual file;
the predecessor log's reported `unusedDecidableInType` and long-line diagnostics give no grounds
to treat it as validated production content.
