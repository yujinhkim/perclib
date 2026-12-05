# I.5.36 leaf-weighted diagram limits — PARTIAL

## Scope

This packet proves a new analytic component of Hutchcroft, *Critical long-range
percolation I*, Lemma I.5.36 (arXiv:2508.18807v1, PDF p. 97). It does **not**
claim FULL I.5.36. No percolation internal limit or canonical excursion-measure
identity is assumed as a conclusion-shaped premise.

## Compiled results

`PercLib/CriticalLRP/LevyAnalysis/I536/LeafWeighted.lean` proves:

* `tendsto_diagram_of_ae_of_dominating`: the dominated-convergence core for an
  arbitrary signed test functional `Φ` on the full non-root vertex assignment.
* `tendsto_diagram_of_localL1_of_dominating`: if `K t → G` in `L¹` on every
  compact set, `‖K t‖ ≤ H`, and the `H`-tree diagram against `|Φ|` is
  integrable, then the actual tree chart integrals against `Φ` converge.
  Unlike `I536/SourceForm`, no rectangle-support hypothesis is imposed on `Φ`.
  Consequently `Φ` can evaluate compactly supported continuous tests only at
  labelled leaves and be independent of all internal vertex coordinates.
* `tendsto_finset_diagram_of_localL1_of_dominating`: the same result for an
  arbitrary finite weighted sum of tree diagrams.

The proof derives convergence in measure on each compact restriction, upgrades
it to `volume.toFinite` using tightness and uniform absolute continuity, and
extracts an a.e. sub-subsequence along every subsequence. Since
`ae volume.toFinite = ae volume`, this gives global a.e. kernel convergence.
The existing `map_chart_eq` transports this through every edge. Finite-product
convergence and dominated convergence complete the proof.

`PercLib/CriticalLRP/LevyAnalysis/I536/LeafWeightedCheck.lean` gives a genuine
non-vacuity theorem on every tree. It uses `Φ = 1`, an arbitrary nonnegative
integrable `G`, `H = 2G`, and a bounded parameter-varying kernel family. It
checks all compact-local `L¹`, domination, measurability, and tree-integrability
hypotheses simultaneously.

`PercLib/CriticalLRP/LevyAnalysis/I536/LeafWeightedAudit.lean` audits all six
main exports and the non-vacuity theorem. Every report contains exactly
`propext`, `Classical.choice`, and `Quot.sound`; see
`logs/LeafWeightedAudit.strict.log`.

## Why this is needed

The existing `SourceForm.tendsto_diagram_source_form` requires compactly
supported tests at every non-root vertex. Formula (I.1.11), used in the proof
of I.5.36, inserts its `n` spatial tests at the labelled leaves, while internal
vertices carry no test function. The old theorem therefore does not directly
instantiate those canonical diagrams. The new arbitrary-`Φ` theorem permits
exactly that leaf-only shape; its integrability requirement is the appropriate
replacement for artificial internal compact supports.

## Exact remaining gaps to FULL I.5.36

1. **Fixed-`s` inner limits.** For each `s > 0`, the normalized percolation
   moment must converge as `R → ∞` to the `κ_s` tree sum. Production still has
   no source-faithful I.5.21/I.5.22 theorem supplying this internal limit.
2. **Actual kernel/tree domination.** The packet must be instantiated with the
   I.5.35 kernels, including a common `H` and finiteness of every all-tree
   diagram against the absolute leaf test. The source bound `K_s ≤ G` would
   give `H = G`, but the canonical all-tree integrability and the real/ENNReal
   comparison still have to be established in the chosen tree coding.
3. **Canonical `N` identification.** `CanonicalMoment/Basic` defines the real
   carrier and the predicate `HasCanonicalMomentFormula`, but no construction
   satisfies it. One must identify `N[∏ μ[φ_i]]` with the exact finite tree sum
   and reconcile the labelled `RTree` coding with `TreeShape`; a diagram
   functional alone is not canonical excursion measure.
4. **Assembly.** Only after those inputs can the inner percolation limit,
   finite-tree `s → ∞` limit, and canonical formula be assembled into the exact
   double limit for every `n ≥ 1` and every signed compactly supported
   continuous tuple.

These are intentionally separate gaps. The compiled analytic component is
new, but the ledger status remains **PARTIAL**.

## Checks run

Production base `02feb43807cc159ad3ae2fb37bae8b8dfab7a480`, Lean 4.35.0.
All three modules were individually checked with the required options
`-DwarningAsError=true -DautoImplicit=false -Dweak.linter.mathlibStandardSet=true`,
own `-R`, and import-matched `.olean` output paths. No package-wide build was
run. No `sorry`, `admit`, `native_decide`, custom axiom, dependency edit, or
finite-window/percolation surrogate occurs in the packet.
