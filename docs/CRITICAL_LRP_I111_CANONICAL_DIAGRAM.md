# Source-form canonical diagram coding and Riesz root estimates

## Exact source encoding

`LevyAnalysis/CanonicalMoment/Basic.lean` formalizes the diagrammatic side of
(I.1.11), not the canonical measure's proof of that formula. The tree has its
labelled root leaf zero pinned at `x₀ = 0` and `n` remaining distinctly
labelled leaves. Child-swap orbits remove the plane ordering, so
`sourceClassDiagramSum` has exactly one representative of each non-plane
labelled class. `card_sourceClasses` gives the source's `(2n-3)!!` count for
`n ≥ 1`.

`subtreeWeight` retains the Green factor between every subtree root and its
supplied parent position. It therefore has the source's `2n-1` free spatial
positions and `2n-1` Green factors, including the root-parent edge. Every leaf
retains its own test. `canonicalMomentDiagram` is `2^(2n-2)` times this exact
orbit-class sum. The exact relation
`canonicalMomentDiagram = 2^(n-1) * planeLabelledDiagramSum` is an equality,
not a plane-envelope inequality. `canonicalMomentDiagram_one_eq_lintegral`
checks the nontrivial one-leaf normalization by preserving product Haar
measure on `Fin 1`.

## Candidate formula versus canonical existence

`SourceTest` is a nonnegative continuous compactly supported **real** test,
represented through `ℝ≥0`. `ExcursionCarrier` consists of nonzero finite measures
on the spatial carrier. `randomProductMoment N φ` is the `N`-integral of the
product of the random finite-measure test integrals. The definition
`HasCanonicalMomentFormula N μ G` asserts the complete source formula for all
orders and tuples of source tests for an arbitrary candidate `N`;
`hasCanonicalMomentFormula_iff_plane` gives its exact plane-labelled form.

No theorem constructs canonical `N`, a spatial superprocess, or an actual
Brownian/stable Green kernel satisfying this predicate. The source nonnegative
test class is retained: the packet does not claim a signed-test extension. This
is the formalized diagram formula and its combinatorics, **not** a proof of
canonical excursion existence or its moment property. Consequently I.5.34
remains PARTIAL.

## Source-root Riesz bound

`LevyAnalysis/I534.SourceRoot/Basic.lean` identifies the existing production
`diagramWeight G f T 0` as the source-rooted diagram, with the root-parent
Green edge still present. The per-tree bound is a direct specialization of the
accepted `diagramWeight_le_riesz`, not a second convolution proof.
`planeSourceShapeSum` sums unlabelled plane tree shapes with one common leaf
weight. It is not silently identified with the non-plane labelled class.
Finite bounds cover the complete shape sum, the factorial estimate, and—with
the plane-contour prefactor `2^(p−1)`—actual finite diagram mass when the
envelope and convolution constants are finite.

The further contour-labelling `n!` bridge from the common-test plane sum to
the labelled formula remains open. So do Green-kernel instantiation, canonical
`N` satisfaction, and the percolation moment limits. No FULL row is promoted.

## Verification

Both mathematical modules and the complete 15-declaration axiom audit were
independently rebuilt from current production under Lean 4.35.0 and the
required strict flags. All builds passed and every capstone reported only
`propext`, `Classical.choice` and `Quot.sound`. Production keeps the proof
statements and structures unchanged and imports the shared audit as
`LevyAnalysis/CanonicalMoment/Audit.lean`.
