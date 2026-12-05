# I.5.36 arbitrary-tree vertex charts and signed local-L1 limits

## Ledger recommendation: **PARTIAL**

This packet proves a new arbitrary-`n` component of Hutchcroft, *Critical
long-range percolation I*, Lemma I.5.36 (supplied PDF p. 97). It does **not**
construct the canonical excursion measure, does not identify a canonical-`N`
moment, and does not instantiate the percolation model. The row must remain
PARTIAL.

## Source scope checked

The source statement is

```text
lim(s→∞) lim(R→∞) η(R)⁻¹ E_{βc,σ⁻¹(sR)}[∏ᵢ μ_R[φᵢ]]
  = N[∏ᵢ μ[φᵢ]],
```

for `n ≥ 1` and compactly supported continuous real tests. The source proof
uses I.5.21/I.5.22 for each fixed `s`, I.5.35 for the outer local-`L¹` limit,
and (I.1.11) to identify the canonical moment. The production
`CanonicalMoment` formula uses non-plane `RTree.swapOrbits`, root-parent Green
edges, untested internal vertices and prefactor `2^(2n-2)`. The packet retains
all of these features. The statement remains valid for signed tests; there is
no nonnegative-test substitution.

Assertions here are based on the local extracted source
`.scratch/source/paper-tex.txt`, lines 2930--2960, and the production
`CanonicalMoment/Basic.lean`, `I521/SignedDiagram`, and
`I536/{LeafWeighted,CanonicalCoding}` modules. No source erratum is claimed.

## New checked results

All code is in `PercLib/CriticalLRP/LevyAnalysis/I536/VertexChart/`.

### `Defs.lean`

* `leafVertex`, `rootVertex`, and `vertexChart` recursively assign one
  parent-edge increment to every intrinsic `RTree.Pos` coordinate.
* `vertexLeafWeight` evaluates signed tests only at `RTree.LeafPos`; internal
  vertices carry no test or artificial support condition.
* `nodeCoord` puts a node assignment in root/left/right order using standard
  measurable product and product-`π` equivalences.
* `canonicalVertexMoment` is the exact finite non-plane diagram sum with
  coefficient `2^(2n-2)`. It is explicitly a diagram functional, **not** a
  definition of canonical `N`.

### `Basic.lean`

* `vertexKernel_node` and `vertexLeafWeight_node` prove exact recursive source
  integrand factorization: every edge and every signed leaf factor occurs
  once, with no sign or multiplicity change.
* `vertexWeight_node`, `abs_vertexLeafWeight`, and `abs_vertexWeight` preserve
  the literal signed/absolute-test functionals.

### `Haar.lean`

* `measurable_vertexChart_uncurry` and `measurePreserving_nodeCoord` prove the
  required regularity and coordinate normalization.
* `measurePreserving_vertexChart` proves unconditional product-Haar
  invariance for every `RTree` and every supplied parent position. The shared
  dependence of both child charts on the new root is handled by a genuine
  skew-product argument, not an independent-product shortcut. The leaf case
  converts both input and output one-vertex product spaces.

### `Limit.lean`

* `tendsto_vertexDiagram_of_ae` and
  `tendsto_vertexDiagram_of_localL1` prove the signed arbitrary-tree diagram
  limit. The dominator is the actual all-edge diagram at `H` with absolute
  leaf tests, exactly `vertexWeight H (fun a z => |φ a z|) t v`.
* `tendsto_canonical_vertexDiagram_of_localL1` sums over the actual
  `RTree.swapOrbits (Fin n)` classes and includes `2^(2n-2)` exactly.
  Integrability is required separately for every class; no internal-vertex
  cutoff or nonnegative surrogate is introduced.

The local-`L¹` proof is the compact-set/convergence-in-measure/sub-subsequence
argument, followed by dominated convergence through the newly proved
measure-preserving chart. It is not a generalization of the old two-leaf
identity.

### `Assembly.lean`

`i536_vertex_double_limit` exposes the fixed-`s` inner percolation limit as
`hinner` and proves the outer limit of the exact arbitrary-tree canonical
source functional. Its conclusion gives every fixed-`s` internal-limit
existence claim and convergence of the inner-limit diagram functionals.
`M s R` represents the normalized cluster monomial; the theorem does not claim
that an abstract `M` is already the canonical model's `η(R)⁻¹` expectation.

The two explicit remaining inputs are kept distinct:

1. `hinner`: the documented fixed-`s` I.5.21/I.5.22 percolation-limit gap,
   stated only as convergence of the supplied cluster-moment interface.
2. `hdom`: actual per-class absolute-diagram integrability, a narrower
   analytic input, together with measurable/local-`L¹` kernel hypotheses.

No `hTarget`, global axiom, theorem-equivalent structure, or canonical-model
instantiation is used.

## Why this is not FULL I.5.36

The following source obligations remain:

1. Connect `M` to the actual `SourceModelData`/cutoff-law
   `η(R)⁻¹ E_{βc,σ⁻¹(sR)}[∏ μ_R[φᵢ]]` and discharge `hinner` from the actual
   I.5.21/I.5.22 inputs.
2. Supply the real Fubini/integrability bridge from intrinsic-vertex
   `vertexDiagram` to production's recursive signed
   `I521.SignedDiagram.treeDiagram`, and then to the ENNReal canonical formula
   at nonnegative tests. The packet does not assume this identification.
3. Construct the canonical excursion measure and establish
   `HasCanonicalMomentFormula`; extend its nonnegative ENNReal formula to the
   signed real functional using positive/negative parts and the required
   finiteness. No recently proved weighted I.5.37 result is treated as doing
   this work.
4. Supply the concrete I.5.35 kernel bound/diagram integrability for canonical
   compactly supported continuous tuples and assemble all preceding steps at
   `v = 0`.

The packet is a substantive arbitrary-`n` replacement for the previous
missing chart/local-`L¹` component, not a wrapper relabelling the two-leaf
result or the I.5.37 weighted theorem.

## Reproducible verification

Production environment: `.scratch/critical-lrp-orchestration`, current
uncommitted validated working tree, Lean 4.35.0. No production file was
edited, no package-wide build or `lake clean` was run, and no pins/workflows
were changed.

Run from this member directory:

```bash
bash build.sh
```

The script serially checks `Defs`, `Basic`, `Haar`, `Limit`, `Assembly`, and
`Audit` using the production Lake environment's pinned Lean, member `-R`,
import-matched `.olean` outputs, and all required options:

```text
-DwarningAsError=true -DautoImplicit=false
-Dweak.linter.mathlibStandardSet=true
```

Lean 4.35 resolves only one artifact root for the `PercLib` namespace. The
script therefore stages existing production artifacts as shared hard links
**inside this member's** `.buildlib`, then puts that root first on `LEAN_PATH`;
it never writes production artifacts. `logs/build.strict.log` is the exact
successful final log. All fifteen substantive axiom reports contain only
`propext`, `Classical.choice`, and `Quot.sound`.

There is no `sorry`, `admit`, `native_decide`, custom axiom, or global axiom in
the packet. The exact final log has status zero and no compiler warnings or
errors.
