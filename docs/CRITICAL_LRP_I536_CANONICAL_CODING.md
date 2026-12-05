# I.5.36 canonical coding bridge — PARTIAL

## Source scope

This packet concerns Lemma I.5.36 of Hutchcroft, *Critical long-range
percolation I* (arXiv:2508.18807v1, PDF p. 97), and the diagram formula
(I.1.11) used at the final step of its proof. It does not claim FULL I.5.36.
No canonical excursion measure is defined by naming a diagram functional.

Source formula (I.1.11) pins the root leaf at zero, labels the other leaves,
uses untested internal degree-three vertices, sums over non-plane child-swap
classes, and has prefactor `2^(2n-2)`. `TreeShape` instead numbers non-root
vertices in parent-increasing order. The packet proves an exact minimal
nontrivial bridge between these conventions and a general literal leaf-test
interface needed by subsequent coding.

## New checked results

Files are under `PercLib/CriticalLRP/LevyAnalysis/I536/CanonicalCoding/`.

* `Basic.lean` defines `leafWeight`, a product of source tests evaluated at
  selected non-root coordinates. Coordinates outside the selected range carry
  no test. It also defines `twoLeafRTree`, `twoLeafShape`, and `twoLeafLeaf`.
  The latter coordinates are ordered as one internal vertex followed by the
  two labelled leaves.

* `LeafTests.lean` proves `tendsto_leafWeight_diagram_of_localL1`: the accepted
  dominated local-`L¹` theorem instantiated with the literal signed source
  test product. Its dominating hypothesis is the actual kernel diagram times
  `|leafWeight|`; no artificial compact support is introduced at internal
  vertices. `tendsto_finset_leafWeight_diagram_of_localL1` permits a different
  leaf coding for every class and arbitrary real class coefficients. Signs
  and zero coefficients are preserved.

* `TwoLeaf.lean` computes all three edge variables of the explicit chart and
  proves the generic pointwise product identity `twoLeaf_charted_weight`.

* `treeDiagram_twoLeaf_eq_chart` identifies production's actual
  `I111.treeDiagram` for `.node (.leaf 0) (.leaf 1)` with the `TreeShape 3`
  chart integral. The proof uses the measure-preserving `piFinSuccAbove`
  coordinate split at the internal vertex and Tonelli. It requires only
  measurability, not finiteness.

* `canonicalMomentDiagram_twoLeaf_eq_chart` proves that the source's exact
  `canonicalMomentDiagram` at `n = 2`, including the printed prefactor, is
  `4` times that chart integral. Both fully labelled plane presentations are
  shown to have the same diagram, reconciling them with the one child-swap
  class. No canonical `N` or moment formula is assumed.

These are new concrete coding/conversion results, not an alternative proof of
percolation convergence or a construction of canonical excursion measure.

## Exact remaining gaps

1. **Arbitrary-`n` canonical flattening.** The exact RTree-to-TreeShape
   integral identity is proved here only for `n = 2`. A recursive
   parent-increasing enumeration and Tonelli identification for an arbitrary
   fully labelled `RTree (Fin n)` remain to be constructed. The general leaf
   and finite-class theorems are ready for those codings but do not construct
   them.
2. **Actual dominating diagrams.** The local-`L¹` theorems retain the genuine
   integrability hypotheses. Uniform kernel bounds and finiteness of every
   all-tree diagram against the absolute leaf test still must be supplied for
   the I.5.35 kernels. The two-leaf equality is integrability-free and does
   not solve those estimates.
3. **Fixed-`s` internal percolation limits.** No I.5.21/I.5.22 input or
   percolation limit is manufactured. The required `R → ∞` statements remain
   separate.
4. **Canonical `N`.** `HasCanonicalMomentFormula` is not asserted. A canonical
   excursion measure and its full source formula remain missing, as does the
   arbitrary-`n` finite-class/sec identification.
5. **Assembly.** Consequently the exact I.5.36 iterated limit for every
   `n ≥ 1` and every signed compactly supported continuous tuple is not
   claimed. This packet is a PARTIAL coding component only.

## Verification

Production base `02feb43807cc159ad3ae2fb37bae8b8dfab7a480`, Lean 4.35.0.
`Basic.lean`, `LeafTests.lean`, `TwoLeaf.lean`, and `Audit.lean` are checked
individually with the required options

```
-DwarningAsError=true -DautoImplicit=false -Dweak.linter.mathlibStandardSet=true
```

using `-R` at this member's root and outputs under the import-matched member
artifact root `.buildlib/PercLib/...`. No package-wide build was run.
The commands run a pinned `lean` inside `lake env bash` with `.buildlib`
prepended to `LEAN_PATH`, because Lake otherwise resets the search path.
Logs are in `logs/`. No `sorry`, `admit`, `native_decide`, custom axiom, or
finite-window/model substitution occurs in the packet.
