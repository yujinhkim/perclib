/-
Conditional arbitrary-tree double-limit assembly for I.5.36.
-/
module
public import PercLib.CriticalLRP.LevyAnalysis.I536.VertexChart.Limit

/-! Conditional arbitrary-tree double-limit assembly for I.5.36. -/

@[expose] public section

namespace PercLib.CriticalLRP.I536.VertexChart

open MeasureTheory Filter
open scoped BigOperators Topology
open PercLib.CriticalLRP.TreeExpansion

set_option autoImplicit false

/-- **Source-scoped arbitrary-`n` iterated-limit assembly.** The explicitly supplied
inner limit is the remaining Theorem-I.5.21/I.5.22 percolation input. The outer limit
is proved from local `L¹` convergence on every compact set, with the actual absolute
source diagrams as dominators. The target is the signed canonical source diagram;
this theorem does not identify it with, or construct, canonical excursion measure. -/
theorem i536_vertex_double_limit {d n : ℕ} (v : UltraM6.Ec d)
    (M : ℝ → ℝ → ℝ) (K : ℝ → UltraM6.Ec d → ℝ) (G H : UltraM6.Ec d → ℝ)
    (φ : Fin n → UltraM6.Ec d → ℝ)
    (hinner : ∀ s, 0 < s → Tendsto (M s) atTop (𝓝 (canonicalVertexMoment (K s) φ v)))
    (hKmeas : ∀ u, Measurable (K u)) (hGmeas : Measurable G)
    (hφmeas : ∀ a, Measurable (φ a))
    (hbound : ∀ u x, |K u x| ≤ H x) (hH : ∀ x, 0 ≤ H x)
    (hdom : ∀ S : {S : Finset (RTree (Fin n)) // S ∈ RTree.swapOrbits (Fin n)},
      Integrable (vertexWeight H (fun a z => |φ a z|)
        (RTree.orbitRep (Fin n) S) v))
    (hKint : ∀ u C, IsCompact C → IntegrableOn (K u) C)
    (hGint : ∀ C, IsCompact C → IntegrableOn G C)
    (hconv : ∀ C, IsCompact C →
      Tendsto (fun u => ∫ x in C, ‖K u x - G x‖) atTop (𝓝 0)) :
    (∀ s, 0 < s → ∃ L, Tendsto (M s) atTop (𝓝 L)) ∧
      Tendsto (fun s => canonicalVertexMoment (K s) φ v) atTop
        (𝓝 (canonicalVertexMoment G φ v)) := by
  refine ⟨fun s hs => ⟨canonicalVertexMoment (K s) φ v, hinner s hs⟩, ?_⟩
  exact tendsto_canonical_vertexDiagram_of_localL1 v K G H φ hKmeas hGmeas hφmeas
    hbound hH hdom hKint hGint hconv

end PercLib.CriticalLRP.I536.VertexChart
