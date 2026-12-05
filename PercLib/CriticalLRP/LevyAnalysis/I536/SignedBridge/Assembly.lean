/-
Integrated from
`.ultramath/smx9u3mr3/m7/src/PercLib/CriticalLRP/LevyAnalysis/I536/SignedBridge/Assembly.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Imported from the reviewed smx9u3mr3 packet; remaining source inputs stay explicit.
-/

/-
Conditional actual-cutoff/canonical assembly for I.5.36 through the signed bridge.
-/
module
public import PercLib.CriticalLRP.LevyAnalysis.I536.SignedBridge.Basic
public import PercLib.CriticalLRP.LevyAnalysis.I536.VertexChart.Assembly

/-! Conditional actual-cutoff/canonical assembly for I.5.36. -/

@[expose] public section

noncomputable section

namespace PercLib.CriticalLRP.I536.SignedBridge

open MeasureTheory Filter
open scoped BigOperators Topology
open PercLib.CriticalLRP.TreeExpansion
open PercLib.CriticalLRP.I536.VertexChart
open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.LevyAnalysis.I533

set_option autoImplicit false

/-- The exact non-plane recursive signed-diagram sum agrees with the finite sum
of arbitrary vertex-chart integrals, class by class. -/
theorem signedSourceClassDiagramSum_eq_sum_vertexDiagram {d n : ℕ}
    (K : UltraM6.Ec d → ℝ) (φ : Fin n → UltraM6.Ec d → ℝ)
    (hready : ∀ S : {S : Finset (RTree (Fin n)) // S ∈ RTree.swapOrbits (Fin n)},
      SignedFubiniReady volume K φ (RTree.orbitRep (Fin n) S) 0) :
    I521.SignedDiagram.sourceClassDiagramSum volume (fun a b => K (a - b)) φ =
      ∑ S ∈ (RTree.swapOrbits (Fin n)).attach,
        vertexDiagram volume K φ (RTree.orbitRep (Fin n) S) 0 := by
  unfold I521.SignedDiagram.sourceClassDiagramSum
  apply Finset.sum_congr rfl
  intro S hS
  exact signedPositionIntegral_eq_vertexDiagram_of_fullyLabelled K φ
    (RTree.orbitRep (Fin n) S) (fullyLabelled_orbitRep S) (hready S)

/-- The arbitrary vertex canonical functional is the real recursive source
formula with its exact prefactor. This is an identity of diagram functionals,
not a canonical-measure construction. -/
theorem canonicalVertexMoment_eq_signedRealDiagramMoment {d n : ℕ}
    (K : UltraM6.Ec d → ℝ) (φ : Fin n → UltraM6.Ec d → ℝ)
    (hready : ∀ S : {S : Finset (RTree (Fin n)) // S ∈ RTree.swapOrbits (Fin n)},
      SignedFubiniReady volume K φ (RTree.orbitRep (Fin n) S) 0) :
    canonicalVertexMoment K φ 0 = signedRealDiagramMoment K φ := by
  rw [canonicalVertexMoment, signedRealDiagramMoment,
    signedSourceClassDiagramSum_eq_sum_vertexDiagram K φ hready]

/-- **Conditional signed source assembly for Lemma I.5.36.** The cutoff law,
normalized cluster measurements, arbitrary real compactly supported continuous
tests, positive-scale inner limits, exact non-plane diagrams and canonical
nonzero-finite-measure carrier are all explicit.

The named residual inputs are: (i) the fixed-`s` restored percolation limit into
the recursive I.5.21/I.5.22 diagram; (ii) the recursive signed-Fubini domain for
each scaled kernel and the limiting Green kernel; (iii) the signed real
canonical (I.1.11) formula; and (iv) the established local-`L¹` kernel and
absolute-diagram domination hypotheses. None asserts the outer limit being
proved or constructs/instantiates canonical `N`. -/
theorem lemma_I_5_36_conditional (M : SourceModelData) (σInv ζ η : ℝ → ℝ)
    {n : ℕ} (hn : 1 ≤ n)
    (N : Measure (I111.ExcursionCarrier (UltraM6.Ec M.d)))
    (K : ℝ → UltraM6.Ec M.d → ℝ) (G H : UltraM6.Ec M.d → ℝ)
    (φ : Fin n → UltraM6.Ec M.d → ℝ)
    (hφcont : ∀ i, Continuous (φ i)) (hφcompact : ∀ i, HasCompactSupport (φ i))
    (hinner : ∀ s, 0 < s → Tendsto (fun R => clusterProductMoment M σInv ζ η φ s R)
      atTop (𝓝 (signedRealDiagramMoment (K s) φ)))
    (hready : ∀ (u : ℝ), ∀ S : {S : Finset (RTree (Fin n)) // S ∈ RTree.swapOrbits (Fin n)},
      SignedFubiniReady volume (K u) φ (RTree.orbitRep (Fin n) S) 0)
    (hreadyG : ∀ S : {S : Finset (RTree (Fin n)) // S ∈ RTree.swapOrbits (Fin n)},
      SignedFubiniReady volume G φ (RTree.orbitRep (Fin n) S) 0)
    (hN : HasSignedRealCanonicalMomentFormula N G)
    (hKmeas : ∀ u, Measurable (K u)) (hGmeas : Measurable G)
    (hbound : ∀ u x, |K u x| ≤ H x) (hH : ∀ x, 0 ≤ H x)
    (hdom : ∀ S : {S : Finset (RTree (Fin n)) // S ∈ RTree.swapOrbits (Fin n)},
      Integrable (vertexWeight H (fun a z => |φ a z|)
        (RTree.orbitRep (Fin n) S) 0))
    (hKint : ∀ u C, IsCompact C → IntegrableOn (K u) C)
    (hGint : ∀ C, IsCompact C → IntegrableOn G C)
    (hconv : ∀ C, IsCompact C →
      Tendsto (fun u => ∫ x in C, ‖K u x - G x‖) atTop (𝓝 0)) :
    ∃ L : ℝ → ℝ,
      (∀ s, 0 < s → Tendsto (fun R => clusterProductMoment M σInv ζ η φ s R)
        atTop (𝓝 (L s))) ∧
      Tendsto L atTop (𝓝 (canonicalSignedProductMoment N φ)) := by
  let L : ℝ → ℝ := fun s => canonicalVertexMoment (K s) φ 0
  have hφmeas : ∀ i, Measurable (φ i) := fun i => (hφcont i).measurable
  have hi : ∀ s, 0 < s → Tendsto (fun R => clusterProductMoment M σInv ζ η φ s R)
      atTop (𝓝 (L s)) := by
    intro s hs
    dsimp only [L]
    rw [canonicalVertexMoment_eq_signedRealDiagramMoment (K s) φ (hready s)]
    exact hinner s hs
  have ho : Tendsto L atTop (𝓝 (canonicalVertexMoment G φ 0)) := by
    exact tendsto_canonical_vertexDiagram_of_localL1 0 K G H φ hKmeas hGmeas
      hφmeas hbound hH hdom hKint hGint hconv
  have hcanonical : canonicalVertexMoment G φ 0 = canonicalSignedProductMoment N φ := by
    rw [canonicalVertexMoment_eq_signedRealDiagramMoment G φ hreadyG]
    exact (hN n hn φ hφcont hφcompact).symm
  refine ⟨L, hi, ?_⟩
  rw [hcanonical] at ho
  exact ho

end PercLib.CriticalLRP.I536.SignedBridge

end
