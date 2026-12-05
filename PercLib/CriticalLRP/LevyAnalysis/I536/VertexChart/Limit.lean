/-
Signed local-L1 limits on arbitrary intrinsic source-tree vertex charts.
-/
module
public import PercLib.CriticalLRP.LevyAnalysis.I536.VertexChart.Haar

/-! Signed local-L1 limits on arbitrary intrinsic source-tree vertex charts. -/

@[expose] public section

namespace PercLib.CriticalLRP.I536.VertexChart

open MeasureTheory Filter
open scoped BigOperators Topology
open PercLib.CriticalLRP.TreeExpansion

set_option autoImplicit false

/-- Measurability of the exact signed leaf-product functional. -/
theorem measurable_vertexLeafWeight {α : Type*} {d : ℕ} (φ : α → UltraM6.Ec d → ℝ)
    (hφ : ∀ a, Measurable (φ a)) (t : RTree α) :
    Measurable (vertexLeafWeight φ t) := by
  classical
  exact Finset.measurable_prod _ (fun q _ =>
    (hφ _).comp (measurable_pi_apply (leafVertex t q)))

/-- Measurability of all edge factors in one arbitrary vertex chart. -/
theorem measurable_vertexKernel {α : Type*} {d : ℕ} (K : UltraM6.Ec d → ℝ)
    (hK : Measurable K) (t : RTree α) (v : UltraM6.Ec d) :
    Measurable (vertexKernel K t v) := by
  classical
  have hc : Measurable (vertexChart t v) :=
    (measurable_vertexChart_uncurry t).comp (measurable_const.prodMk measurable_id)
  exact Finset.measurable_prod _ (fun p _ =>
    (hK.comp ((Measurable.eval (a := p) hc))))

/-- Almost-everywhere kernel convergence gives the arbitrary-tree signed diagram
limit under the actual absolute edge-and-leaf diagram as dominator. -/
theorem tendsto_vertexDiagram_of_ae {α : Type*} {d : ℕ} {m : Type*} {l : Filter m}
    [l.IsCountablyGenerated] (t : RTree α) (v : UltraM6.Ec d)
    (K : m → UltraM6.Ec d → ℝ) (G H : UltraM6.Ec d → ℝ) (φ : α → UltraM6.Ec d → ℝ)
    (hKmeas : ∀ u, Measurable (K u)) (hφmeas : ∀ a, Measurable (φ a))
    (hbound : ∀ u x, |K u x| ≤ H x) (hH : ∀ x, 0 ≤ H x)
    (hdom : Integrable (vertexWeight H (fun a z => |φ a z|) t v))
    (hpoint : ∀ᵐ x : UltraM6.Ec d ∂volume, Tendsto (fun u => K u x) l (𝓝 (G x))) :
    Tendsto (fun u => vertexDiagram volume (K u) φ t v) l
      (𝓝 (vertexDiagram volume G φ t v)) := by
  classical
  have hFmeas : ∀ u, AEStronglyMeasurable
      (vertexWeight (K u) φ t v) (Measure.pi (fun _ : RTree.Pos t => volume)) := by
    intro u
    exact ((measurable_vertexKernel (K u) (hKmeas u) t v).mul
      (measurable_vertexLeafWeight φ hφmeas t)).aestronglyMeasurable
  have hFbound : ∀ u, ∀ᵐ x : RTree.Pos t → UltraM6.Ec d ∂volume,
      ‖vertexWeight (K u) φ t v x‖ ≤ vertexWeight H (fun a z => |φ a z|) t v x := by
    intro u
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_vertexWeight]
    apply mul_le_mul _ le_rfl
      (Finset.prod_nonneg (fun q _ => abs_nonneg (φ _ _)))
      (Finset.prod_nonneg (fun p _ => hH (vertexChart t v x p)))
    exact UltraM6.prod_le_prod_of_nonneg Finset.univ
      (fun p _ => abs_nonneg (K u (vertexChart t v x p)))
      (fun p _ => hbound u (vertexChart t v x p))
  have hmp := measurePreserving_vertexChart (d := d) t v
  have hpoint_chart : ∀ᵐ x : RTree.Pos t → UltraM6.Ec d ∂volume, ∀ p,
      Tendsto (fun u => K u (vertexChart t v x p)) l (𝓝 (G (vertexChart t v x p))) := by
    apply Filter.eventually_all.mpr
    intro p
    have hp : ∀ᵐ x : RTree.Pos t → UltraM6.Ec d ∂volume,
        Tendsto (fun u => K u (x p)) l (𝓝 (G (x p))) :=
      (Measure.tendsto_eval_ae_ae
        (μ := fun _ : RTree.Pos t => (volume : Measure (UltraM6.Ec d)))
        (i := p)).eventually hpoint
    exact hmp.quasiMeasurePreserving.tendsto_ae hp
  have hlim : ∀ᵐ x : RTree.Pos t → UltraM6.Ec d ∂volume,
      Tendsto (fun u => vertexWeight (K u) φ t v x) l (𝓝 (vertexWeight G φ t v x)) := by
    filter_upwards [hpoint_chart] with x hx
    exact (tendsto_finsetProd Finset.univ (fun p _ => hx p)).mul
      tendsto_const_nhds
  exact tendsto_integral_filter_of_dominated_convergence
    (vertexWeight H (fun a z => |φ a z|) t v)
    (Filter.Eventually.of_forall hFmeas) (Filter.Eventually.of_forall hFbound) hdom hlim

/-- **Arbitrary-tree signed local-L1 limit.** All parameters and normalizations are
literal: signed tests occur only at leaves, every source edge occurs once, and the
integrable dominator is the same diagram at `H` with absolute leaf tests. -/
theorem tendsto_vertexDiagram_of_localL1 {α : Type*} {d : ℕ} {l : Filter ℝ}
    [l.IsCountablyGenerated] [l.NeBot] (t : RTree α) (v : UltraM6.Ec d)
    (K : ℝ → UltraM6.Ec d → ℝ) (G H : UltraM6.Ec d → ℝ) (φ : α → UltraM6.Ec d → ℝ)
    (hKmeas : ∀ u, Measurable (K u)) (hGmeas : Measurable G)
    (hφmeas : ∀ a, Measurable (φ a))
    (hbound : ∀ u x, |K u x| ≤ H x) (hH : ∀ x, 0 ≤ H x)
    (hdom : Integrable (vertexWeight H (fun a z => |φ a z|) t v))
    (hKint : ∀ u C, IsCompact C → IntegrableOn (K u) C)
    (hGint : ∀ C, IsCompact C → IntegrableOn G C)
    (hconv : ∀ C, IsCompact C →
      Tendsto (fun u => ∫ x in C, ‖K u x - G x‖) l (𝓝 0)) :
    Tendsto (fun u => vertexDiagram volume (K u) φ t v) l
      (𝓝 (vertexDiagram volume G φ t v)) := by
  have hmeasure : TendstoInMeasure volume.toFinite K l G := by
    apply UltraM6.tendstoInMeasure_toFinite_of_compact K G hKmeas hGmeas
    intro C hC
    apply UltraM6.tendstoInMeasure_of_integral_norm_sub_tendsto'
      (Filter.Eventually.of_forall (fun u => hKint u C hC)) (hGint C hC)
    exact hconv C hC
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, _hms, hpoint⟩ := (hmeasure.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  have hpoint' : ∀ᵐ x : UltraM6.Ec d ∂volume,
      Tendsto (fun n => K (ns (ms n)) x) atTop (𝓝 (G x)) := by
    rw [ae_toFinite] at hpoint
    simpa only [Function.comp_apply] using hpoint
  exact tendsto_vertexDiagram_of_ae t v (fun n => K (ns (ms n))) G H φ
    (fun n => hKmeas (ns (ms n))) hφmeas (fun n => hbound (ns (ms n))) hH hdom hpoint'

/-- The exact signed non-plane source-class sum with prefactor `2^(2n-2)` from
(I.1.11), now on an arbitrary number of leaves. Each class has its own intrinsic
vertex type and its own genuine absolute-diagram integrability premise. -/
theorem tendsto_canonical_vertexDiagram_of_localL1 {d n : ℕ} {l : Filter ℝ}
    [l.IsCountablyGenerated] [l.NeBot] (v : UltraM6.Ec d)
    (K : ℝ → UltraM6.Ec d → ℝ) (G H : UltraM6.Ec d → ℝ)
    (φ : Fin n → UltraM6.Ec d → ℝ)
    (hKmeas : ∀ u, Measurable (K u)) (hGmeas : Measurable G)
    (hφmeas : ∀ a, Measurable (φ a))
    (hbound : ∀ u x, |K u x| ≤ H x) (hH : ∀ x, 0 ≤ H x)
    (hdom : ∀ S : {S : Finset (RTree (Fin n)) // S ∈ RTree.swapOrbits (Fin n)},
      Integrable (vertexWeight H (fun a z => |φ a z|)
        (RTree.orbitRep (Fin n) S) v))
    (hKint : ∀ u C, IsCompact C → IntegrableOn (K u) C)
    (hGint : ∀ C, IsCompact C → IntegrableOn G C)
    (hconv : ∀ C, IsCompact C →
      Tendsto (fun u => ∫ x in C, ‖K u x - G x‖) l (𝓝 0)) :
    Tendsto (fun u => canonicalVertexMoment (K u) φ v) l
      (𝓝 (canonicalVertexMoment G φ v)) := by
  simp only [canonicalVertexMoment]
  apply Filter.Tendsto.const_mul
  apply tendsto_finsetSum Finset.univ
  intro S _hS
  exact tendsto_vertexDiagram_of_localL1 (RTree.orbitRep (Fin n) S) v K G H φ
    hKmeas hGmeas hφmeas hbound hH (hdom S) hKint hGint hconv

end PercLib.CriticalLRP.I536.VertexChart
