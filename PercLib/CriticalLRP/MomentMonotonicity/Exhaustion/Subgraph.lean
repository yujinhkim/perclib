/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Finite-subgraph exhaustion of the uncut first moment.
-/
module

public import PercLib.CriticalLRP.Tightness.Exhaustion.Restrict
public import PercLib.CriticalLRP.MomentMonotonicity.WindowMoments
public import PercLib.CriticalLRP.MomentMonotonicity.ReducedCoefficients.Defs

/-!
# Finite-subgraph exhaustion of the uncut first moment

The source's cited Theorem I.2.14 is an external input.  This file proves a separate
finite/infinite-lattice comparison: along a monotone vertex exhaustion, the expected
cluster volume in the induced finite subgraphs increases to the cluster volume in the
whole graph.  No finiteness or two-point lower-bound hypothesis is needed.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators Topology

namespace PercLib.CriticalLRP.Exhaustion

open PercLib.CriticalLRP

variable {V : Type*} [Countable V]

/-- Restricted connectivity is a countable union of finite-cylinder events. -/
theorem measurableSet_pathIn (A : Set V) (v w : V) :
    MeasurableSet {ω : Config V | PathIn A ω v w} := by
  classical
  have h : {ω : Config V | PathIn A ω v w} = ⋃ (s : Finset (Sym2 V)),
      {ω : Config V | (∃ p : (⊤ : SimpleGraph V).Walk v w,
        p.edges.toFinset = s ∧ ∀ z ∈ p.support, z ∈ A) ∧ ∀ e ∈ s, e ∈ ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨p, he, hv⟩
      exact ⟨p.edges.toFinset, ⟨⟨p, rfl, hv⟩, fun e he' => he e (by simpa using he')⟩⟩
    · rintro ⟨s, ⟨⟨p, rfl, hv⟩, hs⟩⟩
      exact ⟨p, (fun e he => hs e (by simpa using he)), hv⟩
  rw [h]
  refine MeasurableSet.iUnion fun s => ?_
  by_cases hex : ∃ p : (⊤ : SimpleGraph V).Walk v w,
    p.edges.toFinset = s ∧ ∀ z ∈ p.support, z ∈ A
  · rw [show {ω : Config V | (∃ p : (⊤ : SimpleGraph V).Walk v w,
        p.edges.toFinset = s ∧ ∀ z ∈ p.support, z ∈ A) ∧ ∀ e ∈ s, e ∈ ω} =
        {ω : Config V | ∀ e ∈ s, e ∈ ω} from by ext ω; simp [hex]]
    exact measurableSet_allOpen s
  · rw [show {ω : Config V | (∃ p : (⊤ : SimpleGraph V).Walk v w,
        p.edges.toFinset = s ∧ ∀ z ∈ p.support, z ∈ A) ∧ ∀ e ∈ s, e ∈ ω} =
        (∅ : Set (Config V)) from by ext ω; simp [hex]]
    exact MeasurableSet.empty

/-- Restricted window volume is measurable. -/
theorem measurable_vol (A : Set V) (u : V) (W : Finset V) :
    Measurable (fun ω : Config V => vol A ω u W) := by
  classical
  have h : (fun ω : Config V => vol A ω u W) = fun ω =>
      ∑ y ∈ W, if PathIn A ω u y then (1 : ℝ≥0∞) else 0 := by
    funext ω
    simp [vol, Finset.sum_boole]
  rw [h]
  exact Finset.measurable_sum _ fun y _ =>
    Measurable.ite (measurableSet_pathIn A u y) measurable_const measurable_const

omit [Countable V] in
/-- Increasing the observation window increases restricted window volume. -/
theorem vol_mono_window {A : Set V} {ω : Config V} {u : V} {W W' : Finset V}
    (hW : W ⊆ W') : vol A ω u W ≤ vol A ω u W' := by
  classical
  simp only [vol]
  exact Nat.cast_le.mpr (Finset.card_le_card fun y hy => by
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨hW hy.1, hy.2⟩)

/-- Along an exhaustion, restricted window volumes converge to the unrestricted one. -/
theorem volFull_eq_iSup_vol {A : ℕ → Set V} (hmono : Monotone A) (hcover : Covers A)
    (ω : Config V) (u : V) (W : Finset V) :
    volFull ω u W = ⨆ n, vol (A n) ω u W := by
  refine le_antisymm ?_ (iSup_le fun n => vol_le_volFull (A n) ω u W)
  obtain ⟨R, hR⟩ := vol_eventually_eq hmono hcover ω u W
  rw [← hR]
  exact le_iSup (fun n => vol (A n) ω u W) R

/-- The diagonal finite-subgraph volumes exhaust the full cluster volume. -/
theorem clusterVol_eq_iSup_vol_diagonal (A : ℕ → Finset V)
    (hmono : Monotone fun n => (A n : Set V)) (hcover : Covers fun n => (A n : Set V))
    (ω : Config V) (u : V) :
    clusterVol ω u = ⨆ n, vol (A n : Set V) ω u (A n) := by
  have hcofinal : ∀ s : Finset V, ∃ n, s ⊆ A n := hcover
  rw [clusterVol_eq_iSup_window ω u A hcofinal]
  refine le_antisymm ?_ (iSup_le fun n => ?_)
  · refine iSup_le fun n => ?_
    rw [← volFull_eq_clusterVolIn, volFull_eq_iSup_vol hmono hcover]
    refine iSup_le fun m => ?_
    let k := max m n
    have hmk : m ≤ k := le_max_left _ _
    have hnk : n ≤ k := le_max_right _ _
    calc vol (A m : Set V) ω u (A n)
        ≤ vol (A k : Set V) ω u (A n) := vol_mono (hmono hmk) ω u (A n)
      _ ≤ vol (A k : Set V) ω u (A k) := vol_mono_window (hmono hnk)
      _ ≤ ⨆ j, vol (A j : Set V) ω u (A j) :=
        le_iSup (fun j : ℕ => vol (A j : Set V) ω u (A j)) k
  · calc vol (A n : Set V) ω u (A n) ≤ volFull ω u (A n) :=
          vol_le_volFull (A n : Set V) ω u (A n)
      _ = clusterVolIn ω u (A n : Set V) := volFull_eq_clusterVolIn ω u (A n)
      _ ≤ ⨆ j, clusterVolIn ω u (A j : Set V) :=
        le_iSup (fun j : ℕ => clusterVolIn ω u (A j : Set V)) n

/-- **Finite/infinite-lattice comparison.**  The full expected cluster volume is the
supremum of the expected volumes in the induced subgraphs on the exhaustion. -/
theorem lintegral_clusterVol_eq_iSup_vol_diagonal (π : Sym2 V → unitInterval)
    (A : ℕ → Finset V) (hmono : Monotone fun n => (A n : Set V))
    (hcover : Covers fun n => (A n : Set V)) (u : V) :
    (∫⁻ ω, clusterVol ω u ∂(edgeMeasure π)) =
      ⨆ n, ∫⁻ ω, vol (A n : Set V) ω u (A n) ∂(edgeMeasure π) := by
  have hpt : ∀ ω : Config V, clusterVol ω u =
      ⨆ n, vol (A n : Set V) ω u (A n) := fun ω =>
    clusterVol_eq_iSup_vol_diagonal A hmono hcover ω u
  simp only [hpt]
  rw [lintegral_iSup]
  · intro n
    exact measurable_vol (A n : Set V) u (A n)
  · intro m n hmn ω
    exact (vol_mono (hmono hmn) ω u (A m)).trans (vol_mono_window (hmono hmn))

/-- The finite-subgraph expectations increase to the infinite-lattice expectation. -/
theorem tendsto_lintegral_vol_diagonal (π : Sym2 V → unitInterval)
    (A : ℕ → Finset V) (hmono : Monotone fun n => (A n : Set V))
    (hcover : Covers fun n => (A n : Set V)) (u : V) :
    Tendsto (fun n => ∫⁻ ω, vol (A n : Set V) ω u (A n) ∂(edgeMeasure π)) atTop
      (𝓝 (∫⁻ ω, clusterVol ω u ∂(edgeMeasure π))) := by
  rw [lintegral_clusterVol_eq_iSup_vol_diagonal π A hmono hcover u]
  exact tendsto_atTop_iSup fun m n hmn => lintegral_mono fun ω =>
    (vol_mono (hmono hmn) ω u (A m)).trans (vol_mono_window (hmono hmn))

/-- The restricted expectation is literally an expectation under the finite independent-edge
law on the internal edges of the vertex set. -/
theorem lintegral_vol_eq_finiteEdgeLaw (π : Sym2 V → unitInterval)
    (A : Finset V) (u : V) (W : Finset V) :
    (∫⁻ ω, vol (A : Set V) ω u W ∂(edgeMeasure π)) =
      ∫⁻ f, vol (A : Set V) (extendEdge (edgeSetIn A) f) u W
        ∂(Percolation.edgeLaw (fun e : ↑(edgeSetIn A) => π (e : Sym2 V))) := by
  classical
  calc (∫⁻ ω, vol (A : Set V) ω u W ∂(edgeMeasure π))
      = ∫⁻ ω, vol (A : Set V)
          (extendEdge (edgeSetIn A) (restrictEdge (edgeSetIn A) ω)) u W
          ∂(edgeMeasure π) :=
        lintegral_congr fun ω => vol_extendEdge_restrictEdge A ω u W
    _ = ∫⁻ f, vol (A : Set V) (extendEdge (edgeSetIn A) f) u W
          ∂(Measure.map (restrictEdge (V := V) (edgeSetIn A)) (edgeMeasure π)) :=
        (lintegral_map (μ := edgeMeasure π)
          (f := fun f : Set ↑(edgeSetIn A) =>
            vol (A : Set V) (extendEdge (edgeSetIn A) f) u W)
          (g := restrictEdge (V := V) (edgeSetIn A))
          Measurable.of_discrete (measurable_restrictEdge (edgeSetIn A))).symm
    _ = _ := by rw [map_restrictEdge_edgeMeasure]

/-- **Combined finite/infinite-lattice comparison.**  Every approximating expectation is
written under its own finite product Bernoulli law. -/
theorem lintegral_clusterVol_eq_iSup_finiteEdgeLaw (π : Sym2 V → unitInterval)
    (A : ℕ → Finset V) (hmono : Monotone fun n => (A n : Set V))
    (hcover : Covers fun n => (A n : Set V)) (u : V) :
    (∫⁻ ω, clusterVol ω u ∂(edgeMeasure π)) = ⨆ n, ∫⁻ f,
      vol (A n : Set V) (extendEdge (edgeSetIn (A n)) f) u (A n)
      ∂(Percolation.edgeLaw (fun e : ↑(edgeSetIn (A n)) => π (e : Sym2 V))) := by
  rw [lintegral_clusterVol_eq_iSup_vol_diagonal π A hmono hcover u]
  exact iSup_congr fun n => lintegral_vol_eq_finiteEdgeLaw π (A n) u (A n)

/-- Finiteness of the infinite-lattice mean is exactly a finite bound uniform over the
finite-subgraph expectations. -/
theorem lintegral_clusterVol_ne_top_iff_uniform_vol (π : Sym2 V → unitInterval)
    (A : ℕ → Finset V) (hmono : Monotone fun n => (A n : Set V))
    (hcover : Covers fun n => (A n : Set V)) (u : V) :
    (∫⁻ ω, clusterVol ω u ∂(edgeMeasure π)) ≠ ⊤ ↔
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n,
        (∫⁻ ω, vol (A n : Set V) ω u (A n) ∂(edgeMeasure π)) ≤ C := by
  rw [lintegral_clusterVol_eq_iSup_vol_diagonal π A hmono hcover u]
  constructor
  · intro h
    exact ⟨_, h, fun n => le_iSup
      (fun n => ∫⁻ ω, vol (A n : Set V) ω u (A n) ∂(edgeMeasure π)) n⟩
  · rintro ⟨C, hC, hle⟩
    exact ne_top_of_le_ne_top hC (ciSup_le hle)

end PercLib.CriticalLRP.Exhaustion

namespace PercLib.CriticalLRP.Orchestration

open PercLib.CriticalLRP PercLib.CriticalLRP.FiniteVolume

namespace SourceModelData

variable (M : SourceModelData)

/-- The uncut mean on the source model is exhausted by the induced-subgraph means. -/
theorem uncutMean_eq_iSup_exhaustion (β : ℝ≥0) (A : ℕ → Finset M.V)
    (hmono : Monotone fun n => (A n : Set M.V))
    (hcover : Exhaustion.Covers fun n => (A n : Set M.V)) :
    M.uncutMean β = ⨆ n, ∫⁻ ω, Exhaustion.vol (A n : Set M.V) ω 0 (A n) ∂(M.law β) := by
  rw [SourceModelData.uncutMean, SourceModelData.law, longRangeMeasure]
  exact Exhaustion.lintegral_clusterVol_eq_iSup_vol_diagonal
    (bernoulliEdgeProb M.kernel M.kernel_nonneg β) A hmono hcover 0

/-- The source-model uncut mean is the supremum of expectations under the actual finite
product laws of the induced subgraphs. -/
theorem uncutMean_eq_iSup_subgraph_finiteLaw (β : ℝ≥0) (A : ℕ → Finset M.V)
    (hmono : Monotone fun n => (A n : Set M.V))
    (hcover : Exhaustion.Covers fun n => (A n : Set M.V)) :
    M.uncutMean β = ⨆ n, ∫⁻ f, Exhaustion.vol (A n : Set M.V)
      (Exhaustion.extendEdge (Exhaustion.edgeSetIn (A n)) f) 0 (A n)
      ∂(Percolation.edgeLaw (fun e : ↑(Exhaustion.edgeSetIn (A n)) =>
        bernoulliEdgeProb M.kernel M.kernel_nonneg β (e : Sym2 M.V))) := by
  rw [SourceModelData.uncutMean, SourceModelData.law, longRangeMeasure]
  exact Exhaustion.lintegral_clusterVol_eq_iSup_finiteEdgeLaw
    (bernoulliEdgeProb M.kernel M.kernel_nonneg β) A hmono hcover 0

/-- On the canonical lattice, ordinary centred boxes exhaust the uncut mean by actual
induced-subgraph means, not by unrestricted window volumes. -/
theorem uncutMean_eq_iSup_box_subgraph (β : ℝ≥0) :
    M.uncutMean β = ⨆ n : ℕ, ∫⁻ ω,
      Exhaustion.vol (box M.d n : Set M.V) ω 0 (box M.d n) ∂(M.law β) := by
  apply uncutMean_eq_iSup_exhaustion
  · intro m n hmn
    exact box_mono hmn
  · intro s
    exact Hvol.box_cofinal s

/-- Finite uncut mean is equivalent to a single finite bound on every induced-box mean.
Each individual induced-box expectation is finite automatically; the content is uniformity. -/
theorem uncutMean_ne_top_iff_uniform_box_subgraph (β : ℝ≥0) :
    M.uncutMean β ≠ ⊤ ↔ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n : ℕ,
      (∫⁻ ω, Exhaustion.vol (box M.d n : Set M.V) ω 0 (box M.d n) ∂(M.law β)) ≤ C := by
  rw [SourceModelData.uncutMean, SourceModelData.law, longRangeMeasure]
  apply Exhaustion.lintegral_clusterVol_ne_top_iff_uniform_vol
  · intro m n hmn
    exact box_mono hmn
  · intro s
    exact Hvol.box_cofinal s

/-- The induced-box means increase to the uncut mean on the canonical lattice. -/
theorem tendsto_box_subgraph_mean (β : ℝ≥0) :
    Tendsto (fun n : ℕ => ∫⁻ ω,
      Exhaustion.vol (box M.d n : Set M.V) ω 0 (box M.d n) ∂(M.law β)) atTop
      (𝓝 (M.uncutMean β)) := by
  rw [uncutMean_eq_iSup_box_subgraph]
  exact tendsto_atTop_iSup fun m n hmn => lintegral_mono fun ω =>
    (Exhaustion.vol_mono (box_mono hmn) ω 0 (box M.d m)).trans
      (Exhaustion.vol_mono_window (box_mono hmn))

end SourceModelData

end PercLib.CriticalLRP.Orchestration

#print axioms PercLib.CriticalLRP.Exhaustion.measurableSet_pathIn
#print axioms PercLib.CriticalLRP.Exhaustion.measurable_vol
#print axioms PercLib.CriticalLRP.Exhaustion.volFull_eq_iSup_vol
#print axioms PercLib.CriticalLRP.Exhaustion.clusterVol_eq_iSup_vol_diagonal
#print axioms PercLib.CriticalLRP.Exhaustion.lintegral_clusterVol_eq_iSup_vol_diagonal
#print axioms PercLib.CriticalLRP.Exhaustion.tendsto_lintegral_vol_diagonal
#print axioms PercLib.CriticalLRP.Exhaustion.lintegral_vol_eq_finiteEdgeLaw
#print axioms PercLib.CriticalLRP.Exhaustion.lintegral_clusterVol_eq_iSup_finiteEdgeLaw
#print axioms PercLib.CriticalLRP.Exhaustion.lintegral_clusterVol_ne_top_iff_uniform_vol
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.uncutMean_eq_iSup_exhaustion
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.uncutMean_eq_iSup_subgraph_finiteLaw
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.uncutMean_eq_iSup_box_subgraph
#print axioms
  PercLib.CriticalLRP.Orchestration.SourceModelData.uncutMean_ne_top_iff_uniform_box_subgraph
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.tendsto_box_subgraph_mean
