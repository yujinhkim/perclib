/-
Integrated from `.ultramath/smx9u3mr3/m4/src/I528M4/Real.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Imported from the reviewed smx9u3mr3 packet; remaining source inputs stay explicit.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I528.SourceAssembly.Pivot

/-! # Honest signed observables and spatial-window convergence -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open MeasureTheory Measure Filter Finset
open scoped BigOperators ENNReal NNReal Topology

namespace PercLib.CriticalLRP.I528

open PercLib.CriticalLRP

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Countable V] {n : ℕ}

/-- On a finite cluster the real ordered product is exactly the finite product
used in the old/restored partition formula. -/
theorem clusterProductReal_eq_finiteWeightSum_of_finite (q : Fin n → V → ℝ)
    (o : V) {ω : Config V} (hK : (cluster ω o).Finite) :
    clusterProductReal q o ω = finiteWeightSum q hK.toFinset := by
  classical
  unfold clusterProductReal
  rw [tsum_eq_sum (s := Fintype.piFinset (fun _ : Fin n => hK.toFinset)) ?_]
  · rw [finiteWeightSum_eq_sum_pi]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Fintype.mem_piFinset] at hx
    have hx' : ∀ i, x i ∈ cluster ω o := fun i => hK.mem_toFinset.mp (hx i)
    simp [hx']
  · intro x hx
    simp only [Fintype.mem_piFinset] at hx
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    rw [ite_eq_right]
    intro hxi
    exact hi (hK.mem_toFinset.mpr (hxi i))

/-- On a finite cluster the signed single spatial weight is the corresponding
ordinary finite sum. -/
theorem clusterSpatialReal_eq_sum_of_finite (q : V → ℝ) (o : V)
    {ω : Config V} (hK : (cluster ω o).Finite) :
    clusterSpatialReal q o ω = ∑ x ∈ hK.toFinset, q x := by
  unfold clusterSpatialReal
  rw [tsum_eq_sum (s := hK.toFinset) ?_]
  · apply Finset.sum_congr rfl
    intro x hx
    exact Set.indicator_of_mem (hK.mem_toFinset.mp hx) q
  · intro x hx
    exact Set.indicator_of_notMem (fun hc => hx (hK.mem_toFinset.mpr hc)) q

/-- Vertex-exhausting truncations converge to the signed ordered product on
 every finite cluster. -/
theorem tendsto_clusterWeightTrunc_of_finite (A : ℕ → Finset V)
    (hAmono : Monotone A) (hA : ∀ x : V, ∃ k, x ∈ A k)
    (q : Fin n → V → ℝ) (o : V) {ω : Config V}
    (hK : (cluster ω o).Finite) :
    Tendsto (fun k => clusterWeightTrunc q o (A k) ω) atTop
      (𝓝 (clusterProductReal q o ω)) := by
  rw [clusterProductReal_eq_finiteWeightSum_of_finite q o hK]
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨K, hKsub⟩ := exists_finset_subset_of_exhausting hAmono hA hK.toFinset
  filter_upwards [eventually_ge_atTop K] with k hk
  have hset : truncatedCluster o (A k) ω = hK.toFinset := by
    ext x
    simp only [truncatedCluster, Finset.mem_filter]
    constructor
    · intro hx
      exact hK.mem_toFinset.mpr hx.2
    · intro hx
      have hxK := hK.mem_toFinset.mp hx
      exact ⟨hKsub.trans (hAmono hk) hx, hxK⟩
  rw [clusterWeightTrunc_eq_finiteWeightSum, hset]

/-- Vertex-exhausting truncations of the rooted product converge on every
finite cluster. -/
theorem tendsto_rootedClusterProductTrunc_of_finite (A : ℕ → Finset V)
    (hAmono : Monotone A) (hA : ∀ x : V, ∃ k, x ∈ A k)
    (root : V → ℝ) (q : Fin n → V → ℝ) (o : V) {ω : Config V}
    (hK : (cluster ω o).Finite) :
    Tendsto (fun k => rootedClusterProductTrunc root q o (A k) ω) atTop
      (𝓝 (rootedClusterProductReal root q o ω)) := by
  unfold rootedClusterProductTrunc rootedClusterProductReal
  rw [clusterSpatialReal_eq_sum_of_finite root o hK]
  exact (tendsto_sMomentTrunc_of_finite hAmono hA root o hK).mul
    (tendsto_clusterWeightTrunc_of_finite A hAmono hA q o hK)

/-- Finite-cluster support gives almost-everywhere strong measurability of the
real ordered product through its measurable spatial truncations. -/
theorem aestronglyMeasurable_clusterProductReal (μ : Measure (Config V))
    (A : ℕ → Finset V) (hAmono : Monotone A) (hA : ∀ x : V, ∃ k, x ∈ A k)
    (q : Fin n → V → ℝ) (o : V)
    (hfinite : ∀ᵐ ω ∂μ, (cluster ω o).Finite) :
    AEStronglyMeasurable (clusterProductReal q o) μ := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun k => (measurable_clusterWeightTrunc q o (A k)).aestronglyMeasurable) ?_
  filter_upwards [hfinite] with ω hK
  exact tendsto_clusterWeightTrunc_of_finite A hAmono hA q o hK

/-- Dominated passage from the bounded spatial-window expectations to the
expectation of the honest signed untruncated ordered product. -/
theorem tendsto_integral_clusterWeightTrunc (μ : Measure (Config V))
    (A : ℕ → Finset V) (hAmono : Monotone A) (hA : ∀ x : V, ∃ k, x ∈ A k)
    (q : Fin n → V → ℝ) (o : V)
    (hfinite : ∀ᵐ ω ∂μ, (cluster ω o).Finite)
    {G : Config V → ℝ} (hG : Integrable G μ)
    (hbound : ∀ k ω, ‖clusterWeightTrunc q o (A k) ω‖ ≤ G ω) :
    Tendsto (fun k => ∫ ω, clusterWeightTrunc q o (A k) ω ∂μ) atTop
      (𝓝 (∫ ω, clusterProductReal q o ω ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun k ω => clusterWeightTrunc q o (A k) ω)
    (f := fun ω => clusterProductReal q o ω) (bound := G)
    (fun k => (measurable_clusterWeightTrunc q o (A k)).aestronglyMeasurable)
    hG (fun k => Filter.Eventually.of_forall (hbound k)) ?_
  filter_upwards [hfinite] with ω hK
  exact tendsto_clusterWeightTrunc_of_finite A hAmono hA q o hK

/-- The rooted version of dominated spatial-window convergence. -/
theorem tendsto_integral_rootedClusterProductTrunc (μ : Measure (Config V))
    (A : ℕ → Finset V) (hAmono : Monotone A) (hA : ∀ x : V, ∃ k, x ∈ A k)
    (root : V → ℝ) (q : Fin n → V → ℝ) (o : V)
    (hfinite : ∀ᵐ ω ∂μ, (cluster ω o).Finite)
    {G : Config V → ℝ} (hG : Integrable G μ)
    (hbound : ∀ k ω, ‖rootedClusterProductTrunc root q o (A k) ω‖ ≤ G ω) :
    Tendsto (fun k => ∫ ω, rootedClusterProductTrunc root q o (A k) ω ∂μ) atTop
      (𝓝 (∫ ω, rootedClusterProductReal root q o ω ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun k ω => rootedClusterProductTrunc root q o (A k) ω)
    (f := fun ω => rootedClusterProductReal root q o ω) (bound := G)
    (fun k => ((measurable_sMomentTrunc root o (A k)).mul
      (measurable_clusterWeightTrunc q o (A k))).aestronglyMeasurable)
    hG (fun k => Filter.Eventually.of_forall (hbound k)) ?_
  filter_upwards [hfinite] with ω hK
  exact tendsto_rootedClusterProductTrunc_of_finite A hAmono hA root q o hK

end PercLib.CriticalLRP.I528

#print axioms PercLib.CriticalLRP.I528.clusterProductReal_eq_finiteWeightSum_of_finite
#print axioms PercLib.CriticalLRP.I528.tendsto_clusterWeightTrunc_of_finite
#print axioms PercLib.CriticalLRP.I528.aestronglyMeasurable_clusterProductReal
#print axioms PercLib.CriticalLRP.I528.tendsto_integral_clusterWeightTrunc
#print axioms PercLib.CriticalLRP.I528.tendsto_integral_rootedClusterProductTrunc
