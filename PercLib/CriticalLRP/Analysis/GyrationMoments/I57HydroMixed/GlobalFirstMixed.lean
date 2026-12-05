module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57Case1Mixed.Basic

/-! # The two-point weighted tree-graph estimate used for residual four-point diagrams -/

set_option autoImplicit false
set_option linter.style.longLine false

@[expose] public section

noncomputable section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal BigOperators Topology

namespace PercLib.CriticalLRP.I57CaseFour

open PercLib.CriticalLRP Orchestration I59

/-- The actual first directional moment times one further independent cluster
point is bounded by `4 χ² F_u`, the `n=2` specialization of the genuine
weighted tree-graph inequality I.5.9. -/
theorem clusterVol_mul_spatialMomentENN_le_four (M : SourceModelData) (r : ℝ)
    (u : Fin M.d → ℝ) :
    (∫⁻ ω, clusterVol ω (0 : M.V) *
        spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
      ∂(M.cutLaw r)) ≤
      4 * (M.cutMoment 1 r) ^ 2 * M2.displacementMoment M 1 r u := by
  let π := M.cutProbAt M.betaCrit r
  let k : M.V → M.V → ℝ≥0∞ := fun a b => edgeMeasure π (connSet a b)
  let T : M.V → ℝ≥0∞ := fun y => k 0 y
  have hk : ∀ a b, k a b = T (b - a) := by
    intro a b
    exact twoPointFunction_eq_origin (KernelPower.cutKernel_shift M r)
      (M.cutKernel_nonneg r) M.betaCrit a b
  have hper : ∀ y, T (y - 0) = T y := by
    intro y
    exact (hk 0 y).symm
  have hprob : ∀ a b, edgeMeasure π (connSet a b) = k a b := fun _ _ => rfl
  have hπ : ∀ e, π e < 1 := by
    intro e
    exact bernoulliEdgeProb_lt_one (M.cutKernel_nonneg r) M.betaCrit e
  have h := weighted_labelled_sum_le π hπ 0 k T hk hper hprob
    (n := 2) (by norm_num) ![0, (2 : ℝ)]
    (fun i y => |latticeDot y (![0, u] i)|)
    (by intro i; fin_cases i <;> norm_num)
    (fun i y => abs_nonneg _) (fun i => by fin_cases i <;> simp)
    (fun i a b => by fin_cases i <;> simp [abs_latticeDot_add_le])
  norm_num [Fin.prod_univ_two, Fin.sum_univ_two, Real.rpow_two,
    sq_abs, VolumeMoments.M] at h
  have hmean : (∑' y, T y) = M.cutMoment 1 r := by
    change I417.meanVol (M.cutProbAt M.betaCrit r) 0 = M.cutMoment 1 r
    rw [I417.meanVol, I417.tsum_connSet_eq_lintegral, SourceModelData.cutMoment,
      SourceModelData.cutLaw, longRangeMeasure]
    simp only [pow_one]
    rfl
  have hT (y : M.V) : T y = M.cutTwoPointE r (0 : M.V) y := rfl
  have hsup : (Finset.univ.sup fun i : Fin 2 => ∑' y : M.V,
      ENNReal.ofReal (latticeDot y (![0, u] i) ^ 2) * T y) =
      M2.displacementMoment M 1 r u := by
    rw [M2.displacementMoment_eq_tsum]
    apply le_antisymm
    · apply Finset.sup_le
      intro i hi
      fin_cases i <;>
        simp [hT, M2.cutTwoPointE_eq_production, latticeDot, M2.dot, toVec, mul_comm]
    · have hle := Finset.le_sup (f := fun i : Fin 2 => ∑' y : M.V,
        ENNReal.ofReal (latticeDot y (![0, u] i) ^ 2) * T y)
        (Finset.mem_univ (1 : Fin 2))
      simpa [hT, M2.cutTwoPointE_eq_production, latticeDot, M2.dot, toVec, mul_comm] using hle
  rw [hmean, hsup, ← lintegral_clusterWeightedSum] at h
  have hvol (ω : Config M.V) : Percolation.cardFun (cluster ω (0 : M.V)) =
      clusterVol ω (0 : M.V) := cardFun_cluster_eq_clusterVol' M ω 0
  have hsp (ω : Config M.V) :
      clusterSpatialSum (fun y => ENNReal.ofReal (latticeDot y u ^ 2)) 0 ω =
        spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) 0 ω := by
    unfold clusterSpatialSum spatialMomentENN
    apply tsum_congr
    intro y
    by_cases hy : y ∈ cluster ω (0 : M.V) <;>
      simp [Set.indicator, hy, latticeDot, M2.dot, toVec, mul_comm]
  calc
    _ = ∫⁻ ω, clusterWeightedSum 0 (fun x : Fin 2 → M.V =>
        ENNReal.ofReal (latticeDot (x 1) u ^ 2)) ω ∂(M.cutLaw r) := by
      apply lintegral_congr
      intro ω
      rw [I527.clusterWeightedSum_single (0 : M.V) (1 : Fin 2)
        (fun y => ENNReal.ofReal (latticeDot y u ^ 2)) ω]
      rw [hvol, hsp]
      norm_num
    _ ≤ _ := h

end PercLib.CriticalLRP.I57CaseFour
