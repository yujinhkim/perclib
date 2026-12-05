module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57HydroMixed.Holder

/-! # The finite window diagrams used by marginal I.5.7 -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators Asymptotics

namespace PercLib.CriticalLRP.I57CaseFour

open PercLib.CriticalLRP Orchestration

/-- Exact finite-witness identity for the second moment of cluster volume in a
finite ball. The right side is the unweighted sum appearing after the first
Hölder step in the source proof. -/
theorem interSecond_eq_sum_measure_threePoint (M : SourceModelData) (r : ℝ) :
    Analysis.I420Case2.interSecond M r =
      ∑ y ∈ (M.finite_ball r).toFinset, ∑ z ∈ (M.finite_ball r).toFinset,
        M.cutLaw r (connSet (0 : M.V) y ∩ connSet (0 : M.V) z) := by
  let B : Finset M.V := (M.finite_ball r).toFinset
  let A : Config M.V → M.V → ℝ≥0∞ := fun ω y =>
    ((cluster ω (0 : M.V)) ∩ (B : Set M.V)).indicator (fun _ => (1 : ℝ≥0∞)) y
  have hB : (B : Set M.V) = M.ball r := (M.finite_ball r).coe_toFinset
  have hvol (ω : Config M.V) : Analysis.I420Case2.interVol M r ω =
      ∑ y ∈ B, A ω y := by
    rw [Analysis.I420Case2.interVol, clusterVolIn_eq_tsum, ← hB]
    change (∑' y : M.V, A ω y) = ∑ y ∈ B, A ω y
    apply tsum_eq_sum (s := B)
    intro y hy
    simp [A, hy]
  have hterm (ω : Config M.V) {y z : M.V} (hy : y ∈ B) (hz : z ∈ B) :
      A ω y * A ω z = (connSet (0 : M.V) y ∩ connSet (0 : M.V) z).indicator
        (fun _ => (1 : ℝ≥0∞)) ω := by
    by_cases hyK : y ∈ cluster ω (0 : M.V)
    · have hyC : Connects ω (0 : M.V) y :=
        (mem_cluster_iff (v := (0 : M.V)) (w := y)).mp hyK
      by_cases hzK : z ∈ cluster ω (0 : M.V)
      · have hzC : Connects ω (0 : M.V) z :=
          (mem_cluster_iff (v := (0 : M.V)) (w := z)).mp hzK
        have hmem : ω ∈ connSet (0 : M.V) y ∩ connSet (0 : M.V) z := ⟨hyC, hzC⟩
        rw [Set.indicator_of_mem hmem]
        simp [A, hy, hz, hyK, hzK]
      · have hzC : ¬ Connects ω (0 : M.V) z := fun h =>
          hzK ((mem_cluster_iff (v := (0 : M.V)) (w := z)).mpr h)
        have hnmem : ω ∉ connSet (0 : M.V) y ∩ connSet (0 : M.V) z := fun h => hzC h.2
        rw [Set.indicator_of_notMem hnmem]
        simp [A, hy, hz, hyK, hzK]
    · have hyC : ¬ Connects ω (0 : M.V) y := fun h =>
        hyK ((mem_cluster_iff (v := (0 : M.V)) (w := y)).mpr h)
      have hnmem : ω ∉ connSet (0 : M.V) y ∩ connSet (0 : M.V) z := fun h => hyC h.1
      rw [Set.indicator_of_notMem hnmem]
      simp [A, hy, hyK]
  have hmeas (y z : M.V) (hy : y ∈ B) (hz : z ∈ B) :
      Measurable (fun ω => A ω y * A ω z) := by
    have heq : (fun ω => A ω y * A ω z) = fun ω =>
        (connSet (0 : M.V) y ∩ connSet (0 : M.V) z).indicator
          (fun _ => (1 : ℝ≥0∞)) ω := funext (fun ω => hterm ω hy hz)
    rw [heq]
    exact measurable_const.indicator ((measurableSet_connSet (0 : M.V) y).inter
      (measurableSet_connSet (0 : M.V) z))
  rw [Analysis.I420Case2.interSecond]
  change (∫⁻ ω, (Analysis.I420Case2.interVol M r ω) ^ 2 ∂(M.cutLaw r)) = _
  simp_rw [hvol, pow_two, Finset.sum_mul_sum]
  rw [lintegral_finsetSum]
  · apply Finset.sum_congr rfl
    intro y hy
    rw [lintegral_finsetSum]
    · apply Finset.sum_congr rfl
      intro z hz
      rw [lintegral_congr (fun ω => hterm ω hy hz),
        lintegral_indicator_const ((measurableSet_connSet (0 : M.V) y).inter
          (measurableSet_connSet (0 : M.V) z)) (1 : ℝ≥0∞)]
      simp only [one_mul]
    · intro z hz
      exact hmeas y z hy hz
  · intro y hy
    exact Finset.measurable_sum B (fun z hz => hmeas y z hy hz)

/-- All three residual two-point window sums have the same upper bound
`|B_r| χ_r`. The three choices are `τ(y,z)`, `τ(0,y)`, and `τ(0,z)`. -/
theorem sum_twoPoint_window_le (M : SourceModelData) (r : ℝ) :
    (∑ y ∈ (M.finite_ball r).toFinset, ∑ z ∈ (M.finite_ball r).toFinset,
      M.cutTwoPointE r y z) ≤
      ((M.finite_ball r).toFinset.card : ℝ≥0∞) * M.cutMoment 1 r := by
  let B : Finset M.V := (M.finite_ball r).toFinset
  have hrow (y : M.V) : (∑ z ∈ B, M.cutTwoPointE r y z) ≤ M.cutMoment 1 r := by
    have htrans : ∀ z : M.V, M.cutTwoPointE r y z = M.cutTwoPointE r 0 (z - y) := by
      intro z
      exact twoPointFunction_eq_origin (KernelPower.cutKernel_shift M r)
        (M.cutKernel_nonneg r) M.betaCrit y z
    calc
      ∑ z ∈ B, M.cutTwoPointE r y z = ∑ z ∈ B, M.cutTwoPointE r 0 (z - y) :=
        Finset.sum_congr rfl (fun z hz => htrans z)
      _ ≤ ∑' z : M.V, M.cutTwoPointE r 0 z := by
        let e : M.V ≃ M.V := Equiv.addRight (-y)
        have hsum : ∑ z ∈ B, M.cutTwoPointE r 0 (z - y) =
            ∑ z ∈ B.map e.toEmbedding, M.cutTwoPointE r 0 z := by
          rw [Finset.sum_map]
          apply Finset.sum_congr rfl
          intro z hz
          simp [e, sub_eq_add_neg]
        rw [hsum]
        exact ENNReal.sum_le_tsum (B.map e.toEmbedding)
      _ = M.cutMoment 1 r := by
        rw [M.tsum_cutTwoPointE_eq_cutMassAt, M.cutMassAt_zero_eq_cutMoment]
  calc
    _ ≤ ∑ y ∈ B, M.cutMoment 1 r := Finset.sum_le_sum (fun y hy => hrow y)
    _ = (B.card : ℝ≥0∞) * M.cutMoment 1 r := by simp

/-- The second residual window sum, with the origin in the first coordinate. -/
theorem sum_origin_left_window_le (M : SourceModelData) (r : ℝ) :
    (∑ y ∈ (M.finite_ball r).toFinset, ∑ z ∈ (M.finite_ball r).toFinset,
      M.cutTwoPointE r 0 y) ≤
      ((M.finite_ball r).toFinset.card : ℝ≥0∞) * M.cutMoment 1 r := by
  let B : Finset M.V := (M.finite_ball r).toFinset
  calc
    _ = (B.card : ℝ≥0∞) * ∑ y ∈ B, M.cutTwoPointE r 0 y := by
      change (∑ y ∈ B, ∑ z ∈ B, M.cutTwoPointE r 0 y) = _
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ (B.card : ℝ≥0∞) * ∑' y : M.V, M.cutTwoPointE r 0 y := by
      gcongr
      exact ENNReal.sum_le_tsum B
    _ = (B.card : ℝ≥0∞) * M.cutMoment 1 r := by
      rw [M.tsum_cutTwoPointE_eq_cutMassAt, M.cutMassAt_zero_eq_cutMoment]

end PercLib.CriticalLRP.I57CaseFour

namespace PercLib.CriticalLRP.I57CaseFour

open PercLib.CriticalLRP Orchestration

/-- The third residual window sum, with the origin in the second coordinate. -/
theorem sum_origin_right_window_le (M : SourceModelData) (r : ℝ) :
    (∑ y ∈ (M.finite_ball r).toFinset, ∑ z ∈ (M.finite_ball r).toFinset,
      M.cutTwoPointE r 0 z) ≤
      ((M.finite_ball r).toFinset.card : ℝ≥0∞) * M.cutMoment 1 r := by
  let B : Finset M.V := (M.finite_ball r).toFinset
  calc
    _ ≤ ∑ y ∈ B, M.cutMoment 1 r := by
      apply Finset.sum_le_sum
      intro y hy
      exact (ENNReal.sum_le_tsum B).trans_eq (by
        rw [M.tsum_cutTwoPointE_eq_cutMassAt, M.cutMassAt_zero_eq_cutMoment])
    _ = (B.card : ℝ≥0∞) * M.cutMoment 1 r := by simp

/-- Hölder for any of the three residual window diagrams, followed by the
common `|B_r|χ_r` estimate. -/
theorem windowDiagram_le_of_sum_twoPoint_le (M : SourceModelData) (r : ℝ)
    (A : M.V → M.V → ℝ≥0∞)
    (hA : (∑ y ∈ (M.finite_ball r).toFinset, ∑ z ∈ (M.finite_ball r).toFinset,
      A y z) ≤ ((M.finite_ball r).toFinset.card : ℝ≥0∞) * M.cutMoment 1 r) :
    (∑ y ∈ (M.finite_ball r).toFinset, ∑ z ∈ (M.finite_ball r).toFinset,
      (M.cutLaw r (connSet (0 : M.V) y ∩ connSet (0 : M.V) z)) ^ (1 / 2 : ℝ) *
        A y z ^ (1 / 4 : ℝ)) ≤
      (Analysis.I420Case2.interSecond M r) ^ (1 / 2 : ℝ) *
        ((((M.finite_ball r).toFinset.card : ℝ≥0∞) * M.cutMoment 1 r) ^ (1 / 4 : ℝ) *
          (((M.finite_ball r).toFinset.card : ℝ≥0∞) *
            (M.finite_ball r).toFinset.card) ^ (1 / 4 : ℝ)) := by
  let B : Finset M.V := (M.finite_ball r).toFinset
  change (∑ y ∈ B, ∑ z ∈ B,
    (M.cutLaw r (connSet (0 : M.V) y ∩ connSet (0 : M.V) z)) ^ (1 / 2 : ℝ) *
      A y z ^ (1 / 4 : ℝ)) ≤ _
  have h := sum_rpow_half_mul_quarter_le (s := B ×ˢ B)
    (fun yz => M.cutLaw r (connSet (0 : M.V) yz.1 ∩ connSet (0 : M.V) yz.2))
    (fun yz => A yz.1 yz.2)
  simp only [Finset.sum_product, Finset.card_product, Nat.cast_mul] at h
  calc
    _ ≤ (∑ y ∈ B, ∑ z ∈ B,
        M.cutLaw r (connSet (0 : M.V) y ∩ connSet (0 : M.V) z)) ^ (1 / 2 : ℝ) *
        ((∑ y ∈ B, ∑ z ∈ B, A y z) ^ (1 / 4 : ℝ) *
          ((B.card : ℝ≥0∞) * B.card) ^ (1 / 4 : ℝ)) := h
    _ ≤ (Analysis.I420Case2.interSecond M r) ^ (1 / 2 : ℝ) *
        (((B.card : ℝ≥0∞) * M.cutMoment 1 r) ^ (1 / 4 : ℝ) *
          ((B.card : ℝ≥0∞) * B.card) ^ (1 / 4 : ℝ)) := by
      rw [← interSecond_eq_sum_measure_threePoint M r]
      gcongr

end PercLib.CriticalLRP.I57CaseFour
