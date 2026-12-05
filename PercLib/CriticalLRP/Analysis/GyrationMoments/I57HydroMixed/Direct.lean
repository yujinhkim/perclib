module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57HydroMixed.Diagonal
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57HydroMixed.GlobalFirstMixed

/-! # Direct mixed-ratio reduction with one unrestricted volume label -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators Asymptotics

namespace PercLib.CriticalLRP.I57CaseFour

open PercLib.CriticalLRP Orchestration
open MeasureTheory PercLib.Probability PercLib.Percolation.Bond
open PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

/-- The actual mixed numerator expands with one global volume label, one
windowed volume label, and the absolute spatial weight. -/
theorem mixedSpatialNumerator_eq_weighted_fourPointSum (M : SourceModelData)
    (r : ℝ) (u : Fin M.d → ℝ) :
    (∫⁻ ω, clusterVol ω (0 : M.V) * clusterVolIn ω (0 : M.V) (M.ball r) *
        spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
      ∂(M.cutLaw r)) =
      ∑' y : M.V, ∑ z ∈ (M.finite_ball r).toFinset,
        ∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) := by
  let B : Finset M.V := (M.finite_ball r).toFinset
  let I : Config M.V → M.V → ℝ≥0∞ := fun ω y =>
    (cluster ω (0 : M.V)).indicator (fun _ => (1 : ℝ≥0∞)) y
  let J : Config M.V → M.V → ℝ≥0∞ := fun ω z =>
    ((cluster ω (0 : M.V)) ∩ (B : Set M.V)).indicator (fun _ => (1 : ℝ≥0∞)) z
  let L : Config M.V → M.V → ℝ≥0∞ := fun ω x =>
    (cluster ω (0 : M.V)).indicator
      (fun _ => ENNReal.ofReal (M2.dot (toVec x) u ^ 2)) x
  have hB : (B : Set M.V) = M.ball r := (M.finite_ball r).coe_toFinset
  have hvol (ω : Config M.V) : clusterVol ω (0 : M.V) = ∑' y : M.V, I ω y := by
    rw [clusterVol_eq_tsum]
  have hwin (ω : Config M.V) : clusterVolIn ω (0 : M.V) (M.ball r) = ∑ z ∈ B, J ω z := by
    rw [clusterVolIn_eq_tsum, ← hB]
    change (∑' z : M.V, J ω z) = ∑ z ∈ B, J ω z
    apply tsum_eq_sum (s := B)
    intro z hz
    simp [J, hz]
  have hterm (ω : Config M.V) (y : M.V) {z : M.V} (hz : z ∈ B) (x : M.V) :
      I ω y * J ω z * L ω x =
        (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)).indicator
          (fun _ => ENNReal.ofReal (M2.dot (toVec x) u ^ 2)) ω := by
    by_cases hyK : y ∈ cluster ω (0 : M.V)
    · have hoy : Connects ω (0 : M.V) y := mem_cluster_iff.mp hyK
      by_cases hzK : z ∈ cluster ω (0 : M.V)
      · have hoz : Connects ω (0 : M.V) z := mem_cluster_iff.mp hzK
        by_cases hxK : x ∈ cluster ω (0 : M.V)
        · have hox : Connects ω (0 : M.V) x := mem_cluster_iff.mp hxK
          have hmem : ω ∈ jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V) := by
            apply mem_jointConn_of_root_connects (o := (0 : M.V)) (by simp)
            intro a ha
            simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.coe_singleton,
              Set.mem_singleton_iff] at ha
            rcases ha with rfl | rfl | rfl | rfl
            · exact connects_refl ω 0
            · exact hoy
            · exact hoz
            · exact hox
          rw [Set.indicator_of_mem hmem]
          simp [I, J, L, hz, hyK, hzK, hxK]
        · have hnmem : ω ∉ jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V) := by
            intro h
            exact hxK (mem_cluster_iff.mpr (h 0 (by simp) x (by simp)))
          rw [Set.indicator_of_notMem hnmem]
          simp [I, J, L, hyK, hzK, hxK]
      · have hnmem : ω ∉ jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V) := by
          intro h
          exact hzK (mem_cluster_iff.mpr (h 0 (by simp) z (by simp)))
        rw [Set.indicator_of_notMem hnmem]
        simp [I, J, L, hyK, hzK]
    · have hnmem : ω ∉ jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V) := by
        intro h
        exact hyK (mem_cluster_iff.mpr (h 0 (by simp) y (by simp)))
      rw [Set.indicator_of_notMem hnmem]
      simp [I, J, L, hyK]
  have hpoint (ω : Config M.V) :
      clusterVol ω (0 : M.V) * clusterVolIn ω (0 : M.V) (M.ball r) *
          spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω =
        ∑' y : M.V, ∑ z ∈ B, ∑' x : M.V,
          (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)).indicator
            (fun _ => ENNReal.ofReal (M2.dot (toVec x) u ^ 2)) ω := by
    calc
      _ = (∑' y : M.V, I ω y) * (∑ z ∈ B, J ω z) *
          spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω := by
          rw [hvol, hwin]
      _ = (∑' y : M.V, ∑ z ∈ B, I ω y * J ω z) *
          spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω := by
          congr 1
          rw [← ENNReal.tsum_mul_right]
          apply tsum_congr
          intro y
          rw [Finset.mul_sum]
      _ = ∑' y : M.V, ∑ z ∈ B, I ω y * J ω z *
          spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω := by
          rw [← ENNReal.tsum_mul_right]
          apply tsum_congr
          intro y
          rw [Finset.sum_mul]
      _ = ∑' y : M.V, ∑ z ∈ B, ∑' x : M.V, I ω y * J ω z * L ω x := by
          apply tsum_congr
          intro y
          apply Finset.sum_congr rfl
          intro z hz
          rw [spatialMomentENN, ← ENNReal.tsum_mul_left]
          rfl
      _ = _ := by
          apply tsum_congr
          intro y
          apply Finset.sum_congr rfl
          intro z hz
          exact tsum_congr (hterm ω y hz)
  rw [show (fun ω : Config M.V =>
      clusterVol ω (0 : M.V) * clusterVolIn ω (0 : M.V) (M.ball r) *
        spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω) = _ from
    funext hpoint]
  change (∫⁻ ω, ∑' y : M.V, ∑ z ∈ B, ∑' x : M.V,
    (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)).indicator
      (fun _ => ENNReal.ofReal (M2.dot (toVec x) u ^ 2)) ω ∂(M.cutLaw r)) = _
  have hmeas (y z x : M.V) : Measurable (fun ω : Config M.V =>
      (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)).indicator
        (fun _ => ENNReal.ofReal (M2.dot (toVec x) u ^ 2)) ω) :=
    measurable_const.indicator
      (Correlation.Gladkov.Higher.measurableSet_jointConn_finite (by simp))
  rw [lintegral_tsum]
  · apply tsum_congr
    intro y
    rw [lintegral_finsetSum]
    · apply Finset.sum_congr rfl
      intro z hz
      rw [lintegral_tsum]
      · apply tsum_congr
        intro x
        rw [lintegral_indicator_const
          (Correlation.Gladkov.Higher.measurableSet_jointConn_finite (by simp))
          (ENNReal.ofReal (M2.dot (toVec x) u ^ 2))]
      · intro x
        exact (hmeas y z x).aemeasurable
    · intro z hz
      exact Measurable.tsum (fun x => hmeas y z x)
  · intro y
    exact (Finset.measurable_sum B (fun z hz => Measurable.tsum (fun x => hmeas y z x))).aemeasurable

/-- Split the direct numerator into its all-pairwise-distinct part and its
coincident part. -/
theorem mixedSpatialNumerator_eq_distinct_add_diagonal (M : SourceModelData)
    (r : ℝ) (u : Fin M.d → ℝ) :
    (∫⁻ ω, clusterVol ω (0 : M.V) * clusterVolIn ω (0 : M.V) (M.ball r) *
        spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
      ∂(M.cutLaw r)) =
    (∑' y : M.V, ∑ z ∈ (M.finite_ball r).toFinset, ∑' x : M.V,
      if ((0 : M.V) ≠ y ∧ (0 : M.V) ≠ z ∧ (0 : M.V) ≠ x ∧
        y ≠ z ∧ y ≠ x ∧ z ≠ x) then
        ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0) +
    (∑' y : M.V, ∑ z ∈ (M.finite_ball r).toFinset, ∑' x : M.V,
      if ((0 : M.V) ≠ y ∧ (0 : M.V) ≠ z ∧ (0 : M.V) ≠ x ∧
        y ≠ z ∧ y ≠ x ∧ z ≠ x) then 0 else
        ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V))) := by
  rw [mixedSpatialNumerator_eq_weighted_fourPointSum]
  simp only [← Finset.sum_add_distrib, ← ENNReal.tsum_add]
  apply tsum_congr
  intro y
  apply Finset.sum_congr rfl
  intro z hz
  apply tsum_congr
  intro x
  by_cases h : ((0 : M.V) ≠ y ∧ (0 : M.V) ≠ z ∧ (0 : M.V) ≠ x ∧
    y ≠ z ∧ y ≠ x ∧ z ≠ x) <;> simp [h]

/-- Pointwise six-family cover of the coincident part of the direct numerator. -/
theorem mixed_direct_diagonal_cover (M : SourceModelData) (r : ℝ)
    (u : Fin M.d → ℝ) (y z x : M.V) :
    (if ((0 : M.V) ≠ y ∧ (0 : M.V) ≠ z ∧ (0 : M.V) ≠ x ∧
        y ≠ z ∧ y ≠ x ∧ z ≠ x) then 0 else
      ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
        M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V))) ≤
      (if y = z then ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
        M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0) +
      (if y = 0 then ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
        M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0) +
      (if z = 0 then ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
        M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0) +
      (if x = y then ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
        M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0) +
      (if x = z then ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
        M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0) +
      if x = 0 then ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
        M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0 := by
  classical
  by_cases hyz : y = z <;>
    by_cases hy0 : y = 0 <;>
      by_cases hz0 : z = 0 <;>
        by_cases hxy : x = y <;>
          by_cases hxz : x = z <;>
            by_cases hx0 : x = 0 <;>
              simp_all [eq_comm]


/-- The direct coincident sum is bounded by three copies of the one-ball
three-point diagram, the global first mixed moment, and the weighted
window-centre three-point diagram. -/
theorem mixed_direct_diagonal_le (M : SourceModelData) {r : ℝ} (hr : 0 ≤ r)
    (u : Fin M.d → ℝ) :
    (∑' y : M.V, ∑ z ∈ (M.finite_ball r).toFinset, ∑' x : M.V,
      if ((0 : M.V) ≠ y ∧ (0 : M.V) ≠ z ∧ (0 : M.V) ≠ x ∧
        y ≠ z ∧ y ≠ x ∧ z ≠ x) then 0 else
        ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V))) ≤
      3 * (∑ a ∈ (M.finite_ball r).toFinset, ∑' x : M.V,
        ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          M.cutLaw r (jointConn ({0, a, x} : Set M.V))) +
      (∑' y : M.V, ∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
        M.cutLaw r (jointConn ({0, y, x} : Set M.V))) +
      ∑ z ∈ (M.finite_ball r).toFinset, ∑' y : M.V,
        ENNReal.ofReal (M2.dot (toVec z) u ^ 2) *
          M.cutLaw r (jointConn ({0, y, z} : Set M.V)) := by
  classical
  let B : Finset M.V := (M.finite_ball r).toFinset
  let Q : M.V → M.V → M.V → ℝ≥0∞ := fun y z x =>
    ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
      M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V))
  let A : ℝ≥0∞ := ∑ a ∈ B, ∑' x : M.V,
    ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
      M.cutLaw r (jointConn ({0, a, x} : Set M.V))
  let G : ℝ≥0∞ := ∑' y : M.V, ∑' x : M.V,
    ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
      M.cutLaw r (jointConn ({0, y, x} : Set M.V))
  let R : ℝ≥0∞ := ∑ z ∈ B, ∑' y : M.V,
    ENNReal.ofReal (M2.dot (toVec z) u ^ 2) *
      M.cutLaw r (jointConn ({0, y, z} : Set M.V))
  have hzero : (0 : M.V) ∈ B := by
    have h := CaseTwo.zero_mem_ball M hr
    simpa [B] using h
  have hswap (f : M.V → M.V → ℝ≥0∞) :
      (∑' y : M.V, ∑ z ∈ B, f y z) = ∑ z ∈ B, ∑' y : M.V, f y z :=
    Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)
  have hyz : (∑' y : M.V, ∑ z ∈ B, ∑' x : M.V,
      if y = z then Q y z x else 0) = A := by
    rw [hswap]
    apply Finset.sum_congr rfl
    intro z hz
    rw [ENNReal.tsum_comm]
    apply tsum_congr
    intro x
    rw [tsum_eq_single z]
    · dsimp [A, Q]
      rw [show (↑({0, z, z, x} : Finset M.V) : Set M.V) = {0, z, x} by
        ext v; simp]
      simp
    · intro y hy
      simp [hy]
  have hy0 : (∑' y : M.V, ∑ z ∈ B, ∑' x : M.V,
      if y = 0 then Q y z x else 0) = A := by
    rw [hswap]
    apply Finset.sum_congr rfl
    intro z hz
    rw [ENNReal.tsum_comm]
    apply tsum_congr
    intro x
    rw [tsum_eq_single 0]
    · dsimp [A, Q]
      rw [show (↑({0, 0, z, x} : Finset M.V) : Set M.V) = {0, z, x} by
        ext v; simp]
      simp
    · intro y hy
      simp [hy]
  have hz0 : (∑' y : M.V, ∑ z ∈ B, ∑' x : M.V,
      if z = 0 then Q y z x else 0) = G := by
    rw [hswap, Finset.sum_eq_single 0]
    · dsimp [G, Q]
      apply tsum_congr
      intro y
      apply tsum_congr
      intro x
      rw [show (↑({0, y, 0, x} : Finset M.V) : Set M.V) = {0, y, x} by
        ext v; simp [or_comm, or_left_comm, or_assoc]]
      simp
    · intro z hz hne
      simp [hne]
    · intro h
      exact (h hzero).elim
  have hxy : (∑' y : M.V, ∑ z ∈ B, ∑' x : M.V,
      if x = y then Q y z x else 0) = A := by
    rw [hswap]
    apply Finset.sum_congr rfl
    intro z hz
    have hcomm : (∑' y : M.V, ∑' x : M.V, if x = y then Q y z x else 0) =
        ∑' x : M.V, ∑' y : M.V, if x = y then Q y z x else 0 :=
      ENNReal.tsum_comm
    rw [hcomm]
    apply tsum_congr
    intro x
    rw [tsum_eq_single x]
    · dsimp [A, Q]
      rw [show (↑({0, x, z, x} : Finset M.V) : Set M.V) = {0, z, x} by
        ext v; simp [or_comm, or_left_comm, or_assoc]]
      simp
    · intro y hy
      simp [Ne.symm hy]
  have hxz : (∑' y : M.V, ∑ z ∈ B, ∑' x : M.V,
      if x = z then Q y z x else 0) = R := by
    rw [hswap]
    apply Finset.sum_congr rfl
    intro z hz
    have hcomm : (∑' y : M.V, ∑' x : M.V, if x = z then Q y z x else 0) =
        ∑' x : M.V, ∑' y : M.V, if x = z then Q y z x else 0 :=
      ENNReal.tsum_comm
    rw [hcomm, tsum_eq_single z]
    · dsimp [R, Q]
      apply tsum_congr
      intro y
      rw [show (↑({0, y, z, z} : Finset M.V) : Set M.V) = {0, y, z} by
        ext v; simp]
      simp
    · intro x hx
      simp [hx]
  have hx0 : (∑' y : M.V, ∑ z ∈ B, ∑' x : M.V,
      if x = 0 then Q y z x else 0) = 0 := by
    apply ENNReal.tsum_eq_zero.mpr
    intro y
    apply Finset.sum_eq_zero
    intro z hz
    apply ENNReal.tsum_eq_zero.mpr
    intro x
    by_cases hx : x = 0
    · subst x
      simp [Q, M2.dot, toVec]
    · simp [hx]
  change (∑' y : M.V, ∑ z ∈ B, ∑' x : M.V,
    if ((0 : M.V) ≠ y ∧ (0 : M.V) ≠ z ∧ (0 : M.V) ≠ x ∧
      y ≠ z ∧ y ≠ x ∧ z ≠ x) then 0 else Q y z x) ≤ 3 * A + G + R
  calc
    _ ≤ ∑' y : M.V, ∑ z ∈ B, ∑' x : M.V,
        ((if y = z then Q y z x else 0) + (if y = 0 then Q y z x else 0) +
        (if z = 0 then Q y z x else 0) + (if x = y then Q y z x else 0) +
        (if x = z then Q y z x else 0) + if x = 0 then Q y z x else 0) := by
      apply ENNReal.tsum_le_tsum
      intro y
      apply Finset.sum_le_sum
      intro z hz
      apply ENNReal.tsum_le_tsum
      intro x
      exact mixed_direct_diagonal_cover M r u y z x
    _ = (∑' y : M.V, ∑ z ∈ B, ∑' x : M.V, if y = z then Q y z x else 0) +
        (∑' y : M.V, ∑ z ∈ B, ∑' x : M.V, if y = 0 then Q y z x else 0) +
        (∑' y : M.V, ∑ z ∈ B, ∑' x : M.V, if z = 0 then Q y z x else 0) +
        (∑' y : M.V, ∑ z ∈ B, ∑' x : M.V, if x = y then Q y z x else 0) +
        (∑' y : M.V, ∑ z ∈ B, ∑' x : M.V, if x = z then Q y z x else 0) +
        ∑' y : M.V, ∑ z ∈ B, ∑' x : M.V, if x = 0 then Q y z x else 0 := by
      simp only [ENNReal.tsum_add, Finset.sum_add_distrib]
    _ = 3 * A + G + R := by rw [hyz, hy0, hz0, hxy, hxz, hx0]; ring


/-- Three-point Gladkov controls the mixed unweighted window sum by the
square-root window diagram. -/
theorem mixed_unweighted_windowCentres_le (M : SourceModelData) (r : ℝ) :
    (∑ z ∈ (M.finite_ball r).toFinset, ∑' y : M.V,
      M.cutLaw r (jointConn ({0, y, z} : Set M.V))) ≤
      (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * M.cutMoment 1 r *
        (((M.finite_ball r).toFinset.card : ℝ≥0∞) * M.cutMoment 1 r) ^
          (1 / 2 : ℝ) := by
  let B : Finset M.V := (M.finite_ball r).toFinset
  have hrow (z : M.V) :
      (∑' y : M.V, M.cutTwoPointE r 0 y ^ (1 / 2 : ℝ) *
        M.cutTwoPointE r y z ^ (1 / 2 : ℝ)) ≤ M.cutMoment 1 r := by
    calc
      _ = ∑' y : M.V, (M.cutTwoPointE r 0 y * M.cutTwoPointE r y z) ^
          (1 / 2 : ℝ) := by
        apply tsum_congr
        intro y
        exact (ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)).symm
      _ ≤ (∑' y : M.V, M.cutTwoPointE r 0 y) ^ (1 / 2 : ℝ) *
          (∑' y : M.V, M.cutTwoPointE r y z) ^ (1 / 2 : ℝ) :=
        Analysis.tsum_rpow_half_mul_le _ _
      _ = M.cutMoment 1 r := by
        rw [tsum_cutTwoPoint_left_eq_cutMoment]
        have hother : (∑' y : M.V, M.cutTwoPointE r 0 y) = M.cutMoment 1 r := by
          rw [M.tsum_cutTwoPointE_eq_cutMassAt, M.cutMassAt_zero_eq_cutMoment]
        have hright : (∑' y : M.V, M.cutTwoPointE r y z) = M.cutMoment 1 r := by
          calc
            _ = ∑' y : M.V, M.cutTwoPointE r z y := by
              apply tsum_congr
              intro y
              exact M.cutTwoPointE_comm r y z
            _ = _ := tsum_cutTwoPoint_left_eq_cutMoment M r z
        rw [hright, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
        norm_num
  calc
    _ ≤ ∑ z ∈ B, ∑' y : M.V,
        (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * M.cutTwoPointE r 0 y ^ (1 / 2 : ℝ) *
          M.cutTwoPointE r y z ^ (1 / 2 : ℝ) * M.cutTwoPointE r z 0 ^ (1 / 2 : ℝ) := by
      apply Finset.sum_le_sum
      intro z hz
      apply ENNReal.tsum_le_tsum
      intro y
      exact cutLaw_jointConn_three_le_sqrt_eight M r 0 y z
    _ = ∑ z ∈ B, (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * M.cutTwoPointE r z 0 ^ (1 / 2 : ℝ) *
        (∑' y : M.V, M.cutTwoPointE r 0 y ^ (1 / 2 : ℝ) *
          M.cutTwoPointE r y z ^ (1 / 2 : ℝ)) := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro y
      ring
    _ ≤ ∑ z ∈ B, (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * M.cutTwoPointE r z 0 ^ (1 / 2 : ℝ) *
        M.cutMoment 1 r := by
      apply Finset.sum_le_sum
      intro z hz
      gcongr
      exact hrow z
    _ = (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * M.cutMoment 1 r *
        ∑ z ∈ B, M.cutTwoPointE r z 0 ^ (1 / 2 : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z hz
      ring
    _ = (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * M.cutMoment 1 r *
        ∑ z ∈ B, M.cutTwoPointE r 0 z ^ (1 / 2 : ℝ) := by
      apply congrArg ((8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * M.cutMoment 1 r * ·)
      apply Finset.sum_congr rfl
      intro z hz
      rw [M.cutTwoPointE_comm]
    _ ≤ _ := by
      gcongr
      exact sum_sqrt_cutTwoPoint_origin_le M r

/-- The weighted window-centre diagonal is bounded by the same square-root
window diagram after bounding only the weight at a centre actually in the ball. -/
theorem mixed_weighted_windowCentres_le (M : SourceModelData) (r : ℝ)
    (u : Fin M.d → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2) :
    (∑ z ∈ (M.finite_ball r).toFinset, ∑' y : M.V,
      ENNReal.ofReal (M2.dot (toVec z) u ^ 2) *
        M.cutLaw r (jointConn ({0, y, z} : Set M.V))) ≤
      ENNReal.ofReal (C * r ^ 2) * ((8 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
        M.cutMoment 1 r * (((M.finite_ball r).toFinset.card : ℝ≥0∞) *
          M.cutMoment 1 r) ^ (1 / 2 : ℝ)) := by
  let B : Finset M.V := (M.finite_ball r).toFinset
  have hpoint {z : M.V} (hz : z ∈ B) :
      ENNReal.ofReal (M2.dot (toVec z) u ^ 2) ≤ ENNReal.ofReal (C * r ^ 2) := by
    apply ENNReal.ofReal_le_ofReal
    have hz' : z ∈ M.ball r := by rwa [← (M.finite_ball r).coe_toFinset]
    have hz2 : M.S.ρ (toVec z) ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ (CriticalLRPConv.src_nonneg M.S _) hz' 2
    exact (hCle (toVec z)).trans (mul_le_mul_of_nonneg_left hz2 hC)
  calc
    _ ≤ ∑ z ∈ B, ∑' y : M.V, ENNReal.ofReal (C * r ^ 2) *
        M.cutLaw r (jointConn ({0, y, z} : Set M.V)) := by
      apply Finset.sum_le_sum
      intro z hz
      apply ENNReal.tsum_le_tsum
      intro y
      exact mul_le_mul_of_nonneg_right (hpoint hz) bot_le
    _ = ENNReal.ofReal (C * r ^ 2) * ∑ z ∈ B, ∑' y : M.V,
        M.cutLaw r (jointConn ({0, y, z} : Set M.V)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z hz
      exact ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left (mixed_unweighted_windowCentres_le M r) bot_le

/-- Exact expansion of the genuine global first directional moment. -/
theorem globalFirstMixed_eq_weighted_threePointSum (M : SourceModelData)
    (r : ℝ) (u : Fin M.d → ℝ) :
    (∫⁻ ω, clusterVol ω (0 : M.V) *
        spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
      ∂(M.cutLaw r)) =
      ∑' y : M.V, ∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
        M.cutLaw r (jointConn ({0, y, x} : Set M.V)) := by
  have hterm (ω : Config M.V) (y x : M.V) :
      (cluster ω (0 : M.V)).indicator
          (fun _ => ENNReal.ofReal (M2.dot (toVec x) u ^ 2)) x *
        (cluster ω (0 : M.V)).indicator (fun _ => (1 : ℝ≥0∞)) y =
      (jointConn ({0, y, x} : Set M.V)).indicator
        (fun _ => ENNReal.ofReal (M2.dot (toVec x) u ^ 2)) ω := by
    by_cases hy : y ∈ cluster ω (0 : M.V)
    · by_cases hx : x ∈ cluster ω (0 : M.V)
      · have hmem : ω ∈ jointConn ({0, y, x} : Set M.V) := by
          apply mem_jointConn_of_root_connects (o := (0 : M.V)) (by simp)
          intro a ha
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
          rcases ha with rfl | rfl | rfl
          · exact connects_refl ω 0
          · exact mem_cluster_iff.mp hy
          · exact mem_cluster_iff.mp hx
        simp [Set.indicator_of_mem hmem, hy, hx]
      · have hnmem : ω ∉ jointConn ({0, y, x} : Set M.V) := by
          intro h
          exact hx (mem_cluster_iff.mpr (h 0 (by simp) x (by simp)))
        simp [Set.indicator_of_notMem hnmem, hy, hx]
    · have hnmem : ω ∉ jointConn ({0, y, x} : Set M.V) := by
        intro h
        exact hy (mem_cluster_iff.mpr (h 0 (by simp) y (by simp)))
      simp [Set.indicator_of_notMem hnmem, hy]
  have hpoint (ω : Config M.V) :
      clusterVol ω (0 : M.V) *
          spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω =
        ∑' x : M.V, ∑' y : M.V,
          (jointConn ({0, y, x} : Set M.V)).indicator
            (fun _ => ENNReal.ofReal (M2.dot (toVec x) u ^ 2)) ω := by
    rw [I58Covariance.clusterVol_mul_spatialMomentENN]
    apply tsum_congr
    intro x
    apply tsum_congr
    intro y
    exact hterm ω y x
  have hmeas (y x : M.V) : Measurable (fun ω : Config M.V =>
      (jointConn ({0, y, x} : Set M.V)).indicator
        (fun _ => ENNReal.ofReal (M2.dot (toVec x) u ^ 2)) ω) :=
    measurable_const.indicator
      (Correlation.Gladkov.Higher.measurableSet_jointConn_finite (by simp))
  rw [show (fun ω : Config M.V => clusterVol ω (0 : M.V) *
      spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω) = _ from
    funext hpoint]
  rw [lintegral_tsum]
  · rw [ENNReal.tsum_comm]
    apply tsum_congr
    intro y
    rw [lintegral_tsum]
    · apply tsum_congr
      intro x
      rw [lintegral_indicator_const
        (Correlation.Gladkov.Higher.measurableSet_jointConn_finite (by simp))
        (ENNReal.ofReal (M2.dot (toVec y) u ^ 2))]
    · intro x
      exact (hmeas x y).aemeasurable
  · intro x
    exact (Measurable.tsum (fun y => hmeas y x)).aemeasurable

/-- The global first three-point sum has the accepted `4 χ² F` bound. -/
theorem globalFirstMixed_threePointSum_le (M : SourceModelData) (r : ℝ)
    (u : Fin M.d → ℝ) :
    (∑' y : M.V, ∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
      M.cutLaw r (jointConn ({0, y, x} : Set M.V))) ≤
      4 * (M.cutMoment 1 r) ^ 2 * M2.displacementMoment M 1 r u := by
  rw [← globalFirstMixed_eq_weighted_threePointSum]
  exact clusterVol_mul_spatialMomentENN_le_four M r u


/-- The normalized global first directional moment vanishes at the direct
mixed-ratio scale. -/
theorem tendsto_globalFirstMixed_threePointSum (M : SourceModelData)
    (u : Fin M.d → ℝ)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (hd : (M.d : ℝ) = 3 * M.α) :
    Tendsto (fun r : ℝ =>
      (∑' y : M.V, ∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
        M.cutLaw r (jointConn ({0, y, x} : Set M.V))).toReal /
      (r ^ (4 * M.α) * max (M2.displacementMoment M 1 r u).toReal
        (r ^ 2 * (M.cutMoment 1 r).toReal))) atTop (𝓝 0) := by
  let κ : ℝ := M.α / (M.betaCrit : ℝ)
  let χ : ℝ → ℝ := fun r => (M.cutMoment 1 r).toReal
  let F : ℝ → ℝ := fun r => (M2.displacementMoment M 1 r u).toReal
  let D : ℝ → ℝ := fun r => max (F r) (r ^ 2 * χ r)
  let G : ℝ → ℝ≥0∞ := fun r => ∑' y : M.V, ∑' x : M.V,
    ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
      M.cutLaw r (jointConn ({0, y, x} : Set M.V))
  have hκ : 0 < κ := div_pos M.hα (M.betaCrit_pos_of_firstMoment_asymptotic hP)
  have hχ : Tendsto (fun r => χ r / (κ * r ^ M.α)) atTop (𝓝 1) := by
    simpa only [χ, κ, ← M.cutMassAt_zero_eq_cutMoment] using hP
  have hpow : Tendsto (fun r : ℝ => r ^ (-(2 * M.α))) atTop (𝓝 0) :=
    TriangleAverage.tendsto_rpow_neg_atTop_zero (by linarith [M.hα])
  have hlim := (hχ.pow 2).mul hpow
  have hmajor : Tendsto (fun r => 4 * χ r ^ 2 / r ^ (4 * M.α)) atTop (𝓝 0) := by
    have hc := hlim.const_mul (4 * κ ^ 2)
    have hc0 : Tendsto (fun r => 4 * κ ^ 2 *
        ((χ r / (κ * r ^ M.α)) ^ 2 * r ^ (-(2 * M.α)))) atTop (𝓝 0) := by
      simpa using hc
    apply hc0.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hrα : r ^ M.α ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    have hr2α : r ^ (2 * M.α) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    have hscale : r ^ (4 * M.α) = r ^ M.α * r ^ M.α * r ^ (2 * M.α) := by
      rw [← Real.rpow_add hr, ← Real.rpow_add hr]
      congr 1
      ring
    have hneg : r ^ (-(2 * M.α)) = (r ^ (2 * M.α))⁻¹ := by
      rw [← Real.rpow_neg hr.le]
    have hα0 : M.α ≠ 0 := M.hα.ne'
    have hβ0 : (M.betaCrit : ℝ) ≠ 0 :=
      (M.betaCrit_pos_of_firstMoment_asymptotic hP).ne'
    dsimp only [χ, κ]
    rw [hscale, hneg]
    field_simp [hκ.ne', hrα, hr2α, hα0, hβ0]
  apply squeeze_zero' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    positivity) ?_ hmajor
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have h1 : M.cutMoment 1 r ≠ ⊤ := M.cutMoment_one_ne_top_of_asymptotic hP r
  have hF : M2.displacementMoment M 1 r u ≠ ⊤ :=
    M.displacementMoment_one_ne_top_of_asymptotic hP r hr.le u
  have hbound : G r ≤ 4 * (M.cutMoment 1 r) ^ 2 * M2.displacementMoment M 1 r u :=
    globalFirstMixed_threePointSum_le M r u
  have htop : (4 * (M.cutMoment 1 r) ^ 2 * M2.displacementMoment M 1 r u) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top h1)) hF
  have hreal := ENNReal.toReal_mono htop hbound
  have hχpos : 0 < χ r :=
    lt_of_lt_of_le one_pos (M.one_le_cutMoment_one_toReal r h1)
  have hDpos : 0 < D r :=
    lt_of_lt_of_le (mul_pos (sq_pos_of_pos hr) hχpos) (le_max_right _ _)
  have hden : 0 < r ^ (4 * M.α) * D r :=
    mul_pos (Real.rpow_pos_of_pos hr _) hDpos
  have hFD : F r ≤ D r := le_max_left _ _
  apply (div_le_iff₀ hden).2
  calc
    (G r).toReal ≤ (4 * (M.cutMoment 1 r) ^ 2 *
        M2.displacementMoment M 1 r u).toReal := hreal
    _ = 4 * χ r ^ 2 * F r := by
      simp only [χ, F, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    _ ≤ 4 * χ r ^ 2 * D r := mul_le_mul_of_nonneg_left hFD (by positivity)
    _ = (4 * χ r ^ 2 / r ^ (4 * M.α)) * (r ^ (4 * M.α) * D r) := by
      field_simp [(Real.rpow_pos_of_pos hr _).ne']

/-- The normalized weighted window-centre diagonal vanishes at the same scale. -/
theorem tendsto_mixed_weighted_windowCentres (M : SourceModelData)
    (u : Fin M.d → ℝ)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (hd : (M.d : ℝ) = 3 * M.α) {C : ℝ} (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2) :
    Tendsto (fun r : ℝ =>
      (∑ z ∈ (M.finite_ball r).toFinset, ∑' y : M.V,
        ENNReal.ofReal (M2.dot (toVec z) u ^ 2) *
          M.cutLaw r (jointConn ({0, y, z} : Set M.V))).toReal /
      (r ^ (4 * M.α) * max (M2.displacementMoment M 1 r u).toReal
        (r ^ 2 * (M.cutMoment 1 r).toReal))) atTop (𝓝 0) := by
  let χ : ℝ → ℝ := fun r => (M.cutMoment 1 r).toReal
  let F : ℝ → ℝ := fun r => (M2.displacementMoment M 1 r u).toReal
  let D : ℝ → ℝ := fun r => max (F r) (r ^ 2 * χ r)
  let R : ℝ → ℝ≥0∞ := fun r => ∑ z ∈ (M.finite_ball r).toFinset, ∑' y : M.V,
    ENNReal.ofReal (M2.dot (toVec z) u ^ 2) *
      M.cutLaw r (jointConn ({0, y, z} : Set M.V))
  let S : ℝ → ℝ := fun r => Real.sqrt (((M.ball r).ncard : ℝ) * χ r)
  have hbase := (tendsto_sqrt_card_chi_div_fourAlpha M hP hd).const_mul
    (Real.sqrt 8 * C)
  have hmajor : Tendsto (fun r => Real.sqrt 8 * C * S r / r ^ (4 * M.α))
      atTop (𝓝 0) := by
    simpa only [S, χ, mul_zero, mul_div_assoc] using hbase
  apply squeeze_zero' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    positivity) ?_ hmajor
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have h1 : M.cutMoment 1 r ≠ ⊤ := M.cutMoment_one_ne_top_of_asymptotic hP r
  have hF : M2.displacementMoment M 1 r u ≠ ⊤ :=
    M.displacementMoment_one_ne_top_of_asymptotic hP r hr.le u
  have hbound : R r ≤ ENNReal.ofReal (C * r ^ 2) *
      ((8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * M.cutMoment 1 r *
        (((M.finite_ball r).toFinset.card : ℝ≥0∞) * M.cutMoment 1 r) ^
          (1 / 2 : ℝ)) := mixed_weighted_windowCentres_le M r u hC hCle
  have htop : (ENNReal.ofReal (C * r ^ 2) *
      ((8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * M.cutMoment 1 r *
        (((M.finite_ball r).toFinset.card : ℝ≥0∞) * M.cutMoment 1 r) ^
          (1 / 2 : ℝ))) ≠ ⊤ := by
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by norm_num)) h1)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.mul_ne_top (by simp) h1))
  have hreal := ENNReal.toReal_mono htop hbound
  have hcard : ((M.finite_ball r).toFinset.card : ℝ) = ((M.ball r).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_eq_toFinset_card (M.ball r)
      (BallAverage.ball_finite M r)).symm
  have hχpos : 0 < χ r :=
    lt_of_lt_of_le one_pos (M.one_le_cutMoment_one_toReal r h1)
  have hDpos : 0 < D r :=
    lt_of_lt_of_le (mul_pos (sq_pos_of_pos hr) hχpos) (le_max_right _ _)
  have hden : 0 < r ^ (4 * M.α) * D r :=
    mul_pos (Real.rpow_pos_of_pos hr _) hDpos
  have hscale : r ^ 2 * χ r ≤ D r := le_max_right _ _
  apply (div_le_iff₀ hden).2
  calc
    (R r).toReal ≤ (ENNReal.ofReal (C * r ^ 2) *
        ((8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * M.cutMoment 1 r *
          (((M.finite_ball r).toFinset.card : ℝ≥0∞) * M.cutMoment 1 r) ^
            (1 / 2 : ℝ))).toReal := hreal
    _ = C * r ^ 2 * (Real.sqrt 8 * χ r * S r) := by
      simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow,
        ENNReal.toReal_ofReal (mul_nonneg hC (sq_nonneg r)), ENNReal.toReal_ofNat,
        ENNReal.toReal_natCast]
      rw [hcard]
    _ = (Real.sqrt 8 * C * S r) * (r ^ 2 * χ r) := by ring
    _ ≤ (Real.sqrt 8 * C * S r) * D r :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = (Real.sqrt 8 * C * S r / r ^ (4 * M.α)) * (r ^ (4 * M.α) * D r) := by
      field_simp [(Real.rpow_pos_of_pos hr _).ne']


/-- Every coincident index in the direct mixed numerator vanishes at the
normalization `r^(4α) max(F,r²χ)`. -/
theorem tendsto_mixed_direct_diagonal_toReal_div_fourAlpha_max
    (M : SourceModelData) (u : Fin M.d → ℝ)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (hd : (M.d : ℝ) = 3 * M.α) {C : ℝ} (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2) :
    Tendsto (fun r : ℝ =>
      (∑' y : M.V, ∑ z ∈ (M.finite_ball r).toFinset, ∑' x : M.V,
        if ((0 : M.V) ≠ y ∧ (0 : M.V) ≠ z ∧ (0 : M.V) ≠ x ∧
          y ≠ z ∧ y ≠ x ∧ z ≠ x) then 0 else
          ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
            M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V))).toReal /
      (r ^ (4 * M.α) * max (M2.displacementMoment M 1 r u).toReal
        (r ^ 2 * (M.cutMoment 1 r).toReal))) atTop (𝓝 0) := by
  let D : ℝ → ℝ := fun r => max (M2.displacementMoment M 1 r u).toReal
    (r ^ 2 * (M.cutMoment 1 r).toReal)
  let Diag : ℝ → ℝ≥0∞ := fun r => ∑' y : M.V,
    ∑ z ∈ (M.finite_ball r).toFinset, ∑' x : M.V,
      if ((0 : M.V) ≠ y ∧ (0 : M.V) ≠ z ∧ (0 : M.V) ≠ x ∧
        y ≠ z ∧ y ≠ x ∧ z ≠ x) then 0 else
        ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V))
  let A : ℝ → ℝ≥0∞ := fun r => ∑ a ∈ (M.finite_ball r).toFinset, ∑' x : M.V,
    ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
      M.cutLaw r (jointConn ({0, a, x} : Set M.V))
  let G : ℝ → ℝ≥0∞ := fun r => ∑' y : M.V, ∑' x : M.V,
    ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
      M.cutLaw r (jointConn ({0, y, x} : Set M.V))
  let R : ℝ → ℝ≥0∞ := fun r => ∑ z ∈ (M.finite_ball r).toFinset, ∑' y : M.V,
    ENNReal.ofReal (M2.dot (toVec z) u ^ 2) *
      M.cutLaw r (jointConn ({0, y, z} : Set M.V))
  have hA := tendsto_weighted_coincidentOneBall_toReal_div_fourAlpha_max
    M u hP hd hC hCle
  have hG := tendsto_globalFirstMixed_threePointSum M u hP hd
  have hR := tendsto_mixed_weighted_windowCentres M u hP hd hC hCle
  change Tendsto (fun r => (A r).toReal / (r ^ (4 * M.α) * D r)) atTop (𝓝 0) at hA
  change Tendsto (fun r => (G r).toReal / (r ^ (4 * M.α) * D r)) atTop (𝓝 0) at hG
  change Tendsto (fun r => (R r).toReal / (r ^ (4 * M.α) * D r)) atTop (𝓝 0) at hR
  have hsum : Tendsto (fun r => 3 * ((A r).toReal / (r ^ (4 * M.α) * D r)) +
      (G r).toReal / (r ^ (4 * M.α) * D r) +
      (R r).toReal / (r ^ (4 * M.α) * D r)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using ((hA.const_mul 3).add hG).add hR
  apply squeeze_zero' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    positivity) ?_ hsum
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have h1 : M.cutMoment 1 r ≠ ⊤ := M.cutMoment_one_ne_top_of_asymptotic hP r
  have hF : M2.displacementMoment M 1 r u ≠ ⊤ :=
    M.displacementMoment_one_ne_top_of_asymptotic hP r hr.le u
  have hGbound : G r ≤ 4 * (M.cutMoment 1 r) ^ 2 * M2.displacementMoment M 1 r u :=
    globalFirstMixed_threePointSum_le M r u
  have hGtop0 : (4 * (M.cutMoment 1 r) ^ 2 * M2.displacementMoment M 1 r u) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top h1)) hF
  have hGtop : G r ≠ ⊤ := ne_top_of_le_ne_top hGtop0 hGbound
  have hAG : A r ≤ G r := by
    dsimp only [A, G]
    exact ENNReal.sum_le_tsum (M.finite_ball r).toFinset
  have hAtop : A r ≠ ⊤ := ne_top_of_le_ne_top hGtop hAG
  have hRbound : R r ≤ ENNReal.ofReal (C * r ^ 2) *
      ((8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * M.cutMoment 1 r *
        (((M.finite_ball r).toFinset.card : ℝ≥0∞) * M.cutMoment 1 r) ^
          (1 / 2 : ℝ)) := mixed_weighted_windowCentres_le M r u hC hCle
  have hRtop0 : (ENNReal.ofReal (C * r ^ 2) *
      ((8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * M.cutMoment 1 r *
        (((M.finite_ball r).toFinset.card : ℝ≥0∞) * M.cutMoment 1 r) ^
          (1 / 2 : ℝ))) ≠ ⊤ := by
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by norm_num)) h1)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.mul_ne_top (by simp) h1))
  have hRtop : R r ≠ ⊤ := ne_top_of_le_ne_top hRtop0 hRbound
  have hbound : Diag r ≤ 3 * A r + G r + R r := mixed_direct_diagonal_le M hr.le u
  have htop : (3 * A r + G r + R r) ≠ ⊤ := by
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (by norm_num) hAtop, hGtop⟩, hRtop⟩
  have hreal := ENNReal.toReal_mono htop hbound
  have hreal' : (Diag r).toReal ≤ 3 * (A r).toReal + (G r).toReal + (R r).toReal := by
    calc
      _ ≤ (3 * A r + G r + R r).toReal := hreal
      _ = _ := by
        rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr
          ⟨ENNReal.mul_ne_top (by norm_num) hAtop, hGtop⟩) hRtop,
          ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) hAtop) hGtop]
        simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  have hχ : 0 < (M.cutMoment 1 r).toReal :=
    lt_of_lt_of_le one_pos (M.one_le_cutMoment_one_toReal r h1)
  have hDpos : 0 < D r :=
    lt_of_lt_of_le (mul_pos (sq_pos_of_pos hr) hχ) (le_max_right _ _)
  have hden : 0 < r ^ (4 * M.α) * D r :=
    mul_pos (Real.rpow_pos_of_pos hr _) hDpos
  calc
    _ ≤ (3 * (A r).toReal + (G r).toReal + (R r).toReal) /
        (r ^ (4 * M.α) * D r) := div_le_div_of_nonneg_right hreal' hden.le
    _ = _ := by
      field_simp [(Real.rpow_pos_of_pos hr _).ne', hDpos.ne']


/-- The exact mixed spatial ratio follows from the direct off-diagonal sum,
whose unrestricted `y` label distinguishes it from the two-window `hSecond`. -/
theorem mixedSpatialRatio_tendsto_zero_of_directDistinct
    (M : SourceModelData) (u : Fin M.d → ℝ)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (hd : (M.d : ℝ) = 3 * M.α) {C : ℝ} (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2)
    (hDirectDistinct : Tendsto (fun r : ℝ =>
      (∑' y : M.V, ∑ z ∈ (M.finite_ball r).toFinset, ∑' x : M.V,
        if ((0 : M.V) ≠ y ∧ (0 : M.V) ≠ z ∧ (0 : M.V) ≠ x ∧
          y ≠ z ∧ y ≠ x ∧ z ≠ x) then
          ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
            M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0).toReal /
      (r ^ (4 * M.α) * max (M2.displacementMoment M 1 r u).toReal
        (r ^ 2 * (M.cutMoment 1 r).toReal))) atTop (𝓝 0)) :
    Tendsto (I57Case1Mixed.Orchestration.SourceModelData.mixedSpatialRatio M u)
      atTop (𝓝 0) := by
  let κ : ℝ := M.α / (M.betaCrit : ℝ)
  let χ : ℝ → ℝ := fun r => (M.cutMoment 1 r).toReal
  let F : ℝ → ℝ := fun r => (M2.displacementMoment M 1 r u).toReal
  let D : ℝ → ℝ := fun r => max (F r) (r ^ 2 * χ r)
  let H : ℝ → ℝ≥0∞ := fun r => ∫⁻ ω,
    clusterVol ω (0 : M.V) * clusterVolIn ω (0 : M.V) (M.ball r) *
      spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω ∂(M.cutLaw r)
  let Off : ℝ → ℝ≥0∞ := fun r => ∑' y : M.V,
    ∑ z ∈ (M.finite_ball r).toFinset, ∑' x : M.V,
      if ((0 : M.V) ≠ y ∧ (0 : M.V) ≠ z ∧ (0 : M.V) ≠ x ∧
        y ≠ z ∧ y ≠ x ∧ z ≠ x) then
        ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0
  let Diag : ℝ → ℝ≥0∞ := fun r => ∑' y : M.V,
    ∑ z ∈ (M.finite_ball r).toFinset, ∑' x : M.V,
      if ((0 : M.V) ≠ y ∧ (0 : M.V) ≠ z ∧ (0 : M.V) ≠ x ∧
        y ≠ z ∧ y ≠ x ∧ z ≠ x) then 0 else
        ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V))
  have hDiag := tendsto_mixed_direct_diagonal_toReal_div_fourAlpha_max
    M u hP hd hC hCle
  change Tendsto (fun r => (Off r).toReal / (r ^ (4 * M.α) * D r))
    atTop (𝓝 0) at hDirectDistinct
  change Tendsto (fun r => (Diag r).toReal / (r ^ (4 * M.α) * D r))
    atTop (𝓝 0) at hDiag
  have hsum4 : Tendsto (fun r => (H r).toReal / (r ^ (4 * M.α) * D r))
      atTop (𝓝 0) := by
    have hsum := hDirectDistinct.add hDiag
    have hsum0 : Tendsto (fun r => (Off r).toReal / (r ^ (4 * M.α) * D r) +
        (Diag r).toReal / (r ^ (4 * M.α) * D r)) atTop (𝓝 0) := by
      simpa only [add_zero] using hsum
    apply hsum0.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have h1 : M.cutMoment 1 r ≠ ⊤ := M.cutMoment_one_ne_top_of_asymptotic hP r
    have hF : M2.displacementMoment M 1 r u ≠ ⊤ :=
      M.displacementMoment_one_ne_top_of_asymptotic hP r hr.le u
    have hAfin : (27 : ℝ≥0∞) * M.cutMoment 1 r ^ 4 *
        M2.displacementMoment M 1 r u ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
        (ENNReal.pow_ne_top h1)) hF
    have hHfin : H r ≠ ⊤ := by
      apply ne_top_of_le_ne_top hAfin
      calc
        H r ≤ ∫⁻ ω, clusterVol ω (0 : M.V) ^ 2 *
            spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
            ∂(M.cutLaw r) := by
          apply lintegral_mono
          intro ω
          dsimp only [H]
          calc
            _ ≤ clusterVol ω (0 : M.V) * clusterVol ω (0 : M.V) *
                spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (Percolation.clusterVolIn_le_clusterVol ω (0 : M.V) (M.ball r)) bot_le)
                bot_le
            _ = _ := by rw [pow_two]
        _ ≤ _ := I57Case1Mixed.Orchestration.SourceModelData.clusterVol_sq_mul_spatialMomentENN_le
          M r u
    have hdecomp : H r = Off r + Diag r := mixedSpatialNumerator_eq_distinct_add_diagonal M r u
    have hOffle : Off r ≤ H r := by rw [hdecomp]; exact le_add_of_nonneg_right bot_le
    have hDiagle : Diag r ≤ H r := by rw [hdecomp]; exact le_add_of_nonneg_left bot_le
    have hOfffin : Off r ≠ ⊤ := ne_top_of_le_ne_top hHfin hOffle
    have hDiagfin : Diag r ≠ ⊤ := ne_top_of_le_ne_top hHfin hDiagle
    rw [hdecomp, ENNReal.toReal_add hOfffin hDiagfin]
    dsimp only [D]
    ring
  have hκ : 0 < κ := div_pos M.hα (M.betaCrit_pos_of_firstMoment_asymptotic hP)
  have hχlim : Tendsto (fun r => χ r / (κ * r ^ M.α)) atTop (𝓝 1) := by
    simpa only [χ, κ, ← M.cutMassAt_zero_eq_cutMoment] using hP
  have hlower : ∀ᶠ r : ℝ in atTop, (κ / 2) * r ^ M.α ≤ χ r := by
    have hl := (tendsto_order.1 hχlim).1 (1 / 2 : ℝ) (by norm_num)
    filter_upwards [hl, eventually_gt_atTop (0 : ℝ)] with r hlr hr
    have hden : 0 < κ * r ^ M.α := mul_pos hκ (Real.rpow_pos_of_pos hr _)
    rw [lt_div_iff₀ hden] at hlr
    calc
      _ ≤ (1 / 2 : ℝ) * (κ * r ^ M.α) := by nlinarith
      _ ≤ χ r := hlr.le
  have hmajor : Tendsto (fun r => (2 / κ) *
      ((H r).toReal / (r ^ (4 * M.α) * D r))) atTop (𝓝 0) := by
    simpa using hsum4.const_mul (2 / κ)
  apply squeeze_zero' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact I57Case1Mixed.Orchestration.SourceModelData.mixedSpatialRatio_nonneg_of_pos M u hr)
    ?_ hmajor
  filter_upwards [hlower, eventually_gt_atTop (0 : ℝ)] with r hlow hr
  have h1 : M.cutMoment 1 r ≠ ⊤ := M.cutMoment_one_ne_top_of_asymptotic hP r
  have hχpos : 0 < χ r :=
    lt_of_lt_of_le one_pos (M.one_le_cutMoment_one_toReal r h1)
  have hDpos : 0 < D r :=
    lt_of_lt_of_le (mul_pos (sq_pos_of_pos hr) hχpos) (le_max_right _ _)
  have hO : 0 < r ^ (4 * M.α) * D r :=
    mul_pos (Real.rpow_pos_of_pos hr _) hDpos
  have hA : 0 < r ^ M.d * χ r * D r :=
    mul_pos (mul_pos (pow_pos hr M.d) hχpos) hDpos
  have hrpow : r ^ (4 * M.α) = (r ^ M.d) * r ^ M.α := by
    rw [← Real.rpow_natCast r M.d, ← Real.rpow_add hr]
    congr 1
    push_cast
    rw [hd]
    ring
  have hdencomp : (κ / 2) * (r ^ (4 * M.α) * D r) ≤ r ^ M.d * χ r * D r := by
    rw [hrpow]
    calc
      (κ / 2) * ((r ^ M.d * r ^ M.α) * D r) =
          (r ^ M.d * D r) * ((κ / 2) * r ^ M.α) := by ring
      _ ≤ (r ^ M.d * D r) * χ r :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
      _ = r ^ M.d * χ r * D r := by ring
  have hlowerPos : 0 < (κ / 2) * (r ^ (4 * M.α) * D r) := by positivity
  change (H r).toReal / (r ^ M.d * χ r * D r) ≤
    (2 / κ) * ((H r).toReal / (r ^ (4 * M.α) * D r))
  calc
    _ ≤ (H r).toReal / ((κ / 2) * (r ^ (4 * M.α) * D r)) :=
      div_le_div_of_nonneg_left ENNReal.toReal_nonneg hlowerPos hdencomp
    _ = _ := by
      field_simp [hκ.ne', (Real.rpow_pos_of_pos hr _).ne', hDpos.ne']

/-- Sharpness-facing wrapper for the direct off-diagonal reduction. -/
theorem mixedSpatialRatio_tendsto_zero_of_directDistinct_of_sharpness
    (M : SourceModelData) (u : Fin M.d → ℝ)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M)
    {C : ℝ} (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2)
    (hDirectDistinct : Tendsto (fun r : ℝ =>
      (∑' y : M.V, ∑ z ∈ (M.finite_ball r).toFinset, ∑' x : M.V,
        if ((0 : M.V) ≠ y ∧ (0 : M.V) ≠ z ∧ (0 : M.V) ≠ x ∧
          y ≠ z ∧ y ≠ x ∧ z ≠ x) then
          ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
            M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0).toReal /
      (r ^ (4 * M.α) * max (M2.displacementMoment M 1 r u).toReal
        (r ^ 2 * (M.cutMoment 1 r).toReal))) atTop (𝓝 0)) :
    Tendsto (I57Case1Mixed.Orchestration.SourceModelData.mixedSpatialRatio M u)
      atTop (𝓝 0) := by
  obtain ⟨_, _, hP⟩ := PropositionI42Source.caseTwo M hsub htop hd hH
  exact mixedSpatialRatio_tendsto_zero_of_directDistinct M u hP hd hC hCle hDirectDistinct

end PercLib.CriticalLRP.I57CaseFour
