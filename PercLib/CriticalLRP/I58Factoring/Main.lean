/-
# Proof of the first two I.5.8 factoring estimates at the actual cutoff law
-/
module

public import PercLib.CriticalLRP.I58Factoring.Basic

/-! Weighted separated products, independent products, and connected gaps. -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

noncomputable section

open MeasureTheory Measure Finset Filter
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.I58Factoring

open PercLib.CriticalLRP Orchestration
open PercLib.CriticalLRP.I58FluxTransport
open PercLib.CriticalLRP.I58Covariance
open PercLib.CriticalLRP.I58Covariance.SourceModelData

attribute [local instance] Classical.propDecidable

variable {d : ℕ}

/-- Pointwise expansion of the excluded product of two clusters, one of them
spatially weighted. -/
theorem indN_mul_clusterVol_mul_spatialMomentENN (q : Lat d → ℝ) (y : Lat d)
    (ω : Config (Lat d)) :
    indN y 0 ω * (clusterVol ω y * spatialMomentENN q 0 ω) =
      ∑' x, ∑' z, (pairDisjSet 0 x y z).indicator
        (fun _ => ENNReal.ofReal (q x)) ω := by
  have hc (a b : Lat d) :
      (Percolation.Bond.cluster ω a).indicator (fun _ => (1 : ℝ≥0∞)) b = indC a b ω := by
    by_cases h : Connects ω a b
    · rw [Set.indicator_of_mem (mem_cluster_iff.mpr h)]
      simp [indC, configIndicator, h]
    · have hb : b ∉ Percolation.Bond.cluster ω a := fun hh =>
        h (mem_cluster_iff.mp hh)
      rw [Set.indicator_of_notMem hb]
      simp [indC, configIndicator, h]
  have hq (x : Lat d) :
      (Percolation.Bond.cluster ω 0).indicator
          (fun x => ENNReal.ofReal (q x)) x = indC 0 x ω * ENNReal.ofReal (q x) := by
    by_cases h : Connects ω 0 x
    · rw [Set.indicator_of_mem (mem_cluster_iff.mpr h)]
      simp [indC, configIndicator, h]
    · have hx : x ∉ Percolation.Bond.cluster ω 0 := fun hh =>
        h (mem_cluster_iff.mp hh)
      rw [Set.indicator_of_notMem hx]
      simp [indC, configIndicator, h]
  rw [clusterVol_eq_tsum, spatialMomentENN]
  simp_rw [hc, hq]
  calc
    indN y 0 ω * ((∑' z, indC y z ω) *
        ∑' x, indC 0 x ω * ENNReal.ofReal (q x)) =
        (∑' x, indC 0 x ω * ENNReal.ofReal (q x)) *
          (indN y 0 ω * ∑' z, indC y z ω) := by ring
    _ = ∑' x, (indC 0 x ω * ENNReal.ofReal (q x)) *
        (indN y 0 ω * ∑' z, indC y z ω) := ENNReal.tsum_mul_right.symm
    _ = ∑' x, indN y 0 ω * ((∑' z, indC y z ω) *
        (indC 0 x ω * ENNReal.ofReal (q x))) := by
      exact tsum_congr fun x => by ring
    _ = ∑' x, ∑' z, indN y 0 ω *
        (indC y z ω * (indC 0 x ω * ENNReal.ofReal (q x))) := by
      refine tsum_congr fun x => ?_
      calc
        indN y 0 ω * ((∑' z, indC y z ω) *
            (indC 0 x ω * ENNReal.ofReal (q x))) =
            (indN y 0 ω * (indC 0 x ω * ENNReal.ofReal (q x))) *
              ∑' z, indC y z ω := by ring
        _ = ∑' z, (indN y 0 ω * (indC 0 x ω * ENNReal.ofReal (q x))) *
            indC y z ω := ENNReal.tsum_mul_left.symm
        _ = _ := tsum_congr fun z => by ring
    _ = ∑' x, ∑' z, (pairDisjSet 0 x y z).indicator
        (fun _ => ENNReal.ofReal (q x)) ω := by
      refine tsum_congr fun x => tsum_congr fun z => ?_
      by_cases h0x : Connects ω 0 x <;>
        by_cases h0y : Connects ω 0 y <;>
        by_cases hyz : Connects ω y z
      all_goals
        have hy0 : Connects ω y 0 ↔ Connects ω 0 y := ⟨connects_symm, connects_symm⟩
        simp [indC, indN, configIndicator, pairDisjSet, connSet,
          h0x, h0y, hyz, hy0]

namespace SourceModelData

variable (M : SourceModelData)

/-- Tonelli expansion of the separated weighted two-cluster moment. -/
theorem separatedWeighted_eq_tsum (r : ℝ) (q : M.V → ℝ) (y : M.V) :
    separatedWeighted M r q y = ∑' x, ∑' z,
      M.cutLaw r (pairDisjSet (0 : M.V) x y z) * ENNReal.ofReal (q x) := by
  have hmeas : ∀ x z : M.V, Measurable fun ω : Config M.V =>
      (pairDisjSet 0 x y z).indicator (fun _ => ENNReal.ofReal (q x)) ω := by
    intro x z
    exact measurable_const.indicator (measurableSet_pairDisjSet 0 x y z)
  calc
    separatedWeighted M r q y = ∫⁻ ω, ∑' x, ∑' z,
        (pairDisjSet 0 x y z).indicator (fun _ => ENNReal.ofReal (q x)) ω
        ∂(M.cutLaw r) := by
      exact lintegral_congr fun ω => indN_mul_clusterVol_mul_spatialMomentENN q y ω
    _ = ∑' x, ∫⁻ ω, ∑' z, (pairDisjSet 0 x y z).indicator
        (fun _ => ENNReal.ofReal (q x)) ω ∂(M.cutLaw r) := by
      exact lintegral_tsum fun x => (Measurable.tsum fun z => hmeas x z).aemeasurable
    _ = ∑' x, ∑' z, ∫⁻ ω, (pairDisjSet 0 x y z).indicator
        (fun _ => ENNReal.ofReal (q x)) ω ∂(M.cutLaw r) := by
      exact tsum_congr fun x => lintegral_tsum fun z => (hmeas x z).aemeasurable
    _ = ∑' x, ∑' z, M.cutLaw r (pairDisjSet (0 : M.V) x y z) *
        ENNReal.ofReal (q x) := by
      refine tsum_congr fun x => tsum_congr fun z => ?_
      rw [lintegral_indicator_const (measurableSet_pairDisjSet 0 x y z)]
      exact mul_comm _ _

/-- Product-of-means expansion, with the row sum taken at `y`. -/
theorem independentWeighted_eq_tsum (r : ℝ) (q : M.V → ℝ) (y : M.V) :
    independentWeighted M r q = ∑' x, ∑' z,
      (M.cutTwoPointE r 0 x * M.cutTwoPointE r y z) * ENNReal.ofReal (q x) := by
  have hrow : M.cutMoment 1 r = ∑' z, M.cutTwoPointE r y z := by
    calc
      M.cutMoment 1 r = M.cutMassAt r 0 := (M.cutMassAt_zero_eq_cutMoment r).symm
      _ = M.cutMassAt r y := (M.cutMassAt_eq_zero r y).symm
      _ = ∑' z, M.cutTwoPointE r y z := (M.tsum_cutTwoPointE_eq_cutMassAt r y).symm
  have hconn (a b : M.V) : connSet a b = Percolation.Bond.conn a b := by
    ext ω
    change Connects ω a b ↔ b ∈ Percolation.Bond.cluster ω a
    exact mem_cluster_iff.symm
  have hsp : (∫⁻ ω, spatialMomentENN q (0 : M.V) ω ∂(M.cutLaw r)) =
      ∑' x, ENNReal.ofReal (q x) * M.cutLaw r (connSet 0 x) := by
    simpa only [M.cutLaw_eq_edgeMeasure, hconn] using
      (lintegral_spatialMomentENN_eq_tsum (M.cutProb r) q (0 : M.V))
  rw [independentWeighted, hrow, hsp]
  change (∑' z, M.cutTwoPointE r y z) *
      (∑' x, ENNReal.ofReal (q x) * M.cutLaw r (connSet 0 x)) = _
  have htp (a b : M.V) : M.cutTwoPointE r a b = M.cutLaw r (connSet a b) := rfl
  simp_rw [htp]
  calc
    (∑' z, M.cutLaw r (connSet y z)) *
        (∑' x, ENNReal.ofReal (q x) * M.cutLaw r (connSet 0 x)) =
        ∑' x, (∑' z, M.cutLaw r (connSet y z)) *
          (ENNReal.ofReal (q x) * M.cutLaw r (connSet 0 x)) := by
      rw [← ENNReal.tsum_mul_left]
    _ = ∑' x, ∑' z, M.cutLaw r (connSet y z) *
        (ENNReal.ofReal (q x) * M.cutLaw r (connSet 0 x)) := by
      refine tsum_congr fun x => ?_
      rw [← ENNReal.tsum_mul_right]
    _ = ∑' x, ∑' z, (M.cutTwoPointE r 0 x * M.cutTwoPointE r y z) *
        ENNReal.ofReal (q x) := by
      refine tsum_congr fun x => tsum_congr fun z => ?_
      rw [htp, htp]
      ring

/-- The accepted sharp two-cluster gap, with the nonnegative weight `ofReal (q x)`.
No summability or finiteness hypothesis is needed. -/
theorem weighted_pair_gap (r : ℝ) (q : M.V → ℝ) (x y z : M.V) :
    M.cutLaw r (pairDisjSet (0 : M.V) x y z) * ENNReal.ofReal (q x) ≤
        (M.cutTwoPointE r 0 x * M.cutTwoPointE r y z) * ENNReal.ofReal (q x) ∧
      (M.cutTwoPointE r 0 x * M.cutTwoPointE r y z) * ENNReal.ofReal (q x) ≤
        M.cutLaw r (pairDisjSet (0 : M.V) x y z) * ENNReal.ofReal (q x) +
          M.cutLaw r (pairAllSet (0 : M.V) x y z) * ENNReal.ofReal (q x) := by
  have hreal (s : Set (Config M.V)) :
      ENNReal.ofReal ((M.cutLaw r s).toReal) = M.cutLaw r s := by
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  have htwo (a b : M.V) : ENNReal.ofReal (M.cutTwoPoint r a b) = M.cutTwoPointE r a b := by
    change ENNReal.ofReal ((M.cutLaw r).real (connSet a b)) = M.cutLaw r (connSet a b)
    rw [Measure.real_def]
    exact hreal _
  have hP (a b : M.V) : 0 ≤ M.cutTwoPoint r a b := by
    change 0 ≤ (M.cutLaw r).real (connSet a b)
    exact ENNReal.toReal_nonneg
  by_cases hq : 0 ≤ q x
  · have hgap := cutLaw_twoCluster_gap M r x y z
    have hD : (M.cutLaw r).real (pairDisjSet (0 : M.V) x y z) ≤
        M.cutTwoPoint r 0 x * M.cutTwoPoint r y z := by linarith [hgap.1]
    have hI : M.cutTwoPoint r 0 x * M.cutTwoPoint r y z ≤
        (M.cutLaw r).real (pairDisjSet (0 : M.V) x y z) +
          (M.cutLaw r).real (pairAllSet (0 : M.V) x y z) := by linarith [hgap.2]
    have hDq := mul_le_mul_of_nonneg_right hD hq
    have hIq := mul_le_mul_of_nonneg_right hI hq
    constructor
    · calc
        M.cutLaw r (pairDisjSet (0 : M.V) x y z) * ENNReal.ofReal (q x) =
            ENNReal.ofReal ((M.cutLaw r).real (pairDisjSet (0 : M.V) x y z) * q x) := by
          rw [Measure.real_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg]
          exact congrArg (fun A => A * ENNReal.ofReal (q x)) (hreal _).symm
        _ ≤ ENNReal.ofReal ((M.cutTwoPoint r 0 x * M.cutTwoPoint r y z) * q x) :=
          ENNReal.ofReal_le_ofReal hDq
        _ = (M.cutTwoPointE r 0 x * M.cutTwoPointE r y z) * ENNReal.ofReal (q x) := by
          rw [ENNReal.ofReal_mul (mul_nonneg (hP 0 x) (hP y z)),
            ENNReal.ofReal_mul (hP 0 x), htwo, htwo]
    · calc
        (M.cutTwoPointE r 0 x * M.cutTwoPointE r y z) * ENNReal.ofReal (q x) =
            ENNReal.ofReal ((M.cutTwoPoint r 0 x * M.cutTwoPoint r y z) * q x) := by
          rw [ENNReal.ofReal_mul (mul_nonneg (hP 0 x) (hP y z)),
            ENNReal.ofReal_mul (hP 0 x), htwo, htwo]
        _ ≤ ENNReal.ofReal (((M.cutLaw r).real (pairDisjSet (0 : M.V) x y z) +
            (M.cutLaw r).real (pairAllSet (0 : M.V) x y z)) * q x) :=
          ENNReal.ofReal_le_ofReal hIq
        _ = M.cutLaw r (pairDisjSet (0 : M.V) x y z) * ENNReal.ofReal (q x) +
            M.cutLaw r (pairAllSet (0 : M.V) x y z) * ENNReal.ofReal (q x) := by
          simp only [Measure.real_def]
          rw [add_mul, ENNReal.ofReal_add
              (mul_nonneg ENNReal.toReal_nonneg hq) (mul_nonneg ENNReal.toReal_nonneg hq),
            ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_mul ENNReal.toReal_nonneg, hreal, hreal]
  · have hq' : q x ≤ 0 := le_of_not_ge hq
    simp [ENNReal.ofReal_of_nonpos hq']

/-- The separated moment is below the product of means, for every weight and site. -/
theorem separatedWeighted_le_independentWeighted (r : ℝ) (q : M.V → ℝ) (y : M.V) :
    separatedWeighted M r q y ≤ independentWeighted M r q := by
  rw [separatedWeighted_eq_tsum, independentWeighted_eq_tsum M r q y]
  exact ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum fun z =>
    (weighted_pair_gap M r q x y z).1

/-- The product of means exceeds the separated moment by at most the sharp
all-connected majorant. -/
theorem independentWeighted_le_separatedWeighted_add_connectedWeighted
    (r : ℝ) (q : M.V → ℝ) (y : M.V) :
    independentWeighted M r q ≤ separatedWeighted M r q y + connectedWeighted M r q y := by
  rw [independentWeighted_eq_tsum M r q y, separatedWeighted_eq_tsum]
  calc
    (∑' x, ∑' z, (M.cutTwoPointE r 0 x * M.cutTwoPointE r y z) *
        ENNReal.ofReal (q x)) ≤ ∑' x, ∑' z,
        (M.cutLaw r (pairDisjSet (0 : M.V) x y z) * ENNReal.ofReal (q x) +
          M.cutLaw r (pairAllSet (0 : M.V) x y z) * ENNReal.ofReal (q x)) :=
      ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum fun z =>
        (weighted_pair_gap M r q x y z).2
    _ = (∑' x, ∑' z, M.cutLaw r (pairDisjSet (0 : M.V) x y z) *
        ENNReal.ofReal (q x)) + connectedWeighted M r q y := by
      simp only [ENNReal.tsum_add, connectedWeighted]

/-- Unit spatial weight recovers two copies of the first cutoff moment. -/
theorem independentWeighted_const_one (r : ℝ) :
    independentWeighted M r (fun _ => 1) = M.cutMoment 1 r ^ 2 := by
  rw [independentWeighted]
  simp_rw [spatialMomentENN_const]
  simp only [ENNReal.ofReal_one, one_mul, pow_one]
  have hm : (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.cutLaw r)) = M.cutMoment 1 r := by
    simp [SourceModelData.cutMoment]
  rw [hm, pow_two]

/-- The unit-weight connected gap, with the outer `q (y)` weight, is exactly the
accepted `connectedY` term. -/
theorem qWeight_mul_connectedWeighted_const_one (r : ℝ) (u : Fin M.d → ℝ) (y : M.V) :
    qWeight u y * connectedWeighted M r (fun _ => 1) y = connectedY M r u y := by
  rw [connectedWeighted, connectedY]
  simp only [ENNReal.ofReal_one, mul_one]
  calc
    qWeight u y * (∑' x, ∑' z, M.cutLaw r (pairAllSet (0 : M.V) x y z)) =
        ∑' x, qWeight u y * ∑' z, M.cutLaw r (pairAllSet (0 : M.V) x y z) :=
      ENNReal.tsum_mul_left.symm
    _ = ∑' x, ∑' z, qWeight u y * M.cutLaw r (pairAllSet (0 : M.V) x y z) := by
      exact tsum_congr fun x => ENNReal.tsum_mul_left.symm
    _ = ∑' x, ∑' z, M.cutLaw r (pairAllSet (0 : M.V) x y z) * qWeight u y := by
      exact tsum_congr fun x => tsum_congr fun z => mul_comm _ _

/-- A constant extended-nonnegative value summed over the finite source ball. -/
theorem tsum_ballWeight_mul_const (r : ℝ) (A : ℝ≥0∞) :
    (∑' y, ballWeight M.S.ρ r y * A) = ((M.ball r).ncard : ℝ≥0∞) * A := by
  classical
  have hpoint (y : M.V) : ballWeight M.S.ρ r y * A = if y ∈ M.ball r then A else 0 := by
    have hvec : (fun i => (y i : ℝ)) = toVec y := rfl
    by_cases hy : y ∈ M.ball r
    · have hρ : M.S.ρ (toVec y) ≤ r := hy
      simp [ballWeight, hvec, hρ, hy]
    · have hρ : ¬M.S.ρ (toVec y) ≤ r := hy
      simp [ballWeight, hvec, hρ, hy]
  simp_rw [hpoint]
  have hzero : ∀ y ∉ (M.finite_ball r).toFinset,
      (if y ∈ M.ball r then A else 0) = 0 := by
    intro y hy
    simp only [Set.Finite.mem_toFinset] at hy
    simp [hy]
  rw [tsum_eq_sum hzero]
  calc
    (∑ y ∈ (M.finite_ball r).toFinset, if y ∈ M.ball r then A else 0) =
        ∑ _y ∈ (M.finite_ball r).toFinset, A := by
      apply Finset.sum_congr rfl
      intro y hy
      have hy' : y ∈ M.ball r := (M.finite_ball r).mem_toFinset.mp hy
      simp [hy']
    _ = (M.finite_ball r).toFinset.card • A := Finset.sum_const A
    _ = ((M.ball r).ncard : ℝ≥0∞) * A := by
      rw [Set.ncard_eq_toFinset_card (M.ball r) (M.finite_ball r), nsmul_eq_mul]

/-- Exact separated side of the first factoring comparison. -/
theorem firstSeparated_le_firstLeading (r : ℝ) (u : Fin M.d → ℝ) :
    firstSeparated M r u ≤ firstLeading M r u := by
  rw [firstSeparated, firstLeading]
  calc
    (∑' y, ballWeight M.S.ρ r y * qWeight u y * separatedWeighted M r (fun _ => 1) y) ≤
        ∑' y, ballWeight M.S.ρ r y * qWeight u y * independentWeighted M r (fun _ => 1) := by
      exact ENNReal.tsum_le_tsum fun y => mul_le_mul_of_nonneg_left
        (separatedWeighted_le_independentWeighted M r (fun _ => 1) y) zero_le
    _ = ∑' y, M.cutMoment 1 r ^ 2 * (ballWeight M.S.ρ r y * qWeight u y) := by
      simp_rw [independentWeighted_const_one]
      exact tsum_congr fun y => by ring
    _ = M.cutMoment 1 r ^ 2 * ∑' y, ballWeight M.S.ρ r y * qWeight u y :=
      ENNReal.tsum_mul_left

/-- First factoring comparison, with no finiteness hypothesis and no signed
infinite subtraction. -/
theorem firstLeading_le_firstSeparated_add_firstConnectedError (r : ℝ) (u : Fin M.d → ℝ) :
    firstLeading M r u ≤ firstSeparated M r u + firstConnectedError M r u := by
  rw [firstLeading, firstSeparated, firstConnectedError]
  calc
    M.cutMoment 1 r ^ 2 * ∑' y, ballWeight M.S.ρ r y * qWeight u y =
        ∑' y, M.cutMoment 1 r ^ 2 * (ballWeight M.S.ρ r y * qWeight u y) :=
      ENNReal.tsum_mul_left.symm
    _ = ∑' y, ballWeight M.S.ρ r y * qWeight u y * independentWeighted M r (fun _ => 1) := by
      simp_rw [independentWeighted_const_one]
      exact tsum_congr fun y => by ring
    _ ≤ ∑' y, (ballWeight M.S.ρ r y * qWeight u y *
        separatedWeighted M r (fun _ => 1) y + ballWeight M.S.ρ r y * connectedY M r u y) := by
      refine ENNReal.tsum_le_tsum fun y => ?_
      have hmul := mul_le_mul_of_nonneg_left
        (independentWeighted_le_separatedWeighted_add_connectedWeighted M r (fun _ => 1) y)
        (show 0 ≤ ballWeight M.S.ρ r y * qWeight u y from zero_le)
      calc
        ballWeight M.S.ρ r y * qWeight u y * independentWeighted M r (fun _ => 1) ≤
            ballWeight M.S.ρ r y * qWeight u y *
              (separatedWeighted M r (fun _ => 1) y + connectedWeighted M r (fun _ => 1) y) := hmul
        _ = ballWeight M.S.ρ r y * qWeight u y * separatedWeighted M r (fun _ => 1) y +
            ballWeight M.S.ρ r y * connectedY M r u y := by
          rw [mul_add, ← qWeight_mul_connectedWeighted_const_one M r u y]
          ring
    _ = (∑' y, ballWeight M.S.ρ r y * qWeight u y * separatedWeighted M r (fun _ => 1) y) +
        ∑' y, ballWeight M.S.ρ r y * connectedY M r u y := ENNReal.tsum_add

/-- Exact separated side of the second factoring comparison. -/
theorem secondSeparated_le_secondLeading (r : ℝ) (u : Fin M.d → ℝ) :
    secondSeparated M r u ≤ secondLeading M r u := by
  rw [secondSeparated, secondLeading]
  calc
    (∑' y, ballWeight M.S.ρ r y * separatedWeighted M r (fun x => dotR u x ^ 2) y) ≤
        ∑' y, ballWeight M.S.ρ r y * independentWeighted M r (fun x => dotR u x ^ 2) := by
      exact ENNReal.tsum_le_tsum fun y => mul_le_mul_of_nonneg_left
        (separatedWeighted_le_independentWeighted M r (fun x => dotR u x ^ 2) y) zero_le
    _ = ((M.ball r).ncard : ℝ≥0∞) * independentWeighted M r (fun x => dotR u x ^ 2) :=
      tsum_ballWeight_mul_const M r _

/-- Second factoring comparison with the exact mixed connected remainder. -/
theorem secondLeading_le_secondSeparated_add_secondConnectedError (r : ℝ) (u : Fin M.d → ℝ) :
    secondLeading M r u ≤ secondSeparated M r u + secondConnectedError M r u := by
  rw [secondLeading, secondSeparated, secondConnectedError]
  calc
    ((M.ball r).ncard : ℝ≥0∞) * independentWeighted M r (fun x => dotR u x ^ 2) =
        ∑' y, ballWeight M.S.ρ r y * independentWeighted M r (fun x => dotR u x ^ 2) :=
      (tsum_ballWeight_mul_const M r _).symm
    _ ≤ ∑' y, (ballWeight M.S.ρ r y * separatedWeighted M r (fun x => dotR u x ^ 2) y +
        ballWeight M.S.ρ r y * connectedX M r u y) := by
      refine ENNReal.tsum_le_tsum fun y => ?_
      have hmul := mul_le_mul_of_nonneg_left
        (independentWeighted_le_separatedWeighted_add_connectedWeighted M r
          (fun x => dotR u x ^ 2) y) (show 0 ≤ ballWeight M.S.ρ r y from zero_le)
      calc
        ballWeight M.S.ρ r y * independentWeighted M r (fun x => dotR u x ^ 2) ≤
            ballWeight M.S.ρ r y * (separatedWeighted M r (fun x => dotR u x ^ 2) y +
              connectedWeighted M r (fun x => dotR u x ^ 2) y) := hmul
        _ = ballWeight M.S.ρ r y * separatedWeighted M r (fun x => dotR u x ^ 2) y +
            ballWeight M.S.ρ r y * connectedX M r u y := by
          rw [mul_add]
          rfl
    _ = (∑' y, ballWeight M.S.ρ r y * separatedWeighted M r (fun x => dotR u x ^ 2) y) +
        ∑' y, ballWeight M.S.ρ r y * connectedX M r u y := ENNReal.tsum_add

/-- Literal global expectation form of the first separated term. -/
theorem firstSeparated_eq_lintegral (r : ℝ) (u : Fin M.d → ℝ) :
    firstSeparated M r u = ∫⁻ ω, ∑' y, ballWeight M.S.ρ r y * qWeight u y *
      (indN y 0 ω * (clusterVol ω y * spatialMomentENN (fun _ => 1) 0 ω)) ∂(M.cutLaw r) := by
  have hper (y : M.V) : Measurable fun ω : Config M.V =>
      indN y 0 ω * (clusterVol ω y * spatialMomentENN (fun _ => 1) 0 ω) :=
    (measurable_indN y 0).mul ((measurable_clusterVol y).mul (measurable_spatialMomentENN _ _))
  rw [firstSeparated]
  calc
    (∑' y, ballWeight M.S.ρ r y * qWeight u y * separatedWeighted M r (fun _ => 1) y) =
        ∑' y, ∫⁻ ω, ballWeight M.S.ρ r y * qWeight u y *
          (indN y 0 ω * (clusterVol ω y * spatialMomentENN (fun _ => 1) 0 ω))
          ∂(M.cutLaw r) := by
      exact tsum_congr fun y => (lintegral_const_mul _ (hper y)).symm
    _ = ∫⁻ ω, ∑' y, ballWeight M.S.ρ r y * qWeight u y *
        (indN y 0 ω * (clusterVol ω y * spatialMomentENN (fun _ => 1) 0 ω))
        ∂(M.cutLaw r) := by
      symm
      exact lintegral_tsum fun y => (measurable_const.mul (hper y)).aemeasurable

/-- Literal global expectation form of the second separated term. -/
theorem secondSeparated_eq_lintegral (r : ℝ) (u : Fin M.d → ℝ) :
    secondSeparated M r u = ∫⁻ ω, ∑' y, ballWeight M.S.ρ r y *
      (indN y 0 ω * (clusterVol ω y * spatialMomentENN (fun x => dotR u x ^ 2) 0 ω))
      ∂(M.cutLaw r) := by
  have hper (y : M.V) : Measurable fun ω : Config M.V =>
      indN y 0 ω * (clusterVol ω y * spatialMomentENN (fun x => dotR u x ^ 2) 0 ω) :=
    (measurable_indN y 0).mul ((measurable_clusterVol y).mul (measurable_spatialMomentENN _ _))
  rw [secondSeparated]
  calc
    (∑' y, ballWeight M.S.ρ r y * separatedWeighted M r (fun x => dotR u x ^ 2) y) =
        ∑' y, ∫⁻ ω, ballWeight M.S.ρ r y *
          (indN y 0 ω * (clusterVol ω y * spatialMomentENN (fun x => dotR u x ^ 2) 0 ω))
          ∂(M.cutLaw r) := by
      exact tsum_congr fun y => (lintegral_const_mul _ (hper y)).symm
    _ = ∫⁻ ω, ∑' y, ballWeight M.S.ρ r y *
        (indN y 0 ω * (clusterVol ω y * spatialMomentENN (fun x => dotR u x ^ 2) 0 ω))
        ∂(M.cutLaw r) := by
      symm
      exact lintegral_tsum fun y => (measurable_const.mul (hper y)).aemeasurable

/-- The first connected error is literally the squared-volume times windowed spatial moment. -/
theorem firstConnectedError_eq_lintegral (r : ℝ) (u : Fin M.d → ℝ) :
    firstConnectedError M r u = ∫⁻ ω, clusterVol ω 0 ^ 2 *
      spatialMomentInENN (fun y => dotR u y ^ 2) 0 (M.ball r) ω ∂(M.cutLaw r) :=
  tsum_ballWeight_connectedY_eq M r u

/-- The second connected error is literally the source's mixed remainder. -/
theorem secondConnectedError_eq_lintegral (r : ℝ) (u : Fin M.d → ℝ) :
    secondConnectedError M r u = ∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball r) *
      spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r) :=
  tsum_ballWeight_connectedX_eq M r u

/-- The sharp first error before replacing its windowed second spatial moment by `C r²`
times the window volume. -/
theorem firstConnectedError_le_ofReal_mul_cubeWindow (u : Fin M.d → ℝ) {r C : ℝ}
    (hC : 0 ≤ C) (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2) :
    firstConnectedError M r u ≤ ENNReal.ofReal (C * r ^ 2) *
      ∫⁻ ω, clusterVol ω 0 ^ 2 * clusterVolIn ω 0 (M.ball r) ∂(M.cutLaw r) := by
  rw [firstConnectedError_eq_lintegral]
  calc
    (∫⁻ ω, clusterVol ω 0 ^ 2 * spatialMomentInENN (fun y => dotR u y ^ 2) 0 (M.ball r) ω
        ∂(M.cutLaw r)) ≤ ∫⁻ ω, clusterVol ω 0 ^ 2 *
        (ENNReal.ofReal (C * r ^ 2) * clusterVolIn ω 0 (M.ball r)) ∂(M.cutLaw r) := by
      refine lintegral_mono fun ω => ?_
      exact mul_le_mul_of_nonneg_left (spatialMomentIn_le M u hC hCle ω) zero_le
    _ = ∫⁻ ω, ENNReal.ofReal (C * r ^ 2) *
        (clusterVol ω 0 ^ 2 * clusterVolIn ω 0 (M.ball r)) ∂(M.cutLaw r) := by
      refine lintegral_congr fun ω => by ring
    _ = ENNReal.ofReal (C * r ^ 2) *
        (∫⁻ ω, clusterVol ω 0 ^ 2 * clusterVolIn ω 0 (M.ball r) ∂(M.cutLaw r)) :=
      lintegral_const_mul _ (((measurable_clusterVol 0).pow_const 2).mul
        (measurable_clusterVolIn 0 (M.ball r)))

/-- Printed first-error majorant, retaining the source's `C r²` factor and coefficient one. -/
theorem firstConnectedError_le_ofReal_mul_cutMoment_three (u : Fin M.d → ℝ) {r C : ℝ}
    (hC : 0 ≤ C) (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2) :
    firstConnectedError M r u ≤ ENNReal.ofReal (C * r ^ 2) * M.cutMoment 3 r := by
  exact (firstConnectedError_le_ofReal_mul_cubeWindow M u hC hCle).trans
    (mul_le_mul_of_nonneg_left (M.cubeWindowRemainder_le r) zero_le)

/-- Printed second-error majorant from the accepted range/path moment input. -/
theorem secondConnectedError_le_ofReal_mul_cutMoment_five (u : Fin M.d → ℝ) {r C : ℝ}
    (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2) :
    secondConnectedError M r u ≤ ENNReal.ofReal (C * r ^ 2 + 1) * M.cutMoment 5 r := by
  rw [secondConnectedError_eq_lintegral]
  exact tsum_connectedX_le_cutMoment_five M u hr hC hCle

/-- Finitely supported extended-nonnegative weights have a finite ball sum. -/
theorem tsum_ballWeight_mul_ne_top_of_pointwise_ne_top (r : ℝ) (A : M.V → ℝ≥0∞)
    (hA : ∀ y, A y ≠ ⊤) : (∑' y, ballWeight M.S.ρ r y * A y) ≠ ⊤ := by
  classical
  have hpoint (y : M.V) : ballWeight M.S.ρ r y * A y = if y ∈ M.ball r then A y else 0 := by
    have hvec : (fun i => (y i : ℝ)) = toVec y := rfl
    by_cases hy : y ∈ M.ball r
    · have hρ : M.S.ρ (toVec y) ≤ r := hy
      simp [ballWeight, hvec, hρ, hy]
    · have hρ : ¬M.S.ρ (toVec y) ≤ r := hy
      simp [ballWeight, hvec, hρ, hy]
  simp_rw [hpoint]
  have hzero : ∀ y ∉ (M.finite_ball r).toFinset,
      (if y ∈ M.ball r then A y else 0) = 0 := by
    intro y hy
    simp only [Set.Finite.mem_toFinset] at hy
    simp [hy]
  rw [tsum_eq_sum hzero, ENNReal.sum_ne_top]
  intro y hy
  by_cases h : y ∈ M.ball r <;> simp [h, hA]

/-- A finite first cutoff moment makes the first leading term finite. -/
theorem firstLeading_ne_top_of_one (r : ℝ) (u : Fin M.d → ℝ)
    (h1 : M.cutMoment 1 r ≠ ⊤) : firstLeading M r u ≠ ⊤ := by
  rw [firstLeading]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top h1)
    (tsum_ballWeight_mul_ne_top_of_pointwise_ne_top M r (qWeight u)
      (fun _ => ENNReal.ofReal_ne_top))

/-- A finite first cutoff moment makes the first sharp error finite. -/
theorem firstConnectedError_ne_top_of_one (r : ℝ) (u : Fin M.d → ℝ)
    (h1 : M.cutMoment 1 r ≠ ⊤) : firstConnectedError M r u ≠ ⊤ := by
  obtain ⟨C, hC, hCle⟩ := M.exists_directional_sq_le_srcNorm u
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (cutMoment_ne_top_of_one M r h1 3)) (firstConnectedError_le_ofReal_mul_cutMoment_three M u hC hCle)

/-- A finite first cutoff moment at a nonnegative radius makes the full second spatial mean,
and hence the second leading term, finite. -/
theorem secondLeading_ne_top_of_one (u : Fin M.d → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h1 : M.cutMoment 1 r ≠ ⊤) : secondLeading M r u ≠ ⊤ := by
  have hsp : (∫⁻ ω, spatialMomentENN (fun x => dotR u x ^ 2) (0 : M.V) ω
      ∂(M.cutLaw r)) ≠ ⊤ := by
    have h := M.displacementMoment_one_ne_top_of_one r hr h1 u
    simpa only [M2.displacementMoment, spatialMomentENN, dotR_eq_M2_dot, mul_one] using h
  rw [secondLeading, independentWeighted]
  exact ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top h1 hsp)

/-- The second mixed error is finite from one finite ordinary first moment. -/
theorem secondConnectedError_ne_top_of_one (u : Fin M.d → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h1 : M.cutMoment 1 r ≠ ⊤) : secondConnectedError M r u ≠ ⊤ := by
  rw [secondConnectedError_eq_lintegral]
  simpa only [dotR_eq_M2_dot] using (M.i58_remainders_ne_top_of_one u hr h1).2

end SourceModelData

/-- Finite-real conversion of the two-sided nonnegative comparisons. -/
theorem abs_toReal_sub_le_of_le_of_le_add {L R E : ℝ≥0∞}
    (hRL : R ≤ L) (hLRE : L ≤ R + E) (hL : L ≠ ⊤) (hE : E ≠ ⊤) :
    |L.toReal - R.toReal| ≤ E.toReal := by
  have hR : R ≠ ⊤ := ne_top_of_le_ne_top hL hRL
  have hlower : R.toReal ≤ L.toReal := ENNReal.toReal_mono hL hRL
  have hupper : L.toReal ≤ R.toReal + E.toReal := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hR, hE⟩) hLRE
    rwa [ENNReal.toReal_add hR hE] at h
  rw [abs_of_nonneg (sub_nonneg.mpr hlower)]
  linarith

namespace SourceModelData

variable (M : SourceModelData)

/-- Real first factoring estimate. Finiteness is proved from `cutMoment 1 ≠ ⊤`, not
from the invalid `toReal ⊤ = 0` convention. -/
theorem abs_firstLeading_toReal_sub_firstSeparated_le (r : ℝ) (u : Fin M.d → ℝ)
    (h1 : M.cutMoment 1 r ≠ ⊤) :
    |(firstLeading M r u).toReal - (firstSeparated M r u).toReal| ≤
      (firstConnectedError M r u).toReal :=
  abs_toReal_sub_le_of_le_of_le_add (firstSeparated_le_firstLeading M r u)
    (firstLeading_le_firstSeparated_add_firstConnectedError M r u)
    (firstLeading_ne_top_of_one M r u h1) (firstConnectedError_ne_top_of_one M r u h1)

/-- Real second factoring estimate with the exact `|B_r|` factor. -/
theorem abs_secondLeading_toReal_sub_secondSeparated_le (u : Fin M.d → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (h1 : M.cutMoment 1 r ≠ ⊤) :
    |(secondLeading M r u).toReal - (secondSeparated M r u).toReal| ≤
      (secondConnectedError M r u).toReal :=
  abs_toReal_sub_le_of_le_of_le_add (secondSeparated_le_secondLeading M r u)
    (secondLeading_le_secondSeparated_add_secondConnectedError M r u)
    (secondLeading_ne_top_of_one M u hr h1) (secondConnectedError_ne_top_of_one M u hr h1)

/-- The first separated term with the unit spatial moment simplified to the literal
product of the two cluster volumes. -/
theorem firstSeparated_eq_lintegral_volumes (r : ℝ) (u : Fin M.d → ℝ) :
    firstSeparated M r u = ∫⁻ ω, ∑' y, ballWeight M.S.ρ r y * qWeight u y *
      (indN y 0 ω * (clusterVol ω 0 * clusterVol ω y)) ∂(M.cutLaw r) := by
  rw [firstSeparated_eq_lintegral]
  refine lintegral_congr fun ω => ?_
  simp_rw [spatialMomentENN_const, ENNReal.ofReal_one, one_mul]
  exact tsum_congr fun y => by ring

/-- Real evaluation of the finite source-ball quadratic weight. -/
theorem tsum_ballWeight_qWeight_toReal (r : ℝ) (u : Fin M.d → ℝ) :
    (∑' y, ballWeight M.S.ρ r y * qWeight u y).toReal =
      ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2 := by
  classical
  have hpoint (y : M.V) : ballWeight M.S.ρ r y * qWeight u y =
      if y ∈ M.ball r then qWeight u y else 0 := by
    have hvec : (fun i => (y i : ℝ)) = toVec y := rfl
    by_cases hy : y ∈ M.ball r
    · have hρ : M.S.ρ (toVec y) ≤ r := hy
      simp [ballWeight, hvec, hρ, hy]
    · have hρ : ¬M.S.ρ (toVec y) ≤ r := hy
      simp [ballWeight, hvec, hρ, hy]
  simp_rw [hpoint]
  have hzero : ∀ y ∉ (M.finite_ball r).toFinset,
      (if y ∈ M.ball r then qWeight u y else 0) = 0 := by
    intro y hy
    simp only [Set.Finite.mem_toFinset] at hy
    simp [hy]
  rw [tsum_eq_sum hzero]
  have hfin : ∀ y ∈ (M.finite_ball r).toFinset,
      (if y ∈ M.ball r then qWeight u y else 0) ≠ ⊤ := by
    intro y hy
    by_cases h : y ∈ M.ball r <;> simp [h, qWeight]
  rw [ENNReal.toReal_sum hfin]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hy' : y ∈ M.ball r := (M.finite_ball r).mem_toFinset.mp hy
  simp [hy', qWeight, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- Exact real first leading term: no infinite mean is being assigned a finite value. -/
theorem firstLeading_toReal (r : ℝ) (u : Fin M.d → ℝ) :
    (firstLeading M r u).toReal = (M.cutMoment 1 r).toReal ^ 2 *
      ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2 := by
  rw [firstLeading, ENNReal.toReal_mul, ENNReal.toReal_pow, tsum_ballWeight_qWeight_toReal]

/-- Exact real second leading term, retaining the original window cardinality. -/
theorem secondLeading_toReal (r : ℝ) (u : Fin M.d → ℝ) :
    (secondLeading M r u).toReal = ((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal *
      (∫⁻ ω, spatialMomentENN (fun x => dotR u x ^ 2) (0 : M.V) ω ∂(M.cutLaw r)).toReal := by
  rw [secondLeading, independentWeighted, ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp only [ENNReal.toReal_natCast]
  ring

/-- Real first estimate with the source's printed `C r²` third-moment majorant. -/
theorem abs_first_factoring_le_ofReal_mul_cutMoment_three_toReal
    (u : Fin M.d → ℝ) {r C : ℝ} (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2)
    (h1 : M.cutMoment 1 r ≠ ⊤) :
    |(firstLeading M r u).toReal - (firstSeparated M r u).toReal| ≤
      (C * r ^ 2) * (M.cutMoment 3 r).toReal := by
  have hfin : ENNReal.ofReal (C * r ^ 2) * M.cutMoment 3 r ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (cutMoment_ne_top_of_one M r h1 3)
  have hm := ENNReal.toReal_mono hfin (firstConnectedError_le_ofReal_mul_cutMoment_three M u hC hCle)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hC (sq_nonneg r))] at hm
  exact (abs_firstLeading_toReal_sub_firstSeparated_le M r u h1).trans hm

/-- Real second estimate with the accepted fifth-moment majorant and unchanged
`C r² + 1` prefactor. -/
theorem abs_second_factoring_le_ofReal_add_one_mul_cutMoment_five_toReal
    (u : Fin M.d → ℝ) {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2)
    (h1 : M.cutMoment 1 r ≠ ⊤) :
    |(secondLeading M r u).toReal - (secondSeparated M r u).toReal| ≤
      (C * r ^ 2 + 1) * (M.cutMoment 5 r).toReal := by
  have hfin : ENNReal.ofReal (C * r ^ 2 + 1) * M.cutMoment 5 r ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (cutMoment_ne_top_of_one M r h1 5)
  have hm := ENNReal.toReal_mono hfin
    (secondConnectedError_le_ofReal_mul_cutMoment_five M u hr hC hCle)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (add_nonneg (mul_nonneg hC (sq_nonneg r)) zero_le_one)] at hm
  exact (abs_secondLeading_toReal_sub_secondSeparated_le M u hr h1).trans hm

end SourceModelData
end PercLib.CriticalLRP.I58Factoring

end
