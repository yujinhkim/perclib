/-
Supplementary work for Lemma I.5.27 (direction A, precursor of I.5.29).
The main device is Hölder's inequality on configuration × vertex space.  No
finite-cluster truncation or finite-moment premise is used.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I59
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # The extended-real Cauchy–Schwarz step for weighted cluster moments -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false

@[expose] public section

open scoped ENNReal NNReal BigOperators
open MeasureTheory

namespace PercLib.CriticalLRP.I527

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I59

noncomputable section

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The integrand on configuration × vertex space whose factors are the
cluster-volume weight and the spatial weight. -/
noncomputable def volumeWeightedIndicator (o : V) (m : ℕ) (w : V → ℝ≥0∞) :
    Config V × V → ℝ≥0∞ :=
  fun z => Percolation.cardFun (cluster z.1 o) ^ m *
    (cluster z.1 o).indicator (fun _ => w z.2) z.2

/-- Measurability of the product-space weighted indicator.  It is important
that this is joint measurability, not merely measurability in one coordinate. -/
theorem measurable_volumeWeightedIndicator (o : V) (m : ℕ) (w : V → ℝ≥0∞) :
    Measurable (volumeWeightedIndicator o m w) := by
  apply measurable_from_prod_countable_left
  intro x
  change Measurable fun ω : Config V => Percolation.cardFun (cluster ω o) ^ m *
    (cluster ω o).indicator (fun _ => w x) x
  exact ((Hrest.measurable_cardFun_cluster_canonical o).pow_const m).mul
    (measurable_const.indicator (measurableSet_cluster_mem o x))

/-- Tonelli evaluates the product-space integral as the volume-weighted
cluster spatial moment. -/
theorem lintegral_volumeWeightedIndicator (o : V) (m : ℕ) (w : V → ℝ≥0∞)
    (μ : Measure (Config V)) :
    (∫⁻ z, volumeWeightedIndicator o m w z ∂(μ.prod Measure.count)) =
      ∫⁻ ω, Percolation.cardFun (cluster ω o) ^ m * clusterSpatialSum w o ω ∂μ := by
  rw [lintegral_prod _ (measurable_volumeWeightedIndicator o m w).aemeasurable]
  apply lintegral_congr
  intro ω
  rw [lintegral_count]
  simp only [volumeWeightedIndicator, clusterSpatialSum]
  rw [ENNReal.tsum_mul_left]
  congr 1
  apply tsum_congr
  intro y
  by_cases hy : y ∈ cluster ω o <;> simp [Set.indicator, hy]

end

end PercLib.CriticalLRP.I527

#print axioms PercLib.CriticalLRP.I527.measurable_volumeWeightedIndicator
#print axioms PercLib.CriticalLRP.I527.lintegral_volumeWeightedIndicator

namespace PercLib.CriticalLRP.I527

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I59

noncomputable section

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The constant spatial weight sums to the genuine extended cardinality. -/
theorem clusterSpatialSum_one (o : V) (ω : Config V) :
    clusterSpatialSum (fun _ => (1 : ℝ≥0∞)) o ω =
      Percolation.cardFun (cluster ω o) := by
  rw [Percolation.cardFun_eq_encard, ← clusterVol_eq_encard, clusterVol_eq_tsum]
  apply tsum_congr
  intro y
  by_cases hy : y ∈ cluster ω o <;> simp [Set.indicator, hy]

/-- Multiplying the volume indicator by a spatial indicator preserves both
weights. -/
theorem volumeWeightedIndicator_mul (o : V) (m : ℕ) (w : V → ℝ≥0∞) :
    (volumeWeightedIndicator o m (fun _ => (1 : ℝ≥0∞)) *
      volumeWeightedIndicator o 0 w) = volumeWeightedIndicator o m w := by
  funext z
  by_cases hz : z.2 ∈ cluster z.1 o <;>
    simp [volumeWeightedIndicator, Set.indicator, hz]

/-- Squaring the unit spatial indicator doubles exactly the volume exponent. -/
theorem volumeWeightedIndicator_rpow_two_one (o : V) (m : ℕ) (z : Config V × V) :
    (volumeWeightedIndicator o m (fun _ => (1 : ℝ≥0∞)) z) ^ (2 : ℝ) =
      volumeWeightedIndicator o (2 * m) (fun _ => (1 : ℝ≥0∞)) z := by
  unfold volumeWeightedIndicator
  by_cases hz : z.2 ∈ cluster z.1 o
  · rw [Set.indicator_of_mem hz]
    simp only [ENNReal.rpow_ofNat, mul_one]
    rw [← pow_mul, Nat.mul_comm]
  · rw [Set.indicator_of_notMem hz]
    simp

/-- Squaring a spatial indicator squares its spatial weight. -/
theorem volumeWeightedIndicator_rpow_two (o : V) (w : V → ℝ≥0∞) (z : Config V × V) :
    (volumeWeightedIndicator o 0 w z) ^ (2 : ℝ) =
      volumeWeightedIndicator o 0 (fun x => (w x) ^ 2) z := by
  by_cases hz : z.2 ∈ cluster z.1 o <;>
    simp [volumeWeightedIndicator, Set.indicator, hz]

/-- **Extended-real Cauchy–Schwarz for a volume-weighted spatial cluster
moment.**  The proof uses counting measure on the vertex coordinate, so it
also remains valid on infinite clusters. -/
theorem cluster_moment_spatial_cs (o : V) {n : ℕ} (hn : 1 ≤ n) (w : V → ℝ≥0∞)
    (μ : Measure (Config V)) :
    (∫⁻ ω, Percolation.cardFun (cluster ω o) ^ (n - 1) * clusterSpatialSum w o ω ∂μ) ≤
      (∫⁻ ω, Percolation.cardFun (cluster ω o) ^ (2 * n - 1) ∂μ) ^ (1 / (2 : ℝ)) *
        (∫⁻ ω, clusterSpatialSum (fun x => (w x) ^ 2) o ω ∂μ) ^ (1 / (2 : ℝ)) := by
  let F := volumeWeightedIndicator o (n - 1) (fun _ => (1 : ℝ≥0∞))
  let G := volumeWeightedIndicator o 0 w
  have hpq : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.prod Measure.count) hpq
    (measurable_volumeWeightedIndicator o (n - 1) (fun _ => (1 : ℝ≥0∞))).aemeasurable
    (measurable_volumeWeightedIndicator o 0 w).aemeasurable
  have hprod : (∫⁻ z, (F * G) z ∂(μ.prod Measure.count)) =
      ∫⁻ ω, Percolation.cardFun (cluster ω o) ^ (n - 1) * clusterSpatialSum w o ω ∂μ := by
    rw [show F * G = volumeWeightedIndicator o (n - 1) w from
      volumeWeightedIndicator_mul o (n - 1) w]
    exact lintegral_volumeWeightedIndicator o (n - 1) w μ
  have hF : (∫⁻ z, F z ^ (2 : ℝ) ∂(μ.prod Measure.count)) =
      ∫⁻ ω, Percolation.cardFun (cluster ω o) ^ (2 * n - 1) ∂μ := by
    rw [show (fun z => F z ^ (2 : ℝ)) =
        volumeWeightedIndicator o (2 * (n - 1)) (fun _ => (1 : ℝ≥0∞)) from
      funext (volumeWeightedIndicator_rpow_two_one o (n - 1))]
    rw [lintegral_volumeWeightedIndicator]
    apply lintegral_congr
    intro ω
    rw [clusterSpatialSum_one, ← pow_succ]
    congr 1
    omega
  have hG : (∫⁻ z, G z ^ (2 : ℝ) ∂(μ.prod Measure.count)) =
      ∫⁻ ω, clusterSpatialSum (fun x => (w x) ^ 2) o ω ∂μ := by
    rw [show (fun z => G z ^ (2 : ℝ)) =
        volumeWeightedIndicator o 0 (fun x => (w x) ^ 2) from
      funext (volumeWeightedIndicator_rpow_two o w)]
    rw [lintegral_volumeWeightedIndicator]
    simp
  rw [hprod, hF, hG] at h
  exact h

end

end PercLib.CriticalLRP.I527

#print axioms PercLib.CriticalLRP.I527.clusterSpatialSum_one
#print axioms PercLib.CriticalLRP.I527.volumeWeightedIndicator_mul
#print axioms PercLib.CriticalLRP.I527.volumeWeightedIndicator_rpow_two_one
#print axioms PercLib.CriticalLRP.I527.volumeWeightedIndicator_rpow_two
#print axioms PercLib.CriticalLRP.I527.cluster_moment_spatial_cs

namespace PercLib.CriticalLRP.I527

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I59

noncomputable section

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Measurability of any extended-real weighted labelled cluster sum. -/
theorem measurable_clusterWeightedSum (o : V) {n : ℕ} (W : (Fin n → V) → ℝ≥0∞) :
    Measurable (clusterWeightedSum o W) := by
  unfold clusterWeightedSum
  exact Measurable.tsum fun x => measurable_const.mul
    (measurable_const.indicator (I417A.measurableSet_labelEvent o x))

/-- The common-cluster indicator is the product of the one-point indicators. -/
theorem labelEvent_indicator_eq_prod (o : V) {n : ℕ} (x : Fin n → V) (ω : Config V) :
    (I417A.labelEvent o x).indicator (fun _ => (1 : ℝ≥0∞)) ω =
      ∏ i, (cluster ω o).indicator (fun _ => (1 : ℝ≥0∞)) (x i) := by
  classical
  by_cases hall : ∀ i, x i ∈ cluster ω o
  · have h : ω ∈ I417A.labelEvent o x := by
      rw [I417A.labelEvent_eq_iInter]
      exact Set.mem_iInter.mpr hall
    rw [Set.indicator_of_mem h]
    symm
    apply Finset.prod_eq_one
    intro i hi
    rw [Set.indicator_of_mem (hall i)]
  · have h : ω ∉ I417A.labelEvent o x := by
      intro hlab
      apply hall
      rw [I417A.labelEvent_eq_iInter] at hlab
      exact Set.mem_iInter.mp hlab
    rw [Set.indicator_of_notMem h]
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by
      simp [Set.indicator_of_notMem hi])).symm

/-- A spatial weight carried by one labelled coordinate factors into the
volume power times the corresponding one-point cluster sum. -/
theorem clusterWeightedSum_single (o : V) {n : ℕ} (i : Fin n) (w : V → ℝ≥0∞)
    (ω : Config V) :
    clusterWeightedSum o (fun x => w (x i)) ω =
      Percolation.cardFun (cluster ω o) ^ (n - 1) * clusterSpatialSum w o ω := by
  unfold clusterWeightedSum
  simp_rw [labelEvent_indicator_eq_prod]
  have h := tsum_pi_mul_prod (fun y => (cluster ω o).indicator (fun _ => (1 : ℝ≥0∞)) y) w i
  simp only [Fintype.card_fin] at h
  rw [h]
  have h1 : (∑' y : V, (cluster ω o).indicator (fun _ => (1 : ℝ≥0∞)) y) =
      Percolation.cardFun (cluster ω o) := by
    rw [← clusterSpatialSum_one o ω]
    simp [clusterSpatialSum]
  rw [h1]
  exact mul_comm _ _

/-- The positive-total-exponent AM–GM step, separated from the later
Cauchy–Schwarz estimate.  It does not invoke a tree-graph upper bound. -/
theorem clusterWeightedSum_amgm_le (μ : Measure (Config V)) (o : V)
    {n : ℕ} (q : Fin n → ℝ) (A : Fin n → V → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hP : 0 < ∑ i, q i) (hA0 : ∀ i y, 0 ≤ A i y) :
    (∫⁻ ω, clusterWeightedSum o
        (fun x => ∏ i, ENNReal.ofReal (A i (x i) ^ q i)) ω ∂μ) ≤
      Finset.univ.sup fun i => ∫⁻ ω,
        Percolation.cardFun (cluster ω o) ^ (n - 1) *
          clusterSpatialSum (fun y => ENNReal.ofReal (A i y ^ (∑ j, q j))) o ω ∂μ := by
  classical
  let P : ℝ := ∑ i, q i
  let C : Fin n → ℝ≥0∞ := fun i => ENNReal.ofReal (q i / P)
  let Q : Fin n → ℝ≥0∞ := fun i => ∫⁻ ω,
    Percolation.cardFun (cluster ω o) ^ (n - 1) *
      clusterSpatialSum (fun y => ENNReal.ofReal (A i y ^ P)) o ω ∂μ
  have hP0 : 0 ≤ P := hP.le
  have hgm : ∀ x : Fin n → V,
      (∏ i, ENNReal.ofReal (A i (x i) ^ q i)) ≤
        ∑ i, C i * ENNReal.ofReal (A i (x i) ^ P) := by
    intro x
    have hr := TreeExpansion.prod_rpow_le_sum_div (fun i => A i (x i)) q
      (fun i => hA0 i (x i)) hq hP
    calc
      (∏ i, ENNReal.ofReal (A i (x i) ^ q i)) =
          ENNReal.ofReal (∏ i, A i (x i) ^ q i) :=
        (ENNReal.ofReal_prod_of_nonneg
          (fun i _ => Real.rpow_nonneg (hA0 i (x i)) _)).symm
      _ ≤ ENNReal.ofReal (∑ i, (q i / P) * A i (x i) ^ P) :=
        ENNReal.ofReal_le_ofReal hr
      _ = ∑ i, C i * ENNReal.ofReal (A i (x i) ^ P) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        · apply Finset.sum_congr rfl
          intro i hi
          exact ENNReal.ofReal_mul (div_nonneg (hq i) hP0)
        · intro i hi
          exact mul_nonneg (div_nonneg (hq i) hP0)
            (Real.rpow_nonneg (hA0 i (x i)) _)
  have hpoint : ∀ ω,
      clusterWeightedSum o (fun x => ∏ i, ENNReal.ofReal (A i (x i) ^ q i)) ω ≤
        ∑ i, C i * clusterWeightedSum o
          (fun x => ENNReal.ofReal (A i (x i) ^ P)) ω := by
    intro ω
    unfold clusterWeightedSum
    calc
      (∑' x : Fin n → V, (∏ i, ENNReal.ofReal (A i (x i) ^ q i)) *
          (I417A.labelEvent o x).indicator (fun _ => 1) ω) ≤
        ∑' x : Fin n → V, (∑ i, C i * ENNReal.ofReal (A i (x i) ^ P)) *
          (I417A.labelEvent o x).indicator (fun _ => 1) ω := by
        apply ENNReal.tsum_le_tsum
        intro x
        gcongr
        exact hgm x
      _ = ∑' x : Fin n → V, ∑ i, C i *
          (ENNReal.ofReal (A i (x i) ^ P) *
            (I417A.labelEvent o x).indicator (fun _ => 1) ω) := by
        apply tsum_congr
        intro x
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = ∑ i, C i * ∑' x : Fin n → V, ENNReal.ofReal (A i (x i) ^ P) *
          (I417A.labelEvent o x).indicator (fun _ => 1) ω := by
        rw [tsum_finite_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [ENNReal.tsum_mul_left]
  have hweights : ∑ i, C i = 1 := by
    have hr : (∑ i, q i / P) = 1 := by
      rw [← Finset.sum_div]
      exact div_self hP.ne'
    calc
      (∑ i, C i) = ENNReal.ofReal (∑ i, q i / P) :=
        (ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (hq i) hP0)).symm
      _ = 1 := by rw [hr, ENNReal.ofReal_one]
  calc
    (∫⁻ ω, clusterWeightedSum o
        (fun x => ∏ i, ENNReal.ofReal (A i (x i) ^ q i)) ω ∂μ) ≤
      ∫⁻ ω, ∑ i, C i * clusterWeightedSum o
        (fun x => ENNReal.ofReal (A i (x i) ^ P)) ω ∂μ :=
      lintegral_mono hpoint
    _ = ∑ i, C i * ∫⁻ ω, clusterWeightedSum o
        (fun x => ENNReal.ofReal (A i (x i) ^ P)) ω ∂μ := by
      rw [lintegral_finsetSum]
      · apply Finset.sum_congr rfl
        intro i hi
        exact lintegral_const_mul _ (measurable_clusterWeightedSum o _)
      · intro i hi
        exact measurable_const.mul (measurable_clusterWeightedSum o _)
    _ ≤ ∑ i, C i * Q i := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left ?_ (zero_le)
      apply lintegral_mono
      intro ω
      exact (clusterWeightedSum_single o i (fun y => ENNReal.ofReal (A i y ^ P)) ω).le
    _ ≤ ∑ i, C i * (Finset.univ.sup Q) := by
      apply Finset.sum_le_sum
      intro i hi
      gcongr
      exact Finset.le_sup (f := Q) (Finset.mem_univ i)
    _ = Finset.univ.sup Q := by rw [← Finset.sum_mul, hweights, one_mul]

/-- The arbitrary-monomial positive-degree estimate obtained by composing
AM–GM with product-space Cauchy–Schwarz.  The two remaining factors are the
actual odd volume moment and the actual squared spatial moment. -/
theorem clusterWeightedSum_amgm_cs_le (μ : Measure (Config V)) (o : V)
    {n : ℕ} (hn : 1 ≤ n) (q : Fin n → ℝ) (A : Fin n → V → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hP : 0 < ∑ i, q i) (hA0 : ∀ i y, 0 ≤ A i y) :
    (∫⁻ ω, clusterWeightedSum o
        (fun x => ∏ i, ENNReal.ofReal (A i (x i) ^ q i)) ω ∂μ) ≤
      Finset.univ.sup fun i =>
        (∫⁻ ω, Percolation.cardFun (cluster ω o) ^ (2 * n - 1) ∂μ) ^ (1 / (2 : ℝ)) *
          (∫⁻ ω, clusterSpatialSum
            (fun y => (ENNReal.ofReal (A i y ^ (∑ j, q j))) ^ 2) o ω ∂μ) ^ (1 / (2 : ℝ)) := by
  refine (clusterWeightedSum_amgm_le μ o q A hq hP hA0).trans ?_
  apply Finset.sup_le
  intro i hi
  exact (cluster_moment_spatial_cs o hn _ μ).trans
    (Finset.le_sup (f := fun i =>
      (∫⁻ ω, Percolation.cardFun (cluster ω o) ^ (2 * n - 1) ∂μ) ^ (1 / (2 : ℝ)) *
        (∫⁻ ω, clusterSpatialSum
          (fun y => (ENNReal.ofReal (A i y ^ (∑ j, q j))) ^ 2) o ω ∂μ) ^ (1 / (2 : ℝ)))
      (Finset.mem_univ i))

end

end PercLib.CriticalLRP.I527

#print axioms PercLib.CriticalLRP.I527.measurable_clusterWeightedSum
#print axioms PercLib.CriticalLRP.I527.labelEvent_indicator_eq_prod
#print axioms PercLib.CriticalLRP.I527.clusterWeightedSum_single
#print axioms PercLib.CriticalLRP.I527.clusterWeightedSum_amgm_le
#print axioms PercLib.CriticalLRP.I527.clusterWeightedSum_amgm_cs_le
