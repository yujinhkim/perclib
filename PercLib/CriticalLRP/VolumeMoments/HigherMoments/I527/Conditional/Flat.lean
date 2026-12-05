module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.Defs
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I527.SourceMono.Main

/-! # Flattened AM–GM for Lemma I.5.27

All linear factors of all monomials are weighted equally.  This is the source's
maximum over both the monomial index and the direction index, without the
extra degree loss caused by first taking an additive envelope. -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

@[expose] public section

open scoped ENNReal NNReal BigOperators Topology
open MeasureTheory Filter

namespace PercLib.CriticalLRP.I527

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I59
open PercLib.CriticalLRP.Orchestration

noncomputable section

/-- **Flattened monomial AM–GM.**  There are exactly `totalDegree M P`
weighted linear factors on the right. -/
theorem prod_abs_eval_le_flat (M : SourceModelData) {n : ℕ} (P : Fin n → SourceMonomial M.d)
    (hP : 0 < totalDegree M P) (x : Fin n → M.V) :
    (∏ i, |(P i).eval (x i)|) ≤
      ∑ i, ∑ j, (1 / (totalDegree M P : ℝ)) *
        |latticeDot (x i) ((P i).direction j)| ^ (totalDegree M P : ℝ) := by
  let ι := Σ i, Fin (P i).degree
  let a : ι → ℝ := fun z => |latticeDot (x z.1) ((P z.1).direction z.2)|
  have ha : ∀ z, 0 ≤ a z := fun z => abs_nonneg _
  have hq : ∀ _z : ι, 0 ≤ (1 : ℝ) := fun _ => zero_le_one
  have hcard : (Fintype.card ι : ℝ) = (totalDegree M P : ℝ) := by
    simp [ι, totalDegree]
  have hsum : 0 < ∑ _z : ι, (1 : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [hcard]
    exact_mod_cast hP
  have h := TreeExpansion.prod_rpow_le_sum_div a (fun _ : ι => (1 : ℝ))
    ha hq hsum
  have hprod : (∏ z, a z ^ (1 : ℝ)) = ∏ i, |(P i).eval (x i)| := by
    simp [a, ι, SourceMonomial.eval, Fintype.prod_sigma, Finset.abs_prod]
  rw [hprod] at h
  refine h.trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
  rw [Fintype.sum_sigma]
/-- The integrated flattened AM–GM bound at the actual cutoff law. -/
theorem source_monomial_lintegral_le_flat (M : SourceModelData) {n : ℕ}
    (r : ℝ) (P : Fin n → SourceMonomial M.d)
    (hP : 0 < totalDegree M P) :
    (∫⁻ ω, clusterWeightedSum 0
        (fun x => ∏ i, ENNReal.ofReal |(P i).eval (x i)|) ω ∂(M.cutLaw r)) ≤
      ∑ i, ∑ j, ENNReal.ofReal (1 / (totalDegree M P : ℝ)) *
        (∫⁻ ω, Percolation.cardFun (cluster ω 0) ^ (n - 1) *
          clusterSpatialSum
            (fun y => ENNReal.ofReal
              (|latticeDot y ((P i).direction j)| ^ (totalDegree M P : ℝ)))
            0 ω ∂(M.cutLaw r)) := by
  letI : MeasurableSpace M.V := ⊤
  letI : MeasurableSingletonClass M.V := inferInstance
  let c : ℝ≥0∞ := ENNReal.ofReal (1 / (totalDegree M P : ℝ))
  have hc : 0 ≤ (1 / (totalDegree M P : ℝ)) := by
    positivity
  have hgm : ∀ x : Fin n → M.V,
      (∏ i, ENNReal.ofReal |(P i).eval (x i)|) ≤
        ∑ i, ∑ j, c * ENNReal.ofReal
          (|latticeDot (x i) ((P i).direction j)| ^ (totalDegree M P : ℝ)) := by
    intro x
    calc
      (∏ i, ENNReal.ofReal |(P i).eval (x i)|) =
          ENNReal.ofReal (∏ i, |(P i).eval (x i)|) :=
        (ENNReal.ofReal_prod_of_nonneg (fun i _ => abs_nonneg _)).symm
      _ ≤ ENNReal.ofReal (∑ i, ∑ j, (1 / (totalDegree M P : ℝ)) *
          |latticeDot (x i) ((P i).direction j)| ^ (totalDegree M P : ℝ)) :=
        ENNReal.ofReal_le_ofReal (prod_abs_eval_le_flat M P hP x)
      _ = _ := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        · apply Finset.sum_congr rfl
          intro i hi
          rw [ENNReal.ofReal_sum_of_nonneg]
          · apply Finset.sum_congr rfl
            intro j hj
            exact ENNReal.ofReal_mul hc
          · intro j hj
            exact mul_nonneg hc (Real.rpow_nonneg (abs_nonneg _) _)
        · intro i hi
          exact Finset.sum_nonneg fun j _ =>
            mul_nonneg hc (Real.rpow_nonneg (abs_nonneg _) _)
  have hpoint : ∀ ω,
      clusterWeightedSum 0
          (fun x => ∏ i, ENNReal.ofReal |(P i).eval (x i)|) ω ≤
        ∑ i, ∑ j, c * clusterWeightedSum 0 (fun x =>
          ENNReal.ofReal
            (|latticeDot (x i) ((P i).direction j)| ^ (totalDegree M P : ℝ))) ω := by
    intro ω
    unfold clusterWeightedSum
    calc
      (∑' x : Fin n → M.V, (∏ i, ENNReal.ofReal |(P i).eval (x i)|) *
          (I417A.labelEvent 0 x).indicator (fun _ => 1) ω) ≤
        ∑' x : Fin n → M.V, (∑ i, ∑ j, c * ENNReal.ofReal
          (|latticeDot (x i) ((P i).direction j)| ^ (totalDegree M P : ℝ))) *
            (I417A.labelEvent 0 x).indicator (fun _ => 1) ω := by
          apply ENNReal.tsum_le_tsum
          intro x
          exact mul_le_mul_of_nonneg_right (hgm x) zero_le
      _ = ∑' x : Fin n → M.V, ∑ i, ∑ j, c *
          (ENNReal.ofReal
            (|latticeDot (x i) ((P i).direction j)| ^ (totalDegree M P : ℝ)) *
              (I417A.labelEvent 0 x).indicator (fun _ => 1) ω) := by
          apply tsum_congr
          intro x
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j hj
          ring
      _ = ∑ i, ∑ j, c * ∑' x : Fin n → M.V, ENNReal.ofReal
          (|latticeDot (x i) ((P i).direction j)| ^ (totalDegree M P : ℝ)) *
            (I417A.labelEvent 0 x).indicator (fun _ => 1) ω := by
          rw [tsum_finite_sum]
          apply Finset.sum_congr rfl
          intro i hi
          rw [tsum_finite_sum]
          apply Finset.sum_congr rfl
          intro j hj
          rw [ENNReal.tsum_mul_left]
  calc
    (∫⁻ ω, clusterWeightedSum 0
        (fun x => ∏ i, ENNReal.ofReal |(P i).eval (x i)|) ω ∂(M.cutLaw r)) ≤
      ∫⁻ ω, ∑ i, ∑ j, c * clusterWeightedSum 0 (fun x =>
        ENNReal.ofReal
          (|latticeDot (x i) ((P i).direction j)| ^ (totalDegree M P : ℝ))) ω
        ∂(M.cutLaw r) := lintegral_mono hpoint
    _ = ∑ i, ∑ j, c * ∫⁻ ω, clusterWeightedSum 0 (fun x =>
        ENNReal.ofReal
          (|latticeDot (x i) ((P i).direction j)| ^ (totalDegree M P : ℝ))) ω
        ∂(M.cutLaw r) := by
      rw [lintegral_finsetSum]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [lintegral_finsetSum]
        · apply Finset.sum_congr rfl
          intro j hj
          exact lintegral_const_mul _ (measurable_clusterWeightedSum _ _)
        · intro j hj
          exact measurable_const.mul (measurable_clusterWeightedSum _ _)
      · intro i hi
        exact Finset.measurable_sum _ fun j _ =>
          measurable_const.mul (measurable_clusterWeightedSum _ _)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left ?_ zero_le
      apply lintegral_mono
      intro ω
      exact (clusterWeightedSum_single 0 i (fun y => ENNReal.ofReal
        (|latticeDot y ((P i).direction j)| ^ (totalDegree M P : ℝ))) ω).le

/-- Flattened AM–GM followed by Cauchy–Schwarz.  Every remaining spatial factor
is a genuine directional `2p`-moment integrand, with no envelope coefficient. -/
theorem source_monomial_amgm_cs_flat_le (M : SourceModelData) {n : ℕ}
    (hn : 1 ≤ n) (r : ℝ) (P : Fin n → SourceMonomial M.d)
    (hP : 0 < totalDegree M P) :
    (∫⁻ ω, clusterWeightedSum 0
        (fun x => ∏ i, ENNReal.ofReal |(P i).eval (x i)|) ω ∂(M.cutLaw r)) ≤
      ∑ i, ∑ j, ENNReal.ofReal (1 / (totalDegree M P : ℝ)) *
        ((∫⁻ ω, Percolation.cardFun (cluster ω 0) ^ (2 * n - 1)
              ∂(M.cutLaw r)) ^ (1 / (2 : ℝ)) *
          (∫⁻ ω, clusterSpatialSum (fun y =>
              (ENNReal.ofReal
                (|latticeDot y ((P i).direction j)| ^ (totalDegree M P : ℝ))) ^ 2)
            0 ω ∂(M.cutLaw r)) ^ (1 / (2 : ℝ))) := by
  letI : MeasurableSpace M.V := ⊤
  letI : MeasurableSingletonClass M.V := inferInstance
  refine (source_monomial_lintegral_le_flat M r P hP).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  gcongr
  exact cluster_moment_spatial_cs 0 hn _ (M.cutLaw r)

/-- Squaring a real `p`-power of an absolute value gives the ordinary `2p`-th
power. -/
theorem ofReal_abs_rpow_sq (a : ℝ) (p : ℕ) :
    ENNReal.ofReal ((|a| ^ (p : ℝ)) ^ 2) = ENNReal.ofReal (a ^ (2 * p)) := by
  congr 1
  calc
    (|a| ^ (p : ℝ)) ^ 2 = |a| ^ ((p : ℝ) * 2) :=
      (Real.rpow_mul_natCast (abs_nonneg a) (p : ℝ) 2).symm
    _ = |a| ^ (2 * p) := by
      rw [show (p : ℝ) * 2 = ((2 * p : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    _ = a ^ (2 * p) := pow_abs_two_mul a

/-- The squared directional factor left by flattened AM–GM is exactly the
integrand of `M2.displacementMoment`. -/
theorem clusterSpatialSum_abs_rpow_sq_eq (M : SourceModelData)
    (p : ℕ) (u : Fin M.d → ℝ) (ω : Config M.V) :
    clusterSpatialSum
        (fun y => (ENNReal.ofReal (|latticeDot y u| ^ (p : ℝ))) ^ 2) 0 ω =
      spatialMomentENN (fun x => M2.dot (toVec x) u ^ (2 * p)) 0 ω := by
  unfold clusterSpatialSum spatialMomentENN
  apply tsum_congr
  intro y
  by_cases hy : y ∈ cluster ω (0 : M.V)
  · simp only [Set.indicator_of_mem hy, mul_one]
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg (abs_nonneg _) _) 2,
      ofReal_abs_rpow_sq]
    rfl
  · simp [Set.indicator_of_notMem hy]

/-- Integrated form: the raw spatial factor is the genuine `2p`-th directional
moment, not a surrogate or a finite-window substitute. -/
theorem lintegral_clusterSpatialSum_abs_rpow_sq_eq (M : SourceModelData)
    (p : ℕ) (r : ℝ) (u : Fin M.d → ℝ) :
    (∫⁻ ω, clusterSpatialSum
        (fun y => (ENNReal.ofReal (|latticeDot y u| ^ (p : ℝ))) ^ 2)
        0 ω ∂(M.cutLaw r)) = M2.displacementMoment M p r u := by
  rw [M2.displacementMoment_eq_spatialMomentENN]
  apply lintegral_congr
  exact clusterSpatialSum_abs_rpow_sq_eq M p u

end

end PercLib.CriticalLRP.I527

#print axioms PercLib.CriticalLRP.I527.prod_abs_eval_le_flat
#print axioms PercLib.CriticalLRP.I527.source_monomial_lintegral_le_flat
#print axioms PercLib.CriticalLRP.I527.source_monomial_amgm_cs_flat_le
#print axioms PercLib.CriticalLRP.I527.ofReal_abs_rpow_sq
#print axioms PercLib.CriticalLRP.I527.clusterSpatialSum_abs_rpow_sq_eq
#print axioms PercLib.CriticalLRP.I527.lintegral_clusterSpatialSum_abs_rpow_sq_eq
