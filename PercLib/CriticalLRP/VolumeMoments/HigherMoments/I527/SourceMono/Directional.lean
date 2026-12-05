module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I527.SourceMono.Monomial

/-! # Directional spatial-moment form of the I.5.27 middle estimate -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false
set_option linter.style.haveILetI false

@[expose] public section

open scoped ENNReal NNReal BigOperators
open MeasureTheory

namespace PercLib.CriticalLRP.I527

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I59

noncomputable section

variable {V : Type*} [Countable V]

/-- Measurability of an arbitrary extended-real spatial cluster sum. -/
theorem measurable_clusterSpatialSum (B : V → ℝ≥0∞) (o : V) :
    Measurable (clusterSpatialSum B o) := by
  unfold clusterSpatialSum
  exact Measurable.tsum fun y => measurable_const.mul
    (measurable_const.indicator (measurableSet_cluster_mem o y))

variable {d : ℕ}

/-- Pointwise directional bound for the squared spatial envelope. -/
theorem clusterSpatialSum_envelope_rpow_sq_le (P : SourceMonomial d)
    {p : ℝ} (hp : 0 < p) (o : Fin d → ℤ) (ω : Config (Fin d → ℤ)) :
    clusterSpatialSum (fun y => (ENNReal.ofReal (P.envelope y ^ p)) ^ 2) o ω ≤
      ENNReal.ofReal ((P.degree : ℝ) ^ (max (2 * p - 1) 0)) *
        ∑ j, clusterSpatialSum
          (fun y => ENNReal.ofReal ((|latticeDot y (P.direction j)| ^ p) ^ 2)) o ω := by
  let C : ℝ := (P.degree : ℝ) ^ (max (2 * p - 1) 0)
  let c : ℝ≥0∞ := ENNReal.ofReal C
  have hreal : ∀ y : Fin d → ℤ,
      (ENNReal.ofReal (P.envelope y ^ p)) ^ 2 ≤
        c * ∑ j, ENNReal.ofReal ((|latticeDot y (P.direction j)| ^ p) ^ 2) := by
    intro y
    calc
      (ENNReal.ofReal (P.envelope y ^ p)) ^ 2 =
          ENNReal.ofReal ((P.envelope y ^ p) ^ 2) :=
        (ENNReal.ofReal_pow (Real.rpow_nonneg (P.envelope_nonneg y) p) 2).symm
      _ ≤ ENNReal.ofReal (C * ∑ j, (|latticeDot y (P.direction j)| ^ p) ^ 2) :=
        ENNReal.ofReal_le_ofReal (P.envelope_rpow_sq_le y hp)
      _ = c * ENNReal.ofReal (∑ j, (|latticeDot y (P.direction j)| ^ p) ^ 2) := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      _ = c * ∑ j, ENNReal.ofReal ((|latticeDot y (P.direction j)| ^ p) ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro j hj
        positivity
  unfold clusterSpatialSum
  calc
    (∑' y : Fin d → ℤ, (ENNReal.ofReal (P.envelope y ^ p)) ^ 2 *
        (cluster ω o).indicator (fun _ => 1) y) ≤
      ∑' y : Fin d → ℤ, (c * ∑ j, ENNReal.ofReal
        ((|latticeDot y (P.direction j)| ^ p) ^ 2)) *
          (cluster ω o).indicator (fun _ => 1) y := by
      apply ENNReal.tsum_le_tsum
      intro y
      exact mul_le_mul_of_nonneg_right (hreal y) zero_le
    _ = c * ∑' y : Fin d → ℤ, ∑ j, (ENNReal.ofReal
        ((|latticeDot y (P.direction j)| ^ p) ^ 2) *
          (cluster ω o).indicator (fun _ => 1) y) := by
      calc
        (∑' y : Fin d → ℤ, (c * ∑ j, ENNReal.ofReal
          ((|latticeDot y (P.direction j)| ^ p) ^ 2)) *
            (cluster ω o).indicator (fun _ => 1) y) =
          ∑' y : Fin d → ℤ, c * ∑ j, (ENNReal.ofReal
            ((|latticeDot y (P.direction j)| ^ p) ^ 2) *
              (cluster ω o).indicator (fun _ => 1) y) := by
          apply tsum_congr
          intro y
          rw [mul_assoc, Finset.sum_mul]
        _ = _ := ENNReal.tsum_mul_left
    _ = c * ∑ j, ∑' y : Fin d → ℤ, ENNReal.ofReal
        ((|latticeDot y (P.direction j)| ^ p) ^ 2) *
          (cluster ω o).indicator (fun _ => 1) y := by
      rw [tsum_finite_sum]

/-- Integrated directional form, with exact degree-dependent coefficient. -/
theorem lintegral_clusterSpatialSum_envelope_rpow_sq_le (P : SourceMonomial d)
    {p : ℝ} (hp : 0 < p) (μ : Measure (Config (Fin d → ℤ))) (o : Fin d → ℤ) :
    (∫⁻ ω, clusterSpatialSum (fun y => (ENNReal.ofReal (P.envelope y ^ p)) ^ 2)
        o ω ∂μ) ≤
      ENNReal.ofReal ((P.degree : ℝ) ^ (max (2 * p - 1) 0)) *
        ∑ j, ∫⁻ ω, clusterSpatialSum
          (fun y => ENNReal.ofReal ((|latticeDot y (P.direction j)| ^ p) ^ 2)) o ω ∂μ := by
  calc
    (∫⁻ ω, clusterSpatialSum (fun y => (ENNReal.ofReal (P.envelope y ^ p)) ^ 2)
        o ω ∂μ) ≤
      ∫⁻ ω, ENNReal.ofReal ((P.degree : ℝ) ^ (max (2 * p - 1) 0)) *
        ∑ j, clusterSpatialSum
          (fun y => ENNReal.ofReal ((|latticeDot y (P.direction j)| ^ p) ^ 2)) o ω ∂μ :=
      lintegral_mono (clusterSpatialSum_envelope_rpow_sq_le P hp o)
    _ = ENNReal.ofReal ((P.degree : ℝ) ^ (max (2 * p - 1) 0)) *
        ∑ j, ∫⁻ ω, clusterSpatialSum
          (fun y => ENNReal.ofReal ((|latticeDot y (P.direction j)| ^ p) ^ 2)) o ω ∂μ := by
      rw [lintegral_const_mul _
        (Finset.measurable_sum _ fun j _ => measurable_clusterSpatialSum _ o)]
      congr 1
      apply lintegral_finsetSum
      intro j hj
      exact measurable_clusterSpatialSum _ o

end

end PercLib.CriticalLRP.I527

#print axioms PercLib.CriticalLRP.I527.measurable_clusterSpatialSum
#print axioms PercLib.CriticalLRP.I527.clusterSpatialSum_envelope_rpow_sq_le
#print axioms PercLib.CriticalLRP.I527.lintegral_clusterSpatialSum_envelope_rpow_sq_le

namespace PercLib.CriticalLRP.I527

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I59
open PercLib.CriticalLRP.Orchestration

noncomputable section

/-- Fully directional form of the arbitrary normalized-source estimate.  The
sum over `j` is finite for every monomial, and the coefficient is explicit. -/
theorem source_monomial_amgm_cs_directional_le (M : SourceModelData) {n : ℕ}
    (hn : 1 ≤ n) (r : ℝ) (P : Fin n → SourceMonomial M.d)
    (hP : 0 < totalDegree M P) :
    (∫⁻ ω, clusterWeightedSum 0
        (fun x => ∏ i, ENNReal.ofReal |(P i).eval (x i)|) ω ∂(M.cutLaw r)) ≤
      Finset.univ.sup fun i =>
        (∫⁻ ω, Percolation.cardFun (cluster ω 0) ^ (2 * n - 1) ∂(M.cutLaw r)) ^
            (1 / (2 : ℝ)) *
          (ENNReal.ofReal (((P i).degree : ℝ) ^
              (max (2 * (totalDegree M P : ℝ) - 1) 0)) *
            ∑ j, ∫⁻ ω, clusterSpatialSum
              (fun y => ENNReal.ofReal
                ((|latticeDot y ((P i).direction j)| ^ (totalDegree M P : ℝ)) ^ 2))
                0 ω ∂(M.cutLaw r)) ^ (1 / (2 : ℝ)) := by
  letI : MeasurableSpace M.V := ⊤
  letI : MeasurableSingletonClass M.V := inferInstance
  have hp : 0 < (totalDegree M P : ℝ) := by exact_mod_cast hP
  refine (source_monomial_amgm_cs_le M hn r P hP).trans ?_
  apply Finset.sup_le
  intro i hi
  refine le_trans ?_ (Finset.le_sup (f := _) (Finset.mem_univ i))
  gcongr
  exact lintegral_clusterSpatialSum_envelope_rpow_sq_le (P i) hp (M.cutLaw r) 0

end

end PercLib.CriticalLRP.I527

#print axioms PercLib.CriticalLRP.I527.source_monomial_amgm_cs_directional_le
