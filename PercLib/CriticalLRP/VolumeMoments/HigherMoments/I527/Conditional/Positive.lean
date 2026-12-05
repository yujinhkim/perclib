module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I527.Conditional.Assembly
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I527.Conditional.Flat
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I518.SpatialMoments

/-! # Positive-degree normalization for Lemma I.5.27 -/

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

/-- Flattened AM–GM/Cauchy–Schwarz with the actual directional moment exposed. -/
theorem source_monomial_amgm_cs_flat_displacement_le (M : SourceModelData)
    {n : ℕ} (hn : 1 ≤ n) (r : ℝ) (P : Fin n → SourceMonomial M.d)
    (hP : 0 < totalDegree M P) :
    (∫⁻ ω, clusterWeightedSum 0
        (fun x => ∏ i, ENNReal.ofReal |(P i).eval (x i)|) ω ∂(M.cutLaw r)) ≤
      ∑ i, ∑ j, ENNReal.ofReal (1 / (totalDegree M P : ℝ)) *
        ((∫⁻ ω, Percolation.cardFun (cluster ω 0) ^ (2 * n - 1)
              ∂(M.cutLaw r)) ^ (1 / (2 : ℝ)) *
          (M2.displacementMoment M (totalDegree M P) r ((P i).direction j)) ^
            (1 / (2 : ℝ))) := by
  letI : MeasurableSpace M.V := ⊤
  letI : MeasurableSingletonClass M.V := inferInstance
  have hV : (∫⁻ ω, Percolation.cardFun (cluster ω 0) ^ (2 * n - 1)
      ∂(M.cutLaw r)) = M.cutMoment (2 * n - 1) r := by
    rw [M.cutLaw_eq_edgeMeasure,
      ← M.cutMoment_eq_lintegral_cardFun r (2 * n - 1) (0 : M.V)]
  rw [hV]
  simpa only [hV, lintegral_clusterSpatialSum_abs_rpow_sq_eq] using
    source_monomial_amgm_cs_flat_le M hn r P hP

/-- Finite right-side real conversion of the flattened estimate. -/
theorem source_monomial_toReal_le_flat (M : SourceModelData) {n : ℕ}
    (hn : 1 ≤ n) (r : ℝ) (P : Fin n → SourceMonomial M.d)
    (hP : 0 < totalDegree M P)
    (hV : M.cutMoment (2 * n - 1) r ≠ ⊤)
    (hF : ∀ i j, M2.displacementMoment M (totalDegree M P) r
      ((P i).direction j) ≠ ⊤) :
    (∫⁻ ω, clusterWeightedSum 0
        (fun x => ∏ i, ENNReal.ofReal |(P i).eval (x i)|) ω ∂(M.cutLaw r)).toReal ≤
      ∑ i, ∑ j, (1 / (totalDegree M P : ℝ)) *
        (Real.sqrt (M.cutMoment (2 * n - 1) r).toReal *
          Real.sqrt (M2.displacementMoment M (totalDegree M P) r
            ((P i).direction j)).toReal) := by
  letI : MeasurableSpace M.V := ⊤
  letI : MeasurableSingletonClass M.V := inferInstance
  let w : ℝ := 1 / (totalDegree M P : ℝ)
  let V : ℝ≥0∞ := M.cutMoment (2 * n - 1) r
  let F : ∀ i : Fin n, Fin (P i).degree → ℝ≥0∞ := fun i j =>
    M2.displacementMoment M (totalDegree M P) r ((P i).direction j)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hterm : ∀ i j, ENNReal.ofReal w * (V ^ (1 / (2 : ℝ)) *
      F i j ^ (1 / (2 : ℝ))) ≠ ⊤ := by
    intro i j
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hV).ne
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hF i j)).ne)
  have hinner : ∀ i, (∑ j, ENNReal.ofReal w * (V ^ (1 / (2 : ℝ)) *
      F i j ^ (1 / (2 : ℝ)))) ≠ ⊤ := by
    intro i
    exact ENNReal.sum_ne_top.mpr fun j _ => hterm i j
  have hfinite : (∑ i, ∑ j, ENNReal.ofReal w * (V ^ (1 / (2 : ℝ)) *
      F i j ^ (1 / (2 : ℝ)))) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ => hinner i
  have hbound := source_monomial_amgm_cs_flat_displacement_le M hn r P hP
  have hVeq : (∫⁻ ω, Percolation.cardFun (cluster ω 0) ^ (2 * n - 1)
      ∂(M.cutLaw r)) = M.cutMoment (2 * n - 1) r := by
    rw [M.cutLaw_eq_edgeMeasure,
      ← M.cutMoment_eq_lintegral_cardFun r (2 * n - 1) (0 : M.V)]
  rw [hVeq] at hbound
  change (∫⁻ ω, clusterWeightedSum 0
      (fun x => ∏ i, ENNReal.ofReal |(P i).eval (x i)|) ω ∂(M.cutLaw r)).toReal ≤ _
  calc
    _ ≤ (∑ i, ∑ j, ENNReal.ofReal w * (V ^ (1 / (2 : ℝ)) *
        F i j ^ (1 / (2 : ℝ)))).toReal := by
      apply ENNReal.toReal_mono hfinite
      simpa only [w, V, F] using hbound
    _ = _ := by
      rw [ENNReal.toReal_sum (fun i _ => hinner i)]
      apply Finset.sum_congr rfl
      intro i hi
      rw [ENNReal.toReal_sum (fun j _ => hterm i j)]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [w, V, F, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal hw, Real.sqrt_eq_rpow]

/-- Every cutoff volume and directional moment is finite at every positive
radius from the named subcritical first-moment hypothesis. -/
theorem source_spatial_moments_ne_top_of_subcritical (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    {r : ℝ} (hr : 0 < r) (p : ℕ) (u : Fin M.d → ℝ) :
    M2.displacementMoment M p r u ≠ ⊤ := by
  have hβ : 0 < M.betaCrit := PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hvol : M.cutMoment (2 * p + 1) r ≠ ⊤ := by
    apply cutMoment_ne_top_of_subcritical_first M hβ (fun β hβlt => ?_) hr
    simpa only [SourceModelData.uncutMean] using hsub β hβlt
  exact I518.higher_displacementMoment_ne_top_of_cutMoment M p r hr.le u hvol

end

end PercLib.CriticalLRP.I527

#print axioms PercLib.CriticalLRP.I527.source_monomial_amgm_cs_flat_displacement_le
#print axioms PercLib.CriticalLRP.I527.source_monomial_toReal_le_flat
#print axioms PercLib.CriticalLRP.I527.source_spatial_moments_ne_top_of_subcritical
