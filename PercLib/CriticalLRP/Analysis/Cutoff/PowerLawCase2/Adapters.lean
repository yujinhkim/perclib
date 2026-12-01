/-
New work in Ultramath `smx57g043`, member `m3`, direction `d7`.
Read-only production base: commit `b56e2c8f51c01699db9fc84218e96eda518fb256`.
Source: Hutchcroft, arXiv:2508.18807v1, Lemma I.5.12 and Proposition I.4.2.
-/

module

public import PercLib.CriticalLRP.Analysis.Cutoff.PowerLawCase2.Main
public import
  PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.EightCompatible.Main

/-!
# Canonical Case-2 inputs consumed by the dimension-seven and eight bounds

These adapters discharge the normalized first-moment premise of the two accepted
weighted-triangle assemblies using the theorem in `PowerLawCase2.Main`.  The actual
weighted-triangle statements, constants, and radius regimes are unchanged.

The canonical source model still carries its explicit `Case2HD`, subcritical finite
mean, and critical-mean divergence hypotheses.  In dimension seven, the radius
compatibility assumption `2 ≤ α` is also retained.  These are conditional adapters,
not an unconditional proof of Lemma I.5.12.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.PowerLawI42

open Orchestration Orchestration.I512

/-- Dimension seven with the normalized first moment derived from the canonical
Case-2 triangle route. -/
theorem sourceModelWitness_weightedTriangles_seven_of_case2HD_sharpness
    (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsub : (Witness.sourceModelWitness d hd α hα).SubcriticalFiniteMean)
    (htop : (Witness.sourceModelWitness d hd α hα).uncutMean
      (Witness.sourceModelWitness d hd α hα).betaCrit = ⊤)
    (hcase : (Witness.sourceModelWitness d hd α hα).Case2HD)
    (hd7 : (Witness.sourceModelWitness d hd α hα).d = 7) (hα2 : 2 ≤ α) :
    let M := Witness.sourceModelWitness d hd α hα
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop, ∀ z : M.V, z ∈ M.ball r →
      weightedTriangleX M r z ≤ ENNReal.ofReal
          (case2SevenOptimizedConst M C (2 * (M.α / (M.betaCrit : ℝ))) *
            r ^ (M.α / 2)) ∧
        shiftedWeightedTriangleX M r z ≤ ENNReal.ofReal
          (case2SevenOptimizedConst M C (2 * (M.α / (M.betaCrit : ℝ))) *
            r ^ (M.α / 2)) := by
  let M := Witness.sourceModelWitness d hd α hα
  change ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop, ∀ z : M.V, z ∈ M.ball r →
    weightedTriangleX M r z ≤ ENNReal.ofReal
        (case2SevenOptimizedConst M C (2 * (M.α / (M.betaCrit : ℝ))) *
          r ^ (M.α / 2)) ∧
      shiftedWeightedTriangleX M r z ≤ ENNReal.ofReal
        (case2SevenOptimizedConst M C (2 * (M.α / (M.betaCrit : ℝ))) *
          r ^ (M.α / 2))
  have hP := sourceModelWitness_cutMoment_asymptotic_of_case2HD_sharpness
    d hd α hα hr₀ hsub htop hcase
  have hβ : 0 < (M.betaCrit : ℝ) := betaCrit_pos_of_uncutMean_eq_top M htop
  exact eventually_weightedTriangleX_pair_le_seven_optimized_of_case2HD
    M hd7 hcase hα2 hβ hP

/-- Dimension eight with the normalized first moment derived from the canonical
Case-2 triangle route. -/
theorem sourceModelWitness_weightedTriangles_eight_of_case2HD_sharpness
    (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsub : (Witness.sourceModelWitness d hd α hα).SubcriticalFiniteMean)
    (htop : (Witness.sourceModelWitness d hd α hα).uncutMean
      (Witness.sourceModelWitness d hd α hα).betaCrit = ⊤)
    (hcase : (Witness.sourceModelWitness d hd α hα).Case2HD)
    (hd8 : (Witness.sourceModelWitness d hd α hα).d = 8) :
    let M := Witness.sourceModelWitness d hd α hα
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ r : ℝ in atTop, ∀ z : M.V, z ∈ M.ball r →
      (weightedTriangleX M r z ≤ ENNReal.ofReal (K * Real.log r)) ∧
      (shiftedWeightedTriangleX M r z ≤ ENNReal.ofReal (K * Real.log r)) := by
  let M := Witness.sourceModelWitness d hd α hα
  change ∃ K : ℝ, 0 < K ∧ ∀ᶠ r : ℝ in atTop, ∀ z : M.V, z ∈ M.ball r →
    (weightedTriangleX M r z ≤ ENNReal.ofReal (K * Real.log r)) ∧
    (shiftedWeightedTriangleX M r z ≤ ENNReal.ofReal (K * Real.log r))
  have hP := sourceModelWitness_first_moment_asymptotic_of_case2HD_sharpness
    d hd α hα hr₀ hsub htop hcase
  obtain ⟨C, hC, hHD⟩ := M.exists_one_le_twoPoint_bound_of_case2HD hcase
  exact eventually_weightedTriangles_le_eight_log_of_asymptotic M hd8 hC hHD hP

#print axioms sourceModelWitness_weightedTriangles_seven_of_case2HD_sharpness
#print axioms sourceModelWitness_weightedTriangles_eight_of_case2HD_sharpness

end PercLib.CriticalLRP.PowerLawI42
