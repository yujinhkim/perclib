/-
Independent source-fidelity audit for Proposition I.5.30.

The two counterexamples below concern erroneous intermediate/earlier density
formulas in the TeX, not the valid recurrence displays or the production
`stoppedKernel_eq_of_transition_scaling` theorem.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.BrownianStoppedDensity.Basic
public import PercLib.CriticalLRP.Analysis.TreeRecurrence.Scaling

/-!
# Source-fidelity counterexamples around Proposition I.5.30

The two statements certify defects in intermediate density formulas in the
paper. They do not assert that the final recurrences or the production scaling
theorem are false.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace PercLib.CriticalLRP.LevyAnalysis

/-- The actual real variance-one stopped Brownian heat density is strictly
positive at the spatial origin.  The full positive-time integral is used. -/
theorem realBrownianResolventDensity_zero_pos :
    0 < realBrownianResolventDensity 1 0 := by
  let f : ℝ → ℝ := fun t => Real.exp (-(1 * t)) * gaussianPDFReal 0 t.toNNReal 0
  have hf_nonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f := by
    filter_upwards with t
    exact mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg _ _ _)
  have hf_int : Integrable f (volume.restrict (Ioi (0 : ℝ))) := by
    exact integrable_clockHeat (a := (1 : ℝ)) (by norm_num) 0
  change 0 < ∫ t in Ioi (0 : ℝ), f t
  rw [integral_pos_iff_support_of_nonneg_ae hf_nonneg hf_int]
  have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support f := by
    intro t ht
    have ht0 : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht.1
    have hgauss : 0 < gaussianPDFReal 0 t.toNNReal 0 :=
      gaussianPDFReal_pos _ _ _ ht0.ne'
    exact ne_of_gt (mul_pos (Real.exp_pos _) hgauss)
  have hset : Ioo (0 : ℝ) 1 ∩ Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext t
    simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
    aesop
  have hmeasure : (volume.restrict (Ioi (0 : ℝ))) (Ioo (0 : ℝ) 1) = 1 := by
    rw [Measure.restrict_apply measurableSet_Ioo, hset]
    simp
  calc
    0 < (volume.restrict (Ioi (0 : ℝ))) (Ioo (0 : ℝ) 1) := by rw [hmeasure]; simp
    _ ≤ (volume.restrict (Ioi (0 : ℝ))) (Function.support f) := measure_mono hsub

/-- The first intermediate equality in the stopped-kernel chain in the proof of
I.5.30 is false already for one-dimensional Brownian motion at `λ = 2, x = 0`.
It would identify the positive value with half of itself. -/
theorem source_intermediate_stoppedKernel_counterexample :
    ¬ realBrownianResolventDensity 1 0 =
      (2 : ℝ)⁻¹ * realBrownianResolventDensity 1 (2⁻¹ * 0) := by
  have hpos := realBrownianResolventDensity_zero_pos
  norm_num only [mul_zero]
  intro h
  nlinarith

/-- At `d = α = 1` and `λ = 2`, the first density prefactor printed after
I.5.18 is one, whereas its own closed form gives one quarter. -/
theorem source_levyDensity_prefactor_counterexample :
    ¬ (2 : ℝ) ^ ((1 : ℝ) - 1) = (2 : ℝ) ^ (-(1 : ℝ) - 1) := by
  norm_num [Real.rpow_neg, Real.rpow_natCast]

end PercLib.CriticalLRP.LevyAnalysis

#print axioms PercLib.CriticalLRP.LevyAnalysis.realBrownianResolventDensity_zero_pos
#print axioms PercLib.CriticalLRP.LevyAnalysis.source_intermediate_stoppedKernel_counterexample
#print axioms PercLib.CriticalLRP.LevyAnalysis.source_levyDensity_prefactor_counterexample
