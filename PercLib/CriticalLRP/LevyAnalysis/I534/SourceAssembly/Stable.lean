/-
Integration source:
`.ultramath/smx9xhkmx/m7/src/PercLib/CriticalLRP/LevyAnalysis/I534/SourceAssembly/Stable.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Remaining source/maths inputs stay explicit at their conditional scope.
-/

/-
Actual stable Green assembly for Lemma I.5.34.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.I534.SourceAssembly.Green

/-! Stable heat bounds, a.e. Green comparison, and real factorial moments. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

namespace PercLib.CriticalLRP.Orchestration.I534SourceAssembly

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.LevyAnalysis
open PercLib.CriticalLRP.LevyAnalysis.I535
open PercLib.CriticalLRP.LevyAnalysis.I535.SourceSpace
open PercLib.CriticalLRP.Orchestration.I534StableGreen

set_option autoImplicit false

variable {d : ℕ} (S : SourceNormData d) [Nonempty (Fin d)]
  {α : ℝ} (hα : 0 < α) (hα2 : α < 2)

/-- Joint measurability of the actual translation-invariant stable Green
kernel. -/
theorem measurable_stableGreenKernel_pair :
    Measurable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      stableGreenKernel S hα hα2 z.1 z.2) := by
  unfold stableGreenKernel stableGreenEReal
  exact ((measurable_stableGreenEJointDensity S hα hα2).ennreal_toReal.ennreal_ofReal).comp
    (measurable_fst.sub measurable_snd)

/-- **Off-diagonal heat bound to Green comparison.**  The two standard stable
heat-kernel estimates, with `A` the small-time/on-diagonal-scale constant and
`B` the near-time/off-diagonal constant, imply the exact Riesz comparison
almost everywhere.  The proof uses the genuine Bochner time-integral
representative; no pointwise diagonal value is assigned. -/
theorem stableGreen_ofReal_le_riesz_ae_of_heat_bounds
    (hd : α < (d : ℝ)) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hnear : ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 →
      ∀ t ∈ Ioc (0 : ℝ) (‖x‖ ^ α),
        piInfETransitionReal S hα hα2 t x ≤ B * t * ‖x‖ ^ (-(d : ℝ) - α))
    (hfar : ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 →
      ∀ t ∈ Ioi (‖x‖ ^ α),
        piInfETransitionReal S hα hα2 t x ≤ A * t ^ (-(d : ℝ) / α)) :
    let C : ℝ := max 1 (B / 2 + α * A / ((d : ℝ) - α))
    1 ≤ C ∧ ∀ᵐ x ∂volume,
      ENNReal.ofReal (stableGreenEReal S hα hα2 x) ≤
        ENNReal.ofReal C * I534.rieszKernel α x 0 := by
  dsimp only
  refine ⟨le_max_left _ _, ?_⟩
  filter_upwards [stableGreenEReal_eq_integral_ae_global S hα hα2 hd,
    Measure.ae_ne volume (0 : EuclideanSpace ℝ (Fin d))] with x hx hx0
  have hR : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hp : ∀ t, 0 ≤ piInfETransitionReal S hα hα2 t x :=
    fun _ => ENNReal.toReal_nonneg
  have hscalar := lintegral_Ioi_le_riesz_of_two_bounds (d := d) hα hd hA hB hR
    (fun t => ‖piInfETransitionReal S hα hα2 t x‖ₑ)
    (fun t ht => by
      rw [Real.enorm_eq_ofReal (hp t)]
      exact ENNReal.ofReal_le_ofReal (hnear x hx0 t ht))
    (fun t ht => by
      rw [Real.enorm_eq_ofReal (hp t)]
      exact ENNReal.ofReal_le_ofReal (hfar x hx0 t ht))
  calc
    ENNReal.ofReal (stableGreenEReal S hα hα2 x) =
        ENNReal.ofReal (∫ t in Ioi (0 : ℝ), piInfETransitionReal S hα hα2 t x) := by
      rw [hx]
    _ ≤ ‖∫ t in Ioi (0 : ℝ), piInfETransitionReal S hα hα2 t x‖ₑ :=
      Real.ofReal_le_enorm _
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), ‖piInfETransitionReal S hα hα2 t x‖ₑ :=
      enorm_integral_le_lintegral_enorm _
    _ ≤ ENNReal.ofReal ((B / 2 + α * A / ((d : ℝ) - α)) *
        ‖x‖ ^ (α - (d : ℝ))) := hscalar
    _ = ENNReal.ofReal (B / 2 + α * A / ((d : ℝ) - α)) *
        I534.rieszKernel α x 0 := by
      rw [ENNReal.ofReal_mul]
      · simp [I534.rieszKernel, finrank_euclideanSpace, sub_eq_add_neg, add_comm]
      · positivity
    _ ≤ ENNReal.ofReal (max 1 (B / 2 + α * A / ((d : ℝ) - α))) *
        I534.rieszKernel α x 0 := by
      exact mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (le_max_right _ _)) zero_le

/-- Translation of the global a.e. stable comparison to every successful source
integral.  Only the integrated variable is transported; diagonal exceptions
remain a null set. -/
theorem stableGreenKernel_ae_le_riesz_of_heat_bounds
    (hd : α < (d : ℝ)) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hnear : ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 →
      ∀ t ∈ Ioc (0 : ℝ) (‖x‖ ^ α),
        piInfETransitionReal S hα hα2 t x ≤ B * t * ‖x‖ ^ (-(d : ℝ) - α))
    (hfar : ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 →
      ∀ t ∈ Ioi (‖x‖ ^ α),
        piInfETransitionReal S hα hα2 t x ≤ A * t ^ (-(d : ℝ) / α)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x, ∀ᵐ y ∂volume,
      stableGreenKernel S hα hα2 x y ≤
        ENNReal.ofReal C * I534.rieszKernel α x y := by
  have H := stableGreen_ofReal_le_riesz_ae_of_heat_bounds
    S hα hα2 hd hA hB hnear hfar
  dsimp only at H
  let C : ℝ := max 1 (B / 2 + α * A / ((d : ℝ) - α))
  refine ⟨C, H.1, fun x => ?_⟩
  have htrans := (volume.measurePreserving_sub_left x).quasiMeasurePreserving.tendsto_ae H.2
  filter_upwards [htrans] with y hy
  change ENNReal.ofReal (stableGreenEReal S hα hα2 (x - y)) ≤
    ENNReal.ofReal (max 1 (B / 2 + α * A / ((d : ℝ) - α))) *
      I534.rieszKernel α (x - y) 0 at hy
  simpa only [stableGreenKernel, C, I534.rieszKernel, sub_zero] using hy

/-- **Conditional stable case of Lemma I.5.34 for real tests.**  For every
candidate satisfying the actual nonnegative numbered moment formula at the
stable Green kernel, the two off-diagonal heat-kernel estimates give a finite
factorial constant.  No signed-moment formula, canonical-measure existence, or
factorial estimate is assumed. -/
theorem exists_realAbsTestMoment_factorial_bound_stable_of_heat_bounds
    (hβ2 : 2 * α < (d : ℝ)) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hnear : ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 →
      ∀ t ∈ Ioc (0 : ℝ) (‖x‖ ^ α),
        piInfETransitionReal S hα hα2 t x ≤ B * t * ‖x‖ ^ (-(d : ℝ) - α))
    (hfar : ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 →
      ∀ t ∈ Ioi (‖x‖ ^ α),
        piInfETransitionReal S hα hα2 t x ≤ A * t ^ (-(d : ℝ) / α))
    (N : Measure (I111.ExcursionCarrier (EuclideanSpace ℝ (Fin d))))
    (hN : I111.HasCanonicalMomentFormula N volume (stableGreenKernel S hα hα2))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) :
    ∃ C : ℝ≥0, ∀ p : ℕ, 1 ≤ p →
      realAbsTestMoment N φ p ≤ (C : ℝ≥0∞) ^ p * (p.factorial : ℝ≥0∞) := by
  have hd : α < (d : ℝ) := by linarith
  obtain ⟨C, hC, hG⟩ := stableGreenKernel_ae_le_riesz_of_heat_bounds
    S hα hα2 hd hA hB hnear hfar
  have hC' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hC
  apply exists_realAbsTestMoment_factorial_bound_of_ae_le_riesz
    (E := EuclideanSpace ℝ (Fin d)) hα
    (by simpa only [finrank_euclideanSpace, Fintype.card_fin] using hβ2)
    (measurable_stableGreenKernel_pair S hα hα2) ENNReal.ofReal_ne_top hC' hG N hN φ hφ hφc

end PercLib.CriticalLRP.Orchestration.I534SourceAssembly

end
