/-
The literal source cutoff is the standard cutoff on `SourceSpace`.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.I535.Defs

/-!
# The normalized source norm and its Haar measure.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex
open scoped ENNReal NNReal Topology Pointwise BigOperators RealInnerProductSpace

namespace PercLib.CriticalLRP.LevyAnalysis.I535

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.LevyAnalysis

/-- Away from the origin, the literal source layer-cake density for the ambient norm is exactly
its closed form.  The origin is deliberately excluded: the layer-cake value there is `⊤`. -/
theorem sourceNormPiOneDensity_norm_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {α : ℝ} (hα : 0 < α) {x : E} (hx : x ≠ 0) :
    sourceNormPiOneDensity (fun x : E => ‖x‖) α x = levyDensOne α x := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  by_cases hx1 : ‖x‖ < 1
  · have hfun : (fun s : ℝ => if ‖x‖ < s ∧ s ≤ 1 then
          ENNReal.ofReal (s ^ (-(finrank ℝ E : ℝ) - α - 1)) else 0) =
        (Ioc ‖x‖ 1).indicator (fun s : ℝ =>
          ENNReal.ofReal (s ^ (-(finrank ℝ E : ℝ) - α - 1))) := by
      funext s
      by_cases hs : ‖x‖ < s ∧ s ≤ 1 <;> simp [hs]
    rw [sourceNormPiOneDensity, hfun, lintegral_indicator measurableSet_Ioc]
    have hcont : ContinuousOn (fun s : ℝ => s ^ (-(finrank ℝ E : ℝ) - α - 1))
        (uIcc ‖x‖ 1) := by
      apply continuousOn_id.rpow_const
      intro s hs
      left
      rw [uIcc_of_le hx1.le] at hs
      exact (hx0.trans_le hs.1).ne'
    have hInt : IntegrableOn (fun s : ℝ => s ^ (-(finrank ℝ E : ℝ) - α - 1))
        (Ioc ‖x‖ 1) := by
      have h := hcont.intervalIntegrable (μ := volume)
      rwa [intervalIntegrable_iff, uIoc_of_le hx1.le] at h
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc ‖x‖ 1)] fun s : ℝ =>
        s ^ (-(finrank ℝ E : ℝ) - α - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact Real.rpow_nonneg (hx0.trans hs.1).le _
    rw [← ofReal_integral_eq_lintegral_ofReal hInt hnn,
      ← intervalIntegral.integral_of_le hx1.le,
      integral_rpow_neg_sub hα hx0 hx1.le, ← ENNReal.ofReal_mul hα.le, levyDensOne,
      levyDensLam]
    congr 1
    rw [Real.one_rpow]
    have hd : (finrank ℝ E : ℝ) + α ≠ 0 := by positivity
    field_simp
  · have hx1' : 1 ≤ ‖x‖ := le_of_not_gt hx1
    have hfun : (fun s : ℝ => if ‖x‖ < s ∧ s ≤ 1 then
          ENNReal.ofReal (s ^ (-(finrank ℝ E : ℝ) - α - 1)) else 0) = fun _ => 0 := by
      funext s
      have hs : ¬(‖x‖ < s ∧ s ≤ 1) := by
        rintro ⟨hs, hs1⟩
        linarith
      simp [hs]
    rw [sourceNormPiOneDensity, hfun]
    simp only [lintegral_zero, mul_zero]
    exact (levyDensOne_eq_zero_of_one_le hα hx1').symm

/-- The general source-layer cutoff is identified with the closed-form cutoff almost everywhere,
and hence as a measure. -/
theorem sourceNormPiOne_norm_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) :
    sourceNormPiOne (fun x : E => ‖x‖) α μ = PiOne α μ := by
  rw [sourceNormPiOne, PiOne, PiLam]
  apply withDensity_congr_ae
  filter_upwards [ae_ne_zero μ] with x hx
  exact sourceNormPiOneDensity_norm_eq hα hx

namespace SourceSpace

variable {d : ℕ} (S : SourceNormData d)

/-- The uncut source-normalized stable Levy measure on its literal norm carrier. -/
noncomputable def piInf (α : ℝ) : Measure (SourceSpace S) := PiInf α (haar S)

/-- The cutoff source-normalized Levy measure on its literal norm carrier. -/
noncomputable def piLam (α lam : ℝ) : Measure (SourceSpace S) := PiLam α lam (haar S)

/-- The unit cutoff source-normalized Levy measure. -/
noncomputable def piOne (α : ℝ) : Measure (SourceSpace S) := PiOne α (haar S)

/-- The source cutoff is the literal layer-cake definition on `SourceSpace`. -/
theorem piOne_eq_sourceNorm [Nonempty (Fin d)] {α : ℝ} (hα : 0 < α) :
    piOne S α = sourceNormPiOne (fun x : SourceSpace S => ‖x‖) α (haar S) := by
  rw [piOne, sourceNormPiOne_norm_eq (haar S) hα]

/-- The actual source cutoff scaling on the arbitrary norm carrier. -/
theorem piLam_eq_smul_map_piOne [Nonempty (Fin d)] {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) :
    piLam S α lam = ENNReal.ofReal (lam ^ (-α)) •
      Measure.map (fun x : SourceSpace S => lam • x) (piOne S α) := by
  exact PiLam_eq_smul_map_PiOne (haar S) hα hlam

/-- The finite extra-jump measure, with its literal density gap. -/
noncomputable def piGap (α lam : ℝ) : Measure (SourceSpace S) :=
  (haar S).withDensity (fun x => levyDensInf α x - levyDensLam α lam x)

/-- The source extra-jump mass is exactly `lam ^ (-α)` under unit-ball normalization. -/
theorem piGap_univ [Nonempty (Fin d)] {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    piGap S α lam Set.univ = ENNReal.ofReal (lam ^ (-α)) := by
  rw [piGap, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_levyDens_gap (haar S) hα hlam, haar_ball_zero_one, mul_one]

/-- The real extra-jump rate and the clock rate have the same exact formula. -/
theorem piGap_real_univ [Nonempty (Fin d)] {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    (piGap S α lam).real Set.univ = lam ^ (-α) := by
  rw [Measure.real_def, piGap_univ S hα hlam,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hlam.le _)]

/-- The gap is a finite measure, using its exact mass. -/
theorem piGap_isFiniteMeasure [Nonempty (Fin d)] {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) : IsFiniteMeasure (piGap S α lam) where
  measure_univ_lt_top := by rw [piGap_univ S hα hlam]; exact ENNReal.ofReal_lt_top

/-- The gap and cutoff sum to the source stable Levy measure. -/
theorem piGap_add_piLam [Nonempty (Fin d)] {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) : piGap S α lam + piLam S α lam = piInf S α := by
  unfold piGap piLam piInf PiLam PiInf
  rw [← withDensity_add_left (f := fun x => levyDensInf α x - levyDensLam α lam x)
    (g := levyDensLam α lam) ((measurable_levyDensInf α).sub (measurable_levyDensLam α lam))]
  apply congrArg (fun f : SourceSpace S → ℝ≥0∞ => (haar S).withDensity f)
  funext x
  exact tsub_add_cancel_of_le (levyDensLam_le_levyDensInf hα hlam x)

/-- The cutoff is dominated by the source stable measure. -/
theorem piLam_le_piInf [Nonempty (Fin d)] {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) : piLam S α lam ≤ piInf S α := by
  apply withDensity_mono
  exact ae_of_all _ (levyDensLam_le_levyDensInf hα hlam)

/-- Exact stable scaling on the arbitrary norm carrier. -/
theorem map_smul_piInf [Nonempty (Fin d)] {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    Measure.map (fun x : SourceSpace S => c • x) (piInf S α) =
      ENNReal.ofReal (c ^ α) • piInf S α := by
  exact map_const_smul_PiInf (haar S) hα hc

/-- The source stable measure is symmetric. -/
theorem piInf_symm [Nonempty (Fin d)] (α : ℝ) :
    Measure.map (fun x : SourceSpace S => -x) (piInf S α) = piInf S α := by
  exact PiInf_symm (haar S) α

/-- The source cutoff measure is symmetric. -/
theorem piLam_symm [Nonempty (Fin d)] (α lam : ℝ) :
    Measure.map (fun x : SourceSpace S => -x) (piLam S α lam) = piLam S α lam := by
  exact PiLam_symm (haar S) α lam

/-- The source stable measure satisfies the ambient-norm Levy moment condition. -/
theorem piInf_levy_measure [Nonempty (Fin d)] {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂(piInf S α) ≠ ⊤ := by
  exact PiInf_levy_measure (haar S) hα hα2

/-- The source cutoff satisfies the ambient-norm Levy moment condition. -/
theorem piLam_levy_measure [Nonempty (Fin d)] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) :
    ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂(piLam S α lam) ≠ ⊤ := by
  exact ne_top_of_le_ne_top (piInf_levy_measure S hα hα2)
    (lintegral_mono' (piLam_le_piInf S hα hlam) le_rfl)

end SourceSpace

#print axioms sourceNormPiOneDensity_norm_eq
#print axioms sourceNormPiOne_norm_eq
#print axioms SourceSpace.piOne_eq_sourceNorm
#print axioms SourceSpace.piLam_eq_smul_map_piOne
#print axioms SourceSpace.piGap_univ
#print axioms SourceSpace.piGap_real_univ
#print axioms SourceSpace.piGap_add_piLam
#print axioms SourceSpace.map_smul_piInf
#print axioms SourceSpace.piInf_levy_measure

end PercLib.CriticalLRP.LevyAnalysis.I535
