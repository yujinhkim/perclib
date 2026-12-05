module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57HydroMixed.Spatial

/-! # The terminal Hydro asymptotic for the window diagrams -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators Asymptotics

namespace PercLib.CriticalLRP.I57CaseFour

open PercLib.CriticalLRP Orchestration

/-- The explicit real window factor is little-`o` of `r^(4α)` in the marginal
regime. The only vanishing input is `sqrt(M_r)/r^α`; all other factors converge
to finite constants. -/
theorem tendsto_windowFactor_div_fourAlpha (M : SourceModelData)
    {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) :
    Tendsto (fun r : ℝ =>
      Real.sqrt (C₁ * (M.Mr r : ℝ) * (M.cutMoment 1 r).toReal) *
        (((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal) ^ (1 / 4 : ℝ) *
        (((M.ball r).ncard : ℝ) ^ (2 : ℝ)) ^ (1 / 4 : ℝ) /
        r ^ (4 * M.α)) atTop (𝓝 0) := by
  let κ : ℝ := M.α / (M.betaCrit : ℝ)
  have hκ : 0 < κ := div_pos M.hα (M.betaCrit_pos_of_firstMoment_asymptotic hP)
  have hexp : ((M.d : ℝ) + M.α) / 2 = 2 * M.α := by rw [hd]; ring
  rw [Hydro, hexp] at hH
  have hsqrt0 := Real.continuous_sqrt.continuousAt.tendsto.comp hH
  rw [Real.sqrt_zero] at hsqrt0
  have hsqrt : Tendsto (fun r : ℝ => Real.sqrt ((M.Mr r : ℝ) / r ^ (2 * M.α)))
      atTop (𝓝 0) := hsqrt0.congr' (Eventually.of_forall fun r => rfl)
  have hevent : (fun r : ℝ => Real.sqrt ((M.Mr r : ℝ) / r ^ (2 * M.α))) =ᶠ[atTop]
      fun r => Real.sqrt (M.Mr r : ℝ) / r ^ M.α := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [Real.sqrt_div (by positivity)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le]
    congr 1
    ring
  have hmr : Tendsto (fun r : ℝ => Real.sqrt (M.Mr r : ℝ) / r ^ M.α)
      atTop (𝓝 0) := hsqrt.congr' hevent
  have hne : ∀ᶠ r : ℝ in atTop, (fun r : ℝ => r ^ M.d) r ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact pow_ne_zero _ hr.ne'
  have hB0 : Tendsto (fun r : ℝ => ((M.ball r).ncard : ℝ) / r ^ M.d) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hne).mp M.ball_count
  have hB : Tendsto (fun r : ℝ => ((M.ball r).ncard : ℝ) / r ^ (M.d : ℝ))
      atTop (𝓝 1) := by simpa only [Real.rpow_natCast] using hB0
  have hχhalf : Tendsto (fun r : ℝ =>
      ((M.cutMoment 1 r).toReal / (κ * r ^ M.α)) ^ (1 / 2 : ℝ)) atTop (𝓝 1) := by
    have h := hP.rpow_const (p := (1 / 2 : ℝ)) (by norm_num)
    norm_num at h ⊢
    dsimp [κ]
    simpa only [← M.cutMassAt_zero_eq_cutMoment] using h
  have hχquarter : Tendsto (fun r : ℝ =>
      ((M.cutMoment 1 r).toReal / (κ * r ^ M.α)) ^ (1 / 4 : ℝ)) atTop (𝓝 1) := by
    have h := hP.rpow_const (p := (1 / 4 : ℝ)) (by norm_num)
    norm_num at h ⊢
    dsimp [κ]
    simpa only [← M.cutMassAt_zero_eq_cutMoment] using h
  have hBquarter : Tendsto (fun r : ℝ =>
      (((M.ball r).ncard : ℝ) / r ^ (M.d : ℝ)) ^ (1 / 4 : ℝ)) atTop (𝓝 1) := by
    have h := hB.rpow_const (p := (1 / 4 : ℝ)) (by norm_num)
    norm_num at h ⊢
    exact h
  have hBhalf : Tendsto (fun r : ℝ =>
      (((M.ball r).ncard : ℝ) / r ^ (M.d : ℝ)) ^ (1 / 2 : ℝ)) atTop (𝓝 1) := by
    have h := hB.rpow_const (p := (1 / 2 : ℝ)) (by norm_num)
    norm_num at h ⊢
    exact h
  have hprod := hmr.mul (hχhalf.mul (hBquarter.mul (hχquarter.mul hBhalf)))
  have hscaled := hprod.const_mul (Real.sqrt C₁)
  have hfinal := hscaled.const_mul (κ ^ (1 / 2 : ℝ) * κ ^ (1 / 4 : ℝ))
  have heq : (fun r : ℝ =>
      Real.sqrt (C₁ * (M.Mr r : ℝ) * (M.cutMoment 1 r).toReal) *
        (((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal) ^ (1 / 4 : ℝ) *
        (((M.ball r).ncard : ℝ) ^ (2 : ℝ)) ^ (1 / 4 : ℝ) /
        r ^ (4 * M.α)) =ᶠ[atTop]
      (fun r : ℝ => (κ ^ (1 / 2 : ℝ) * κ ^ (1 / 4 : ℝ)) *
        (Real.sqrt C₁ * (Real.sqrt (M.Mr r : ℝ) / r ^ M.α *
          (((M.cutMoment 1 r).toReal / (κ * r ^ M.α)) ^ (1 / 2 : ℝ) *
            ((((M.ball r).ncard : ℝ) / r ^ (M.d : ℝ)) ^ (1 / 4 : ℝ) *
              (((M.cutMoment 1 r).toReal / (κ * r ^ M.α)) ^ (1 / 4 : ℝ) *
                (((M.ball r).ncard : ℝ) / r ^ (M.d : ℝ)) ^ (1 / 2 : ℝ))))))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hmr0 : 0 ≤ (M.Mr r : ℝ) := by positivity
    have hCmr : 0 ≤ C₁ * (M.Mr r : ℝ) := mul_nonneg hC₁.le hmr0
    have hA (p : ℝ) : (r ^ M.α) ^ p = r ^ (M.α * p) :=
      (Real.rpow_mul hr.le M.α p).symm
    have hD (p : ℝ) : (r ^ (M.d : ℝ)) ^ p = r ^ ((M.d : ℝ) * p) :=
      (Real.rpow_mul hr.le (M.d : ℝ) p).symm
    have hden : r ^ (4 * M.α) =
        r ^ M.α * ((r ^ M.α) ^ (1 / 2 : ℝ) * (r ^ (M.d : ℝ)) ^ (1 / 4 : ℝ) *
          (r ^ M.α) ^ (1 / 4 : ℝ) * (r ^ (M.d : ℝ)) ^ (1 / 2 : ℝ)) := by
      rw [hA, hD, hA, hD]
      calc
        r ^ (4 * M.α) = r ^ (M.α + M.α * (1 / 2 : ℝ) +
            (M.d : ℝ) * (1 / 4 : ℝ) + M.α * (1 / 4 : ℝ) +
            (M.d : ℝ) * (1 / 2 : ℝ)) := by
          congr 1
          rw [hd]
          ring
        _ = r ^ M.α * (r ^ (M.α * (1 / 2 : ℝ)) *
            r ^ ((M.d : ℝ) * (1 / 4 : ℝ)) * r ^ (M.α * (1 / 4 : ℝ)) *
            r ^ ((M.d : ℝ) * (1 / 2 : ℝ))) := by
          rw [Real.rpow_add hr, Real.rpow_add hr, Real.rpow_add hr, Real.rpow_add hr]
          ring
    rw [Real.sqrt_mul (x := C₁ * (M.Mr r : ℝ))
        (y := (M.cutMoment 1 r).toReal) hCmr,
      Real.sqrt_mul (x := C₁) (y := (M.Mr r : ℝ)) hC₁.le,
      show Real.sqrt ((M.cutMoment 1 r).toReal) =
        ((M.cutMoment 1 r).toReal) ^ (1 / 2 : ℝ) from
          Real.sqrt_eq_rpow ((M.cutMoment 1 r).toReal)]
    rw [Real.div_rpow (x := (M.cutMoment 1 r).toReal) (y := κ * r ^ M.α)
        (by positivity) (by positivity),
      Real.div_rpow (x := ((M.ball r).ncard : ℝ)) (y := r ^ (M.d : ℝ))
        (by positivity) (by positivity),
      Real.div_rpow (x := (M.cutMoment 1 r).toReal) (y := κ * r ^ M.α)
        (by positivity) (by positivity),
      Real.div_rpow (x := ((M.ball r).ncard : ℝ)) (y := r ^ (M.d : ℝ))
        (by positivity) (by positivity)]
    rw [hden]
    field_simp [hκ.ne', (Real.rpow_pos_of_pos hr _).ne']
    rw [Real.mul_rpow (x := ((M.ball r).ncard : ℝ))
        (y := (M.cutMoment 1 r).toReal) (z := (1 / 4 : ℝ)) (by positivity) (by positivity),
      Real.mul_rpow (x := r ^ M.α) (y := κ) (z := (1 / 2 : ℝ))
        (by positivity) (by positivity),
      Real.mul_rpow (x := r ^ M.α) (y := κ) (z := (1 / 4 : ℝ))
        (by positivity) (by positivity)]
    have hncardpow : (((M.ball r).ncard : ℝ) ^ (2 : ℝ)) ^ (1 / 4 : ℝ) =
        ((M.ball r).ncard : ℝ) ^ (1 / 2 : ℝ) :=
      (Real.rpow_mul (x := ((M.ball r).ncard : ℝ)) (by positivity) (2 : ℝ)
        (1 / 4 : ℝ)).symm.trans (by norm_num)
    rw [hncardpow]
    ring
  simpa using hfinal.congr' heq.symm

end PercLib.CriticalLRP.I57CaseFour
