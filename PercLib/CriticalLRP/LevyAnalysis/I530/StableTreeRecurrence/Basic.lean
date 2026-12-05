module

public import PercLib.CriticalLRP.LevyAnalysis.I530.StableBall.Basic
public import PercLib.CriticalLRP.LevyAnalysis.LevyOddPart
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.MeasureTheory.Integral.Pi

/-! Laplace-series calculations for the canonical stable stopped law. -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex
open scoped ENNReal NNReal Topology Pointwise BigOperators FourierTransform RealInnerProductSpace

namespace PercLib.CriticalLRP.LevyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The unweighted ball exponential defect, i.e. the Laplace transform of `1_B-1`. -/
noncomputable def ballCoshDefect (μ : Measure E) (ℓ : E →L[ℝ] ℝ) : ℝ :=
  ∫ x in Metric.ball (0 : E) 1, (Real.cosh (ℓ x) - 1) ∂μ

/-- The `2p+2` term of `ballCoshDefect`. -/
noncomputable def ballSeriesTerm (μ : Measure E) (ℓ : E →L[ℝ] ℝ) (p : ℕ) : ℝ :=
  (∫ x in Metric.ball (0 : E) 1, (ℓ x) ^ (2 * p + 2) ∂μ) /
    ((2 * p + 2).factorial : ℝ)

lemma ballSeriesTerm_nonneg (μ : Measure E) [μ.IsAddHaarMeasure] (ℓ : E →L[ℝ] ℝ)
    (p : ℕ) : 0 ≤ ballSeriesTerm μ ℓ p := by
  unfold ballSeriesTerm
  exact div_nonneg (integral_nonneg fun x => pow_of_two_dvd_nonneg ⟨p + 1, by ring⟩)
    (factorial_cast_pos _).le

lemma ballSeriesTerm_le (μ : Measure E) [μ.IsAddHaarMeasure] (ℓ : E →L[ℝ] ℝ)
    (p : ℕ) : ballSeriesTerm μ ℓ p ≤
      (∫⁻ _y in Metric.ball (0 : E) 1, (1 : ℝ≥0∞) ∂μ).toReal *
        (‖ℓ‖ ^ (2 * p + 2) / ((2 * p + 2).factorial : ℝ)) := by
  have h := integral_pow_le_of_norm_le (E := E) μ ℓ (N := 2 * p + 2) ⟨p + 1, by ring⟩
  unfold ballSeriesTerm
  calc
    (∫ x in Metric.ball (0 : E) 1, (ℓ x) ^ (2 * p + 2) ∂μ) /
        ((2 * p + 2).factorial : ℝ) ≤
        (‖ℓ‖ ^ (2 * p + 2) * (∫⁻ _y in Metric.ball (0 : E) 1,
          (1 : ℝ≥0∞) ∂μ).toReal) / ((2 * p + 2).factorial : ℝ) :=
      div_le_div_of_nonneg_right h (factorial_cast_pos _).le
    _ = _ := by ring

lemma summable_ballSeriesTerm (μ : Measure E) [μ.IsAddHaarMeasure]
    (ℓ : E →L[ℝ] ℝ) : Summable (ballSeriesTerm μ ℓ) := by
  have hc : Summable (fun p : ℕ => ‖ℓ‖ ^ (2 * p + 2) / ((2 * p + 2).factorial : ℝ)) := by
    have h := (summable_nat_add_iff 1).2 (Real.hasSum_cosh ‖ℓ‖).summable
    refine h.congr fun p => ?_
    rw [Nat.mul_succ]
  exact Summable.of_nonneg_of_le (ballSeriesTerm_nonneg μ ℓ)
    (ballSeriesTerm_le μ ℓ) (hc.mul_left
      ((∫⁻ _y in Metric.ball (0 : E) 1, (1 : ℝ≥0∞) ∂μ).toReal))

lemma ballCoshDefect_eq_tsum (μ : Measure E) [μ.IsAddHaarMeasure]
    (ℓ : E →L[ℝ] ℝ) :
    ballCoshDefect μ ℓ = ∑' p, ballSeriesTerm μ ℓ p := by
  have hInt : IntegrableOn (fun x => Real.cosh (ℓ x) - 1) (Metric.ball (0 : E) 1) μ := by
    exact (by fun_prop : Continuous fun x => Real.cosh (ℓ x) - 1).continuousOn
      |>.integrableOn_compact (isCompact_closedBall 0 1) |>.mono_set
        Metric.ball_subset_closedBall
  have hnonneg : ∀ᵐ x ∂(μ.restrict (Metric.ball (0 : E) 1)),
      0 ≤ Real.cosh (ℓ x) - 1 := ae_of_all _ fun x => cosh_sub_one_nonneg' _
  have h_eq : ENNReal.ofReal (ballCoshDefect μ ℓ) =
      ENNReal.ofReal (∑' p, ballSeriesTerm μ ℓ p) := by
    rw [ballCoshDefect, ofReal_integral_eq_lintegral_ofReal hInt hnonneg]
    classical
    have hpt : ∀ x : E, ENNReal.ofReal (Real.cosh (ℓ x) - 1) =
        ∑' p : ℕ, ENNReal.ofReal ((ℓ x) ^ (2 * p + 2) /
          ((2 * p + 2).factorial : ℝ)) := by
      intro x
      have hsum : Summable (fun p : ℕ =>
          (ℓ x) ^ (2 * p + 2) / ((2 * p + 2).factorial : ℝ)) := by
        have h := (summable_nat_add_iff 1).2 (Real.hasSum_cosh (ℓ x)).summable
        refine h.congr fun p => ?_
        rw [Nat.mul_succ]
      rw [cosh_sub_one_eq_tsum, ENNReal.ofReal_tsum_of_nonneg
        (fun p => div_nonneg (pow_of_two_dvd_nonneg (x := ℓ x) ⟨p + 1, by ring⟩)
          (factorial_cast_pos _).le) hsum]
    rw [show (fun x : E => ENNReal.ofReal (Real.cosh (ℓ x) - 1)) =
        (fun x : E => ∑' p : ℕ, ENNReal.ofReal ((ℓ x) ^ (2 * p + 2) /
          ((2 * p + 2).factorial : ℝ))) from funext hpt]
    rw [lintegral_tsum (fun p => by fun_prop), ENNReal.ofReal_tsum_of_nonneg
      (ballSeriesTerm_nonneg μ ℓ) (summable_ballSeriesTerm μ ℓ)]
    refine tsum_congr (α := ℝ≥0∞) (β := ℕ) fun p => ?_
    have hfac : (0 : ℝ) < 1 / ((2 * p + 2).factorial : ℝ) :=
      div_pos one_pos (factorial_cast_pos _)
    have h1 : (∫⁻ x, ENNReal.ofReal ((ℓ x) ^ (2 * p + 2) /
        ((2 * p + 2).factorial : ℝ)) ∂(μ.restrict (Metric.ball (0 : E) 1))) =
        ENNReal.ofReal (1 / ((2 * p + 2).factorial : ℝ)) *
          ∫⁻ x, ENNReal.ofReal ((ℓ x) ^ (2 * p + 2))
            ∂(μ.restrict (Metric.ball (0 : E) 1)) := by
      have hterm : ∀ x : E, ENNReal.ofReal ((ℓ x) ^ (2 * p + 2) /
          ((2 * p + 2).factorial : ℝ)) =
          ENNReal.ofReal (1 / ((2 * p + 2).factorial : ℝ)) *
            ENNReal.ofReal ((ℓ x) ^ (2 * p + 2)) := by
        intro x
        have hrw : (ℓ x) ^ (2 * p + 2) / ((2 * p + 2).factorial : ℝ) =
            (1 / ((2 * p + 2).factorial : ℝ)) * (ℓ x) ^ (2 * p + 2) := by ring
        rw [hrw, ENNReal.ofReal_mul hfac.le]
      rw [show (fun x : E => ENNReal.ofReal ((ℓ x) ^ (2 * p + 2) /
          ((2 * p + 2).factorial : ℝ))) =
          (fun x : E => ENNReal.ofReal (1 / ((2 * p + 2).factorial : ℝ)) *
            ENNReal.ofReal ((ℓ x) ^ (2 * p + 2))) from funext hterm]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h2 : (∫⁻ x, ENNReal.ofReal ((ℓ x) ^ (2 * p + 2))
        ∂(μ.restrict (Metric.ball (0 : E) 1))) =
        ENNReal.ofReal (∫ x in Metric.ball (0 : E) 1, (ℓ x) ^ (2 * p + 2) ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal]
      · exact (by fun_prop : Continuous fun x => (ℓ x) ^ (2 * p + 2)).continuousOn
          |>.integrableOn_compact (isCompact_closedBall 0 1) |>.mono_set
            Metric.ball_subset_closedBall
      · exact ae_of_all _ fun x => pow_of_two_dvd_nonneg ⟨p + 1, by ring⟩
    rw [h1, h2, ← ENNReal.ofReal_mul hfac.le]
    congr 1
    unfold ballSeriesTerm
    ring
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun x => cosh_sub_one_nonneg' _)
    (tsum_nonneg (ballSeriesTerm_nonneg μ ℓ))).mp h_eq

lemma levyCoshPsi_eq_tsum_ballSeries (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (u : E) :
    levyCoshPsi (PiOne α μ) u = ∑' p, levySeriesTerm μ α (innerSL ℝ u) p := by
  calc
    levyCoshPsi (PiOne α μ) u = ∫ x, (Real.cosh (inner ℝ x u) - 1) ∂(PiOne α μ) :=
      levyCoshPsi_PiOne_eq_integral μ hα hα2 u
    _ = ∫ x, (Real.exp (inner ℝ x u) - 1 - inner ℝ x u) ∂(PiOne α μ) := by
      symm
      simpa only [innerSL_apply_apply, real_inner_comm] using
        integral_exp_sub_one_sub_linear_PiOne μ hα hα2 (innerSL ℝ u)
    _ = ∑' p, levySeriesTerm μ α (innerSL ℝ u) p := by
      simpa only [innerSL_apply_apply, real_inner_comm] using
        integral_exp_sub_one_sub_linear_PiOne_eq_tsum μ hα hα2 (innerSL ℝ u)

end PercLib.CriticalLRP.LevyAnalysis


namespace PercLib.CriticalLRP.LevyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Positive-time scaling of the actual canonical cutoff Fourier density.
The two continuous real representatives are compared through their measures. -/
lemma piLamFourierDensity_scaling (μ : Measure E) [μ.IsAddHaarMeasure]
    {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam)
    {t : ℝ≥0} (ht : 0 < t) (x : E) :
    piLamFourierDensity μ hα hα2 lam t x = lam ^ (-(finrank ℝ E : ℝ)) *
      piLamFourierDensity μ hα hα2 1 (levyRescaleTime α lam (t : ℝ)) (lam⁻¹ • x) := by
  have ht0 : 0 < levyRescaleTime α lam (t : ℝ) := by
    apply Real.toNNReal_pos.mpr
    exact mul_pos (Real.rpow_pos_of_pos hlam _) (by exact_mod_cast ht)
  have hm : Measure.map (fun y : E => lam • y)
      (piOneTransition μ hα hα2 (levyRescaleTime α lam (t : ℝ)) : Measure E) =
      (piLamTransition μ hα hα2 lam t : Measure E) :=
    piLamTransition_eq_map μ hα hα2 t
  have hu : (piLamTransition μ hα hα2 1 (levyRescaleTime α lam (t : ℝ)) : Measure E) =
      (piOneTransition μ hα hα2 (levyRescaleTime α lam (t : ℝ)) : Measure E) := by
    simp [piLamTransition, levyRescaleTime, ProbabilityMeasure.toMeasure_map,
      Real.toNNReal_of_nonneg (mul_nonneg (Real.rpow_nonneg hlam.le _) t.coe_nonneg)]
  let g : E → ℝ := fun y => lam ^ (-(finrank ℝ E : ℝ)) *
    piLamFourierDensity μ hα hα2 1 (levyRescaleTime α lam (t : ℝ)) (lam⁻¹ • y)
  have hmeasure : volume.withDensity (fun y => ENNReal.ofReal
      (piLamFourierDensity μ hα hα2 lam t y)) =
      volume.withDensity (fun y => ENNReal.ofReal (g y)) := by
    calc
      _ = (piLamTransition μ hα hα2 lam t : Measure E) :=
        withDensity_piLamFourierDensity μ hα hα2 hlam ht
      _ = Measure.map (fun y : E => lam • y)
          (piOneTransition μ hα hα2 (levyRescaleTime α lam (t : ℝ)) : Measure E) := hm.symm
      _ = Measure.map (fun y : E => lam • y)
          (piLamTransition μ hα hα2 1 (levyRescaleTime α lam (t : ℝ)) : Measure E) := by rw [hu]
      _ = Measure.map (fun y : E => lam • y) (volume.withDensity (fun y =>
          ENNReal.ofReal (piLamFourierDensity μ hα hα2 1
            (levyRescaleTime α lam (t : ℝ)) y))) := by
        rw [withDensity_piLamFourierDensity μ hα hα2 one_pos ht0]
      _ = _ := by
        simpa only [g, ← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _)] using
          map_const_smul_withDensity volume hlam
            ((measurable_piLamFourierDensity μ hα hα2 one_pos ht0).ennreal_ofReal)
  have hKm := measurable_piLamFourierDensity μ hα hα2 hlam ht
  have hgm : Measurable g := by
    exact measurable_const.mul ((measurable_piLamFourierDensity μ hα hα2 one_pos ht0).comp
      (measurable_const_smul lam⁻¹))
  have hae : (fun y => ENNReal.ofReal (piLamFourierDensity μ hα hα2 lam t y)) =ᵐ[volume]
      fun y => ENNReal.ofReal (g y) :=
    (withDensity_eq_iff_of_sigmaFinite hKm.ennreal_ofReal.aemeasurable
      hgm.ennreal_ofReal.aemeasurable).mp hmeasure
  have hreal : piLamFourierDensity μ hα hα2 lam t =ᵐ[volume] g := by
    filter_upwards [hae] with y hy
    exact (ENNReal.ofReal_eq_ofReal_iff
      (piLamFourierDensity_nonneg μ hα hα2 hlam ht y)
      (mul_nonneg (Real.rpow_nonneg hlam.le _)
        (piLamFourierDensity_nonneg μ hα hα2 one_pos ht0 _))).mp hy
  have hKc : Continuous (piLamFourierDensity μ hα hα2 lam t) := by
    apply Complex.continuous_re.comp
    exact continuous_fourierCandidateDensity _
      (integrable_volume_of_integrable_addHaar μ
        (integrable_charFun_piLamTransition μ hα hα2 hlam ht))
  have hgc : Continuous g := by
    apply Continuous.const_mul
    apply Complex.continuous_re.comp
    have hc := continuous_fourierCandidateDensity (E := E)
      (piLamTransition μ hα hα2 1 (levyRescaleTime α lam (t : ℝ)) : Measure E)
      (integrable_volume_of_integrable_addHaar μ
        (integrable_charFun_piLamTransition μ hα hα2 one_pos ht0))
    exact hc.comp (by fun_prop)
  exact congrFun (Measure.eq_of_ae_eq hreal hKc hgc) x

/-- Pointwise scaling of the actual time-integrated stopped Fourier kernel. -/
theorem piLamStoppedFourierDensity_scaling (μ : Measure E) [μ.IsAddHaarMeasure]
    {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) (x : E) :
    piLamStoppedFourierDensity μ hα hα2 1 x = lam ^ ((finrank ℝ E : ℝ) - α) *
      piLamStoppedFourierDensity μ hα hα2 lam (lam • x) := by
  let p : ℝ → ℝ → E → ℝ := fun l t y =>
    if 0 < t then piLamFourierDensity μ hα hα2 l t.toNNReal y else 0
  have hprocess : ∀ (t : ℝ) (y : E), p 1 t y =
      lam ^ (finrank ℝ E : ℝ) * p lam (lam ^ α * t) (lam • y) := by
    intro t y
    by_cases ht : 0 < t
    · have ht' : 0 < lam ^ α * t := mul_pos (Real.rpow_pos_of_pos hlam _) ht
      have hrescale : levyRescaleTime α lam ((lam ^ α * t).toNNReal : ℝ) = t.toNNReal := by
        unfold levyRescaleTime
        rw [Real.coe_toNNReal _ ht'.le, ← mul_assoc, ← Real.rpow_add hlam]
        simp
      have hs := piLamFourierDensity_scaling μ hα hα2 hlam
        (t := (lam ^ α * t).toNNReal) (Real.toNNReal_pos.mpr ht') (lam • y)
      rw [hrescale] at hs
      simp only [p, ht, ht', ite_true]
      rw [hs, ← mul_assoc, ← Real.rpow_add hlam, inv_smul_smul₀ hlam.ne']
      norm_num
    · have ht' : ¬ 0 < lam ^ α * t := by
        exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos
          (Real.rpow_nonneg hlam.le _) (not_lt.mp ht))
      simp [p, ht, ht']
  have h := PercLib.CriticalLRP.TreeRecurrence.stoppedKernel_eq_of_transition_scaling
    p α lam hlam x hprocess
  change (∫ t in Set.Ioi (0 : ℝ), killedPiLamFourierDensity μ hα hα2 1 t x) =
    lam ^ ((finrank ℝ E : ℝ) - α) *
      ∫ t in Set.Ioi (0 : ℝ), killedPiLamFourierDensity μ hα hα2 lam t (lam • x)
  calc
    (∫ t in Set.Ioi (0 : ℝ), killedPiLamFourierDensity μ hα hα2 1 t x) =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * p 1 t x := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      simp [p, killedPiLamFourierDensity, show 0 < t from ht]
    _ = lam ^ ((finrank ℝ E : ℝ) - α) *
        ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(lam ^ (-α)) * s) * p lam s (lam • x) := h
    _ = _ := by
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      simp [p, killedPiLamFourierDensity, show 0 < t from ht]

end PercLib.CriticalLRP.LevyAnalysis


namespace PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.TreeRecurrence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

lemma integrable_exp_mul_stoppedFourierDensity_smul (μ : Measure E) [μ.IsAddHaarMeasure]
    {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) {u : E}
    (hu : levyCoshPsi (PiOne α μ) (lam • u) < 1) :
    Integrable (fun x => piLamStoppedFourierDensity μ hα hα2 lam x *
      Real.exp (inner ℝ x u)) volume := by
  let f : E → ℝ := fun y => piLamStoppedFourierDensity μ hα hα2 1 y *
    Real.exp (inner ℝ y (lam • u))
  have hf : Integrable f volume := integrable_exp_mul_piOneStoppedFourierDensity μ hα hα2 hu
  have hcomp := hf.comp_smul (inv_ne_zero hlam.ne')
  have hpoint (x : E) : (lam ^ ((finrank ℝ E : ℝ) - α : ℝ))⁻¹ • f (lam⁻¹ • x) =
      piLamStoppedFourierDensity μ hα hα2 lam x * Real.exp (inner ℝ x u) := by
    have hs := piLamStoppedFourierDensity_scaling μ hα hα2 hlam (lam⁻¹ • x)
    rw [smul_inv_smul₀ hlam.ne'] at hs
    dsimp [f]
    rw [hs]
    have hinner : inner ℝ (lam⁻¹ • x) (lam • u) = inner ℝ x u := by
      rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]
    rw [hinner]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hlam _)]
  have hscaled := hcomp.smul (lam ^ ((finrank ℝ E : ℝ) - α : ℝ))⁻¹
  exact hscaled.congr (ae_of_all _ fun x => hpoint x)

lemma integral_exp_mul_stoppedFourierDensity_scaling (μ : Measure E) [μ.IsAddHaarMeasure]
    {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) {u : E}
    (hu : levyCoshPsi (PiOne α μ) (lam • u) < 1) :
    (∫ x, piLamStoppedFourierDensity μ hα hα2 lam x * Real.exp (inner ℝ x u)) =
      lam ^ α * (1 - levyCoshPsi (PiOne α μ) (lam • u))⁻¹ := by
  let f : E → ℝ := fun y => piLamStoppedFourierDensity μ hα hα2 1 y *
    Real.exp (inner ℝ y (lam • u))
  have hf : Integrable f volume := integrable_exp_mul_piOneStoppedFourierDensity μ hα hα2 hu
  have hpoint (x : E) : piLamStoppedFourierDensity μ hα hα2 lam x *
      Real.exp (inner ℝ x u) =
      (lam ^ ((finrank ℝ E : ℝ) - α : ℝ))⁻¹ • f (lam⁻¹ • x) := by
    have hs := piLamStoppedFourierDensity_scaling μ hα hα2 hlam (lam⁻¹ • x)
    rw [smul_inv_smul₀ hlam.ne'] at hs
    dsimp [f]
    rw [hs]
    have hinner : inner ℝ (lam⁻¹ • x) (lam • u) = inner ℝ x u := by
      rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]
    rw [hinner]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hlam _)]
  simp_rw [hpoint]
  rw [integral_smul, MeasureTheory.Measure.integral_comp_smul]
  have hmass : (∫ x, f x) = (1 - levyCoshPsi (PiOne α μ) (lam • u))⁻¹ := by
    have ha := integral_exp_inner_piOneStoppedMeasure μ hα hα2 hu
    rw [← withDensity_piOneStoppedFourierDensity μ hα hα2] at ha
    rw [integral_withDensity_eq_integral_toReal_smul
      (measurable_piLamStoppedFourierDensity μ hα hα2 one_pos).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at ha
    simpa only [f, ENNReal.toReal_ofReal (piLamStoppedFourierDensity_nonneg μ hα hα2
      one_pos _), smul_eq_mul] using ha
  rw [hmass]
  simp only [abs_inv, abs_pow, abs_of_pos hlam, smul_eq_mul]
  rw [inv_pow, inv_inv, ← Real.rpow_neg hlam.le, ← Real.rpow_natCast,
    ← mul_assoc, ← Real.rpow_add hlam]
  norm_num

lemma piLamStoppedFourierSlope_nonneg_ae (μ : Measure E) [μ.IsAddHaarMeasure]
    {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) (hlam : 0 < lam) (hne : lam ≠ 1) :
    ∀ᵐ x : E ∂volume, 0 ≤ piLamStoppedFourierSlope μ hα hα2 lam x := by
  let τ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hm : MeasurableSet {z : ℝ × E |
      0 ≤ killedPiLamFourierSlope μ hα hα2 lam z.1 z.2} :=
    measurableSet_le measurable_const
      (stronglyMeasurable_killedPiLamFourierSlope_uncurry μ hα hα2 hlam).measurable
  have hjoint := killedPiLamFourierSlope_nonneg_timeSpace μ hα hα2 hball hlam hne
  have hx : ∀ᵐ x : E ∂volume, ∀ᵐ t ∂τ,
      0 ≤ killedPiLamFourierSlope μ hα hα2 lam t x := by
    have ht := (Measure.ae_prod_iff_ae_ae hm).mp hjoint
    exact (MeasureTheory.Measure.ae_ae_comm hm).mp ht
  filter_upwards [hx] with x hx
  exact integral_nonneg_of_ae hx

lemma piLamStoppedFourierDensity_ratio_nonneg_ae (μ : Measure E) [μ.IsAddHaarMeasure]
    {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) (hlam : 0 < lam) (hne : lam ≠ 1) :
    ∀ᵐ x : E ∂volume, 0 ≤
      (piLamStoppedFourierDensity μ hα hα2 lam x -
        piLamStoppedFourierDensity μ hα hα2 1 x) / (lam - 1) := by
  filter_upwards [piLamStoppedFourierSlope_eq_ratio μ hα hα2 hlam,
    piLamStoppedFourierSlope_nonneg_ae μ hα hα2 hball hlam hne] with x hratio hnon
  rw [hratio]
  exact hnon

end PercLib.CriticalLRP.LevyAnalysis


/-! The independently checked generic product lemmas are inlined below so that
this artifact has no imports outside production. -/

namespace PercLib.CriticalLRP.LevyAnalysis

lemma tendstoInMeasure_of_integral_norm_sub_tendsto
    {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → X → ℝ} {g : X → ℝ}
    (hF_int : ∀ᶠ i in l, Integrable (F i) ν) (hg_int : Integrable g ν)
    (hlim : Tendsto (fun i => ∫ x, ‖F i x - g x‖ ∂ν) l (𝓝 0)) :
    TendstoInMeasure ν F l g := by
  let I : ι → ℝ := fun i => ∫ x, ‖F i x - g x‖ ∂ν
  have hdiff : ∀ᶠ i in l, Integrable (F i - g) ν := by
    filter_upwards [hF_int] with i hi
    exact hi.sub hg_int
  apply tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
  have heq : ∀ᶠ i in l, eLpNorm (F i - g) 1 ν = ENNReal.ofReal (I i) := by
    filter_upwards [hdiff] with i hi
    rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hi]
    rfl
  change Tendsto I l (𝓝 0) at hlim
  simpa only [ENNReal.ofReal_zero] using
    (ENNReal.tendsto_ofReal hlim).congr' (heq.mono fun _ h => h.symm)

lemma prod_sub_eq_sum_repl {R : Type*} [NormedCommRing R] {k : ℕ}
    (A B : Fin k → R) :
    (∏ i, A i) - (∏ i, B i) =
      ∑ j : Fin k, ∏ i : Fin k,
        (if i = j then A i - B i else if i < j then B i else A i) := by
  induction k with
  | zero => simp
  | succ k ih =>
      let RF : Fin (k + 1) → Fin (k + 1) → R := fun j i =>
        if i = j then A i - B i else if i < j then B i else A i
      let RF' : Fin k → Fin k → R := fun j i =>
        if i = j then A i.succ - B i.succ else if i < j then B i.succ else A i.succ
      have ih' := ih (A ∘ Fin.succ) (B ∘ Fin.succ)
      change (∏ i : Fin k, A i.succ) - (∏ i : Fin k, B i.succ) =
        ∑ j : Fin k, ∏ i : Fin k, RF' j i at ih'
      change (∏ i, A i) - (∏ i, B i) = ∑ j : Fin (k + 1), ∏ i, RF j i
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
      calc
        A 0 * (∏ i : Fin k, A i.succ) - B 0 * (∏ i : Fin k, B i.succ) =
            (A 0 - B 0) * (∏ i : Fin k, A i.succ) +
              B 0 * ((∏ i : Fin k, A i.succ) - (∏ i : Fin k, B i.succ)) := by ring
        _ = (A 0 - B 0) * (∏ i : Fin k, A i.succ) +
              B 0 * ∑ j : Fin k, ∏ i : Fin k, RF' j i := by rw [ih']
        _ = _ := by
          congr 1
          · rw [Fin.prod_univ_succ]
            simp [RF]
          · rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _hj
            rw [Fin.prod_univ_succ]
            have hne : (0 : Fin (k + 1)) ≠ j.succ := fun h => Fin.succ_ne_zero j h.symm
            have hpos : (0 : Fin (k + 1)) < j.succ := Fin.succ_pos j
            simp [RF, RF', hne, hpos]

end PercLib.CriticalLRP.LevyAnalysis


namespace PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.TreeRecurrence
open scoped Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

lemma integral_unitBall_exp (μ : Measure E) [μ.IsAddHaarMeasure]
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) (u : E) :
    (∫ x, unitBallIndicator x * Real.exp (inner ℝ x u) ∂(μ : Measure E)) =
      1 + ballCoshDefect μ (innerSL ℝ u) := by
  let ρ : Measure E := μ.restrict (Metric.closedBall (0 : E) 1)
  let _ : IsFiniteMeasure ρ := ⟨by
    change (μ.restrict (Metric.closedBall (0 : E) 1)) Set.univ < ⊤
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hball]
    exact ENNReal.one_lt_top⟩
  have hsymm : Measure.map (fun x : E => -x) ρ = ρ := by
    apply map_neg_restrict_of_invariant μ (map_neg_eq_self_haar μ) measurableSet_closedBall
    intro x
    simp
  have hmass : ρ.real Set.univ = 1 := by
    dsimp [ρ]
    rw [Measure.real_def, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, hball]
    simp
  have hcosh : Integrable (fun x : E => Real.cosh (inner ℝ x u)) ρ := by
    exact (by fun_prop : Continuous fun x : E => Real.cosh (inner ℝ x u)).continuousOn
      |>.integrableOn_compact (isCompact_closedBall 0 1)
  have hsinh : Integrable (fun x : E => Real.sinh (inner ℝ x u)) ρ := by
    exact (by fun_prop : Continuous fun x : E => Real.sinh (inner ℝ x u)).continuousOn
      |>.integrableOn_compact (isCompact_closedBall 0 1)
  have hsinh_zero : (∫ x, Real.sinh (inner ℝ x u) ∂ρ) = 0 := by
    apply integral_eq_zero_of_odd_of_map_neg_eq_self hsymm hsinh
    intro x
    rw [inner_neg_left, Real.sinh_neg]
  have hind : (∫ x, unitBallIndicator x * Real.exp (inner ℝ x u) ∂(μ : Measure E)) =
      ∫ x, Real.exp (inner ℝ x u) ∂ρ := by
    rw [show (fun x : E => unitBallIndicator x * Real.exp (inner ℝ x u)) =
      (Metric.closedBall (0 : E) 1).indicator (fun x => Real.exp (inner ℝ x u)) from by
      funext x
      by_cases hx : ‖x‖ ≤ 1
      · have hx' : x ∈ Metric.closedBall (0 : E) 1 := by simpa [Metric.mem_closedBall,
          dist_zero_right] using hx
        simp [unitBallIndicator, hx, hx']
      · have hx' : x ∉ Metric.closedBall (0 : E) 1 := by simpa [Metric.mem_closedBall,
          dist_zero_right] using hx
        simp [unitBallIndicator, hx, hx']]
    exact integral_indicator measurableSet_closedBall
  calc
    (∫ x, unitBallIndicator x * Real.exp (inner ℝ x u) ∂(μ : Measure E)) =
        ∫ x, Real.exp (inner ℝ x u) ∂ρ := hind
    _ = ∫ x, (Real.cosh (inner ℝ x u) + Real.sinh (inner ℝ x u)) ∂ρ := by
      apply integral_congr_ae
      filter_upwards with x
      exact (Real.cosh_add_sinh _).symm
    _ = ∫ x, Real.cosh (inner ℝ x u) ∂ρ := by
      rw [integral_add hcosh hsinh, hsinh_zero, add_zero]
    _ = ρ.real Set.univ + ∫ x, (Real.cosh (inner ℝ x u) - 1) ∂ρ := by
      have hc := hcosh.sub (integrable_const 1)
      have hdecomp := integral_add hc
        (integrable_const (1 : ℝ) : Integrable (fun _ : E => (1 : ℝ)) ρ)
      have hm : (∫ x : E, (1 : ℝ) ∂ρ) = ρ.real Set.univ := by
        rw [integral_const, smul_eq_mul, mul_one]
      rw [hm] at hdecomp
      calc
        (∫ x, Real.cosh (inner ℝ x u) ∂ρ) =
            ∫ x, ((Real.cosh (inner ℝ x u) - 1) + 1) ∂ρ := by
          apply integral_congr_ae
          filter_upwards with x
          ring
        _ = (∫ x, (Real.cosh (inner ℝ x u) - 1) ∂ρ) + ρ.real Set.univ := hdecomp
        _ = _ := add_comm _ _
    _ = 1 + ballCoshDefect μ (innerSL ℝ u) := by
      rw [hmass, ballCoshDefect, restrict_ball_eq_restrict_closedBall]
      simp only [ρ, innerSL_apply_apply, real_inner_comm]

lemma levySeriesTerm_smul (μ : Measure E) (α : ℝ) (u : E) (s : ℝ) (p : ℕ) :
    levySeriesTerm μ α (innerSL ℝ (s • u)) p =
      s ^ (2 * p + 2) * levySeriesTerm μ α (innerSL ℝ u) p := by
  have hinner (y : E) : innerSL ℝ (s • u) y = s * innerSL ℝ u y := by
    simp only [innerSL_apply_apply, inner_smul_left, starRingEnd_apply, star_trivial]
  unfold levySeriesTerm
  simp_rw [hinner, mul_pow]
  rw [MeasureTheory.integral_const_mul]
  ring

lemma summable_nat_mul_factorial_div (r : ℝ) :
    Summable (fun p : ℕ => ((2 * p + 2 : ℕ) : ℝ) *
      (r ^ (2 * p + 2) / ((2 * p + 2).factorial : ℝ))) := by
  have h := (Real.hasSum_sinh r).summable.mul_left r
  refine h.congr fun p => ?_
  have hfact : (((2 * p + 2).factorial : ℕ) : ℝ) =
      ((2 * p + 2 : ℕ) : ℝ) * ((2 * p + 1).factorial : ℝ) := by
    exact_mod_cast (Nat.factorial_succ (2 * p + 1))
  have hpow : r ^ (2 * p + 2) = r * r ^ (2 * p + 1) := by
    rw [show 2 * p + 2 = (2 * p + 1) + 1 by omega, pow_succ]
    ring
  rw [hfact, hpow]
  field_simp [Nat.factorial_ne_zero]

lemma levySeriesTerm_nat_mul_summable (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (ℓ : E →L[ℝ] ℝ) :
    Summable (fun p : ℕ => ((2 * p + 2 : ℕ) : ℝ) * levySeriesTerm μ α ℓ p) := by
  let C : ℝ := α / (2 - α) * (∫⁻ _y in Metric.ball (0 : E) 1, (1 : ℝ≥0∞) ∂μ).toReal
  have hmajor := (summable_nat_mul_factorial_div ‖ℓ‖).mul_left C
  apply Summable.of_nonneg_of_le (fun p => mul_nonneg (by positivity)
    (levySeriesTerm_nonneg μ hα hα2 ℓ p)) _ hmajor
  intro p
  calc
    ((2 * p + 2 : ℕ) : ℝ) * levySeriesTerm μ α ℓ p ≤
        ((2 * p + 2 : ℕ) : ℝ) *
          ((α / (2 - α) * (∫⁻ _y in Metric.ball (0 : E) 1, (1 : ℝ≥0∞) ∂μ).toReal) *
            (‖ℓ‖ ^ (2 * p + 2) / ((2 * p + 2).factorial : ℝ))) :=
      mul_le_mul_of_nonneg_left (levySeriesTerm_le_majorant μ hα hα2 ℓ p) (by positivity)
    _ = C * (((2 * p + 2 : ℕ) : ℝ) *
        (‖ℓ‖ ^ (2 * p + 2) / ((2 * p + 2).factorial : ℝ))) := by
      dsimp [C]
      ring

lemma levySeriesTerm_nat_mul_eq (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (ℓ : E →L[ℝ] ℝ) (p : ℕ) :
    ((2 * p + 2 : ℕ) : ℝ) * levySeriesTerm μ α ℓ p =
      α * (levySeriesTerm μ α ℓ p + ballSeriesTerm μ ℓ p) := by
  have hN : (0 : ℝ) < ((2 * p + 2 : ℕ) : ℝ) := by positivity
  have hNa : (0 : ℝ) < ((2 * p + 2 : ℕ) : ℝ) - α := by
    have h2 : (2 : ℝ) ≤ ((2 * p + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * p + 2)
    linarith
  unfold levySeriesTerm ballSeriesTerm
  field_simp
  ring

lemma hasDerivAt_levyCoshPsi_ray_one (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (u : E) :
    HasDerivAt (fun s : ℝ => levyCoshPsi (PiOne α μ) (s • u))
      (α * (levyCoshPsi (PiOne α μ) u + ballCoshDefect μ (innerSL ℝ u))) 1 := by
  let A : ℕ → ℝ := levySeriesTerm μ α (innerSL ℝ u)
  let g : ℕ → ℝ → ℝ := fun p s => s ^ (2 * p + 2) * A p
  let g' : ℕ → ℝ → ℝ := fun p s => ((2 * p + 2 : ℕ) : ℝ) *
    s ^ (2 * p + 1) * A p
  let C : ℝ := α / (2 - α) * (∫⁻ _y in Metric.ball (0 : E) 1, (1 : ℝ≥0∞) ∂μ).toReal
  let r : ℝ := 2 * ‖innerSL ℝ u‖
  let M : ℕ → ℝ := fun p => (C / 2) * (((2 * p + 2 : ℕ) : ℝ) *
    (r ^ (2 * p + 2) / ((2 * p + 2).factorial : ℝ)))
  have hM : Summable M := by
    exact (summable_nat_mul_factorial_div r).mul_left (C / 2)
  have hderiv : ∀ p, ∀ s ∈ Set.Ioo (-1 / 2 : ℝ) (3 / 2),
      HasDerivAt (g p) (g' p s) s := by
    intro p s _hs
    simpa only [g, g', show 2 * p + 2 - 1 = 2 * p + 1 by omega] using
      (hasDerivAt_pow (2 * p + 2) s).mul_const (A p)
  have hbound : ∀ p, ∀ s ∈ Set.Ioo (-1 / 2 : ℝ) (3 / 2), ‖g' p s‖ ≤ M p := by
    intro p s hs
    have hs' : |s| < 2 := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    have hA0 : 0 ≤ A p := levySeriesTerm_nonneg μ hα hα2 (innerSL ℝ u) p
    have hA := levySeriesTerm_le_majorant μ hα hα2 (innerSL ℝ u) p
    change ‖((2 * p + 2 : ℕ) : ℝ) * s ^ (2 * p + 1) * A p‖ ≤ M p
    simp only [norm_mul, _root_.norm_natCast, Real.norm_eq_abs, abs_of_nonneg hA0, abs_pow]
    have hspow : |s| ^ (2 * p + 1) ≤ (2 : ℝ) ^ (2 * p + 1) :=
      pow_le_pow_left₀ (abs_nonneg _) hs'.le _
    calc
      ((2 * p + 2 : ℕ) : ℝ) * |s| ^ (2 * p + 1) * A p ≤
          ((2 * p + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * p + 1) *
            (α / (2 - α) * (∫⁻ _y in Metric.ball (0 : E) 1, (1 : ℝ≥0∞) ∂μ).toReal) *
              (‖innerSL ℝ u‖ ^ (2 * p + 2) / ((2 * p + 2).factorial : ℝ)) := by
        have hprod := mul_le_mul hspow hA hA0 (by positivity)
        have hN0 : (0 : ℝ) ≤ ((2 * p + 2 : ℕ) : ℝ) := by positivity
        have hh := mul_le_mul_of_nonneg_left hprod hN0
        simpa only [mul_assoc] using hh
      _ = M p := by
        dsimp [M, C, r]
        rw [mul_pow]
        ring
  have hpoint (s : ℝ) : levyCoshPsi (PiOne α μ) (s • u) = ∑' p, g p s := by
    rw [levyCoshPsi_eq_tsum_ballSeries μ hα hα2]
    apply tsum_congr
    intro p
    exact levySeriesTerm_smul μ α u s p
  have hsum1 : Summable (fun p => g p 1) := by
    simpa only [g, one_pow, one_mul, A] using summable_levySeriesTerm μ hα hα2 (innerSL ℝ u)
  have hmain := hasDerivAt_tsum_of_isPreconnected hM isOpen_Ioo isPreconnected_Ioo
    hderiv hbound (show (1 : ℝ) ∈ Set.Ioo (-1 / 2 : ℝ) (3 / 2) by norm_num)
    hsum1 (show (1 : ℝ) ∈ Set.Ioo (-1 / 2 : ℝ) (3 / 2) by norm_num)
  have hfun : (fun s : ℝ => levyCoshPsi (PiOne α μ) (s • u)) = fun s => ∑' p, g p s :=
    funext hpoint
  rw [hfun]
  convert hmain using 1
  simp only [g', one_pow, mul_one]
  rw [show (∑' p, ((2 * p + 2 : ℕ) : ℝ) * A p) =
      α * (levyCoshPsi (PiOne α μ) u + ballCoshDefect μ (innerSL ℝ u)) from by
    rw [levyCoshPsi_eq_tsum_ballSeries μ hα hα2 u, ballCoshDefect_eq_tsum]
    rw [← (summable_levySeriesTerm μ hα hα2 (innerSL ℝ u)).tsum_add
      (summable_ballSeriesTerm μ (innerSL ℝ u)), ← tsum_mul_left]
    exact tsum_congr fun p => levySeriesTerm_nat_mul_eq μ hα hα2 (innerSL ℝ u) p]

lemma hasDerivAt_integral_exp_stoppedFourierDensity (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) {u : E}
    (hu : levyCoshPsi (PiOne α μ) u < 1) :
    HasDerivAt (fun lam => ∫ x, piLamStoppedFourierDensity μ hα hα2 lam x *
      Real.exp (inner ℝ x u))
      (α * (1 + ballCoshDefect μ (innerSL ℝ u)) *
        (1 - levyCoshPsi (PiOne α μ) u)⁻¹ ^ 2) 1 := by
  let C : E → ℝ := fun v => levyCoshPsi (PiOne α μ) v
  let B : ℝ := ballCoshDefect μ (innerSL ℝ u)
  let M : ℝ → ℝ := (fun lam : ℝ => lam ^ α) * (fun lam : ℝ => 1 - C (lam • u))⁻¹
  have hCne : 1 - C u ≠ 0 := by
    dsimp [C]
    linarith
  have hlocal : ∀ᶠ lam in 𝓝 (1 : ℝ), levyCoshPsi (PiOne α μ) (lam • u) < 1 := by
    have hray : Continuous (fun lam : ℝ => lam • u) := by fun_prop
    have hcont := (continuous_levyCoshPsi_PiOne μ hα hα2).continuousAt.comp
      (x := (1 : ℝ)) hray.continuousAt
    exact hcont.eventually (isOpen_Iio.mem_nhds (by simpa [Function.comp_def] using hu))
  have hM : HasDerivAt M
      (α * (1 - C u)⁻¹ + α * (C u + B) * (1 - C u)⁻¹ ^ 2) 1 := by
    have hp : HasDerivAt (fun lam : ℝ => lam ^ α) α 1 := by
      convert Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := α)
        (Or.inl one_ne_zero) using 1; norm_num
    have hc := hasDerivAt_levyCoshPsi_ray_one μ hα hα2 u
    have hCderiv : HasDerivAt (fun s : ℝ => 1 - C (s • u))
        (-(α * (C u + B))) 1 := by
      convert (hasDerivAt_const (1 : ℝ) 1).sub hc using 1; ring
    have hi := hCderiv.inv (by simpa only [one_smul] using hCne)
    have hprod := hp.mul hi
    simp only [one_smul, Real.one_rpow, one_mul, neg_neg, Pi.inv_apply] at hprod
    convert hprod using 1; field_simp [hCne]
  have heq : α * (1 - C u)⁻¹ + α * (C u + B) * (1 - C u)⁻¹ ^ 2 =
      α * (1 + B) * (1 - C u)⁻¹ ^ 2 := by
    field_simp [hCne]
    ring
  rw [← heq]
  apply hM.congr_of_eventuallyEq
  filter_upwards [hlocal, Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with lam hlam hpos
  rw [integral_exp_mul_stoppedFourierDensity_scaling μ hα hα2 hpos hlam]
  rfl

lemma integral_stableReplacement_exp (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : (volume : Measure E) (Metric.closedBall (0 : E) 1) = 1) {u : E}
    (hu : levyCoshPsi (PiOne α μ) u < 1) :
    (∫ x, conv volume (conv volume (piLamStoppedFourierDensity μ hα hα2 1)
      unitBallIndicator) (piLamStoppedFourierDensity μ hα hα2 1) x *
        Real.exp (inner ℝ x u)) =
      (1 + ballCoshDefect (volume : Measure E) (innerSL ℝ u)) *
        (1 - levyCoshPsi (PiOne α μ) u)⁻¹ ^ 2 := by
  let K : E → ℝ := piLamStoppedFourierDensity μ hα hα2 1
  let f : E → ℝ := fun x => K x * Real.exp (inner ℝ x u)
  let b : E → ℝ := fun x => unitBallIndicator x * Real.exp (inner ℝ x u)
  have hf : Integrable f volume := integrable_exp_mul_piOneStoppedFourierDensity μ hα hα2 hu
  have hb : Integrable b volume := integrable_unitBallIndicator_mul_exp (E := E) u
  have hmid : Integrable ((f ⋆[ContinuousLinearMap.mul ℝ ℝ,
      (volume : Measure E)] b)) volume :=
    hf.integrable_convolution (L := ContinuousLinearMap.mul ℝ ℝ) hb
  have houter : Integrable (((f ⋆[ContinuousLinearMap.mul ℝ ℝ,
      (volume : Measure E)] b) ⋆[ContinuousLinearMap.mul ℝ ℝ,
      (volume : Measure E)] f)) volume :=
    hmid.integrable_convolution (L := ContinuousLinearMap.mul ℝ ℝ) hf
  have hfun : (fun x => conv volume (conv volume K unitBallIndicator) K x *
      Real.exp (inner ℝ x u)) =
      ((f ⋆[ContinuousLinearMap.mul ℝ ℝ, (volume : Measure E)] b) ⋆[
        ContinuousLinearMap.mul ℝ ℝ, (volume : Measure E)] f) := by
    funext x
    have hmid_eq : (fun y => conv volume K unitBallIndicator y * Real.exp (inner ℝ y u)) =
        (f ⋆[ContinuousLinearMap.mul ℝ ℝ, (volume : Measure E)] b) := by
      funext y
      exact conv_mul_exp_eq_convolution K unitBallIndicator u y
    calc
      conv volume (conv volume K unitBallIndicator) K x * Real.exp (inner ℝ x u) =
          ((fun y => conv volume K unitBallIndicator y * Real.exp (inner ℝ y u)) ⋆[
            ContinuousLinearMap.mul ℝ ℝ, (volume : Measure E)] f) x :=
        conv_mul_exp_eq_convolution (conv volume K unitBallIndicator) K u x
      _ = _ := by rw [hmid_eq]
  rw [hfun, integral_convolution _ hmid hf, integral_convolution _ hf hb]
  have hK := integral_exp_inner_piOneStoppedMeasure μ hα hα2 hu
  rw [← withDensity_piOneStoppedFourierDensity μ hα hα2] at hK
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_piLamStoppedFourierDensity μ hα hα2 one_pos).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hK
  simp only [ENNReal.toReal_ofReal (piLamStoppedFourierDensity_nonneg μ hα hα2 one_pos _),
    smul_eq_mul] at hK
  have hB := integral_unitBall_exp (volume : Measure E) hball u
  dsimp [f, b, K]
  rw [hK, hB]
  ring

end PercLib.CriticalLRP.LevyAnalysis


namespace PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.TreeRecurrence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

lemma eventually_levyCoshPsi_smul_lt_one (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) {u : E}
    (hu : levyCoshPsi (PiOne α μ) u < 1) :
    ∀ᶠ lam in 𝓝 (1 : ℝ), levyCoshPsi (PiOne α μ) (lam • u) < 1 := by
  have hray : Continuous (fun lam : ℝ => lam • u) := by fun_prop
  have hcont := (continuous_levyCoshPsi_PiOne μ hα hα2).continuousAt.comp
    (x := (1 : ℝ)) hray.continuousAt
  exact hcont.eventually (isOpen_Iio.mem_nhds (by simpa [Function.comp_def] using hu))

lemma integral_stableRatio_mul_exp_eq_slope (μ : Measure E) [μ.IsAddHaarMeasure]
    {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) {u : E}
    (hu : levyCoshPsi (PiOne α μ) (lam • u) < 1)
    (hu1 : levyCoshPsi (PiOne α μ) u < 1) :
    (∫ x, ((piLamStoppedFourierDensity μ hα hα2 lam x -
      piLamStoppedFourierDensity μ hα hα2 1 x) / (lam - 1)) *
        Real.exp (inner ℝ x u)) =
      slope (fun l => ∫ x, piLamStoppedFourierDensity μ hα hα2 l x *
        Real.exp (inner ℝ x u)) 1 lam := by
  have hiL := integrable_exp_mul_stoppedFourierDensity_smul μ hα hα2 hlam hu
  have hi1 := integrable_exp_mul_piOneStoppedFourierDensity μ hα hα2 hu1
  rw [slope_def_field]
  calc
    (∫ x, ((piLamStoppedFourierDensity μ hα hα2 lam x -
        piLamStoppedFourierDensity μ hα hα2 1 x) / (lam - 1)) *
        Real.exp (inner ℝ x u)) =
        ∫ x, (lam - 1)⁻¹ •
          (piLamStoppedFourierDensity μ hα hα2 lam x * Real.exp (inner ℝ x u) -
            piLamStoppedFourierDensity μ hα hα2 1 x * Real.exp (inner ℝ x u)) := by
      apply integral_congr_ae
      filter_upwards with x
      ring
    _ = (lam - 1)⁻¹ * ∫ x,
          (piLamStoppedFourierDensity μ hα hα2 lam x * Real.exp (inner ℝ x u) -
            piLamStoppedFourierDensity μ hα hα2 1 x * Real.exp (inner ℝ x u)) :=
      integral_smul _ _
    _ = _ := by rw [integral_sub hiL hi1, div_eq_inv_mul]

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.TreeRecurrence
open WithLp

/-- The actual stable stopped density viewed on the production plain carrier.
`toLp` is the literal isometry to the Euclidean carrier; no canonical power law or
finite-window kernel is substituted. -/
noncomputable def plainStableStoppedFourierDensity {d : ℕ} [Nonempty (Fin d)]
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [μ.IsAddHaarMeasure]
    {α : ℝ} (_hα : 0 < α) (_hα2 : α < 2) (lam : ℝ)
    (x : Fin d → ℝ) : ℝ :=
  piLamStoppedFourierDensity μ _hα _hα2 lam (toLp 2 x)

/-- Arbitrary-tree scaling of the actual stable stopped density on the
production plain coordinate carrier. -/
theorem spatialIntegral_plainStableStoppedFourier_scaling {d k : ℕ} [Nonempty (Fin d)]
    (G : SimpleGraph (Fin (k + 1))) (hG : G.IsTree)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2)
    (w : Fin k → Fin d → ℕ) (p : ℕ) (hp : ∑ i, monomialDegree (w i) = p) :
    ∀ lam : ℝ, 0 < lam →
      spatialIntegral G (plainStableStoppedFourierDensity μ hα hα2 1)
        (fun i => coordinateMonomial (w i)) (piLebesgue d k) =
      lam ^ (-(p : ℝ) - α * (k : ℝ)) *
        parametricIntegral G (fun lam => plainStableStoppedFourierDensity μ hα hα2 lam)
          (fun i => coordinateMonomial (w i)) (piLebesgue d k) lam := by
  intro lam hlam
  apply spatialIntegral_eq_scaled_parametricIntegral_of_kernel_scaling
    G hG _ _ w p hp α lam hlam
  intro z
  have h := piLamStoppedFourierDensity_scaling μ hα hα2 hlam (toLp 2 z)
  simpa only [plainStableStoppedFourierDensity, finrank_euclideanSpace_fin,
    WithLp.toLp_smul] using h

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis


end PercLib.CriticalLRP.LevyAnalysis


namespace PercLib.CriticalLRP.LevyAnalysis

open MeasureTheory Set Filter ProbabilityTheory
open PercLib.CriticalLRP.TreeRecurrence
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The continuous linear form on edge coordinates which evaluates an original
inner-product atom at the non-root vertex `v q` before incidence substitution. -/
noncomputable def stableTreeAtomCLM {k : ℕ} {G : SimpleGraph (Fin (k + 1))}
    (hG : G.IsTree) {τ : Type*} (v : τ → Fin k) (u : τ → E) (q : τ) :
    StrongDual ℝ (PiLp 2 (fun _ : Fin k => E)) := by
  classical
  let e := orderedEdgesFinEquiv hG
  let J : (Fin k → E) ≃ₗ[ℝ] (Fin k → E) := incidenceLinearEquiv hG.connected e
  let Jc : (Fin k → E) ≃L[ℝ] (Fin k → E) := J.toContinuousLinearEquiv
  let C : PiLp 2 (fun _ : Fin k => E) ≃L[ℝ] (Fin k → E) :=
    PiLp.continuousLinearEquiv 2 ℝ _
  exact (innerSL ℝ (u q)).comp (((ContinuousLinearMap.proj (v q) :
    (Fin k → E) →L[ℝ] E)).comp
      ((C.trans Jc.symm.toContinuousLinearEquiv).toContinuousLinearMap))

@[simp] lemma stableTreeAtomCLM_apply {k : ℕ} {G : SimpleGraph (Fin (k + 1))}
    (hG : G.IsTree) {τ : Type*} (v : τ → Fin k) (u : τ → E) (q : τ)
    (z : Fin k → E) :
    stableTreeAtomCLM hG v u q (WithLp.toLp 2 z) =
      inner ℝ (u q)
        ((incidenceLinearEquiv hG.connected (orderedEdgesFinEquiv hG)).symm z (v q)) := by
  rfl

end PercLib.CriticalLRP.LevyAnalysis


namespace PercLib.CriticalLRP.LevyAnalysis

/-- Total exponent of the inner-product atoms assigned to one vertex. -/
noncomputable def stableVertexMonomialDegree {k : ℕ} {τ : Type*}
    (s : Finset τ) (v : τ → Fin k) (a : τ → ℕ) (i : Fin k) : ℕ := by
  classical
  exact ∑ q ∈ s with v q = i, a q

lemma sum_stableVertexMonomialDegree {k : ℕ} {τ : Type*}
    (s : Finset τ) (v : τ → Fin k) (a : τ → ℕ) :
    (∑ i, stableVertexMonomialDegree s v a i) = ∑ q ∈ s, a q := by
  classical
  simpa only [stableVertexMonomialDegree] using Finset.sum_fiberwise s v a

lemma stableVertexMonomial_smul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {τ : Type*}
    (s : Finset τ) (v : τ → Fin k) (u : τ → E) (a : τ → ℕ) (i : Fin k)
    (c : ℝ) (x : E) :
    vertexMonomial s v u a i (c • x) =
      c ^ stableVertexMonomialDegree s v a i * vertexMonomial s v u a i x := by
  classical
  simp only [vertexMonomial, stableVertexMonomialDegree, real_inner_smul_right,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end PercLib.CriticalLRP.LevyAnalysis


namespace PercLib.CriticalLRP.LevyAnalysis

open MeasureTheory Metric Set Filter ProbabilityTheory
open PercLib.CriticalLRP.TreeRecurrence
open scoped Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The unit-cutoff stable difference quotient converges in `L¹` after
multiplication by any exponential in its genuine MGF domain.  The proof uses
only monotonicity, the unweighted `L¹` derivative, and the exact MGF mass. -/
theorem tendsto_integral_norm_stableRatio_mul_exp_sub
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : (volume : Measure E) (Metric.closedBall (0 : E) 1) = 1)
    {u : E} (hu : levyCoshPsi (PiOne α (volume : Measure E)) u < 1) :
    Tendsto (fun lam => ∫ x : E,
      ‖((piLamStoppedFourierDensity (volume : Measure E) hα hα2 lam x -
          piLamStoppedFourierDensity (volume : Measure E) hα hα2 1 x) / (lam - 1)) *
          Real.exp (inner ℝ x u) -
        (α * conv volume (conv volume
          (piLamStoppedFourierDensity (volume : Measure E) hα hα2 1) unitBallIndicator)
          (piLamStoppedFourierDensity (volume : Measure E) hα hα2 1) x) *
          Real.exp (inner ℝ x u)‖)
      (𝓝[≠] 1) (𝓝 0) := by
  let K : ℝ → E → ℝ := fun l => piLamStoppedFourierDensity (volume : Measure E) hα hα2 l
  let R : E → ℝ := fun x => conv volume (conv volume (K 1) unitBallIndicator) (K 1) x
  let m : ℝ → ℝ := fun l => ∫ x, K l x * Real.exp (inner ℝ x u)
  let F : ℝ → E → ℝ := fun l x =>
    ((K l x - K 1 x) / (l - 1)) * Real.exp (inner ℝ x u)
  let G : E → ℝ := fun x => (α * R x) * Real.exp (inner ℝ x u)
  change Tendsto (fun l => ∫ x, ‖F l x - G x‖) (𝓝[≠] 1) (𝓝 0)
  have hKi (l : ℝ) (hl : 0 < l) (hlu : levyCoshPsi (PiOne α (volume : Measure E))
      (l • u) < 1) : Integrable (fun x => K l x * Real.exp (inner ℝ x u)) volume :=
    integrable_exp_mul_stoppedFourierDensity_smul (volume : Measure E) hα hα2 hl hlu
  have hRi : Integrable R volume := by
    have hC0 : levyCoshPsi (PiOne α (volume : Measure E)) (0 : E) < 1 := by
      rw [levyCoshPsi_zero]
      norm_num
    have hK : Integrable (fun x => K 1 x * Real.exp (inner ℝ x (0 : E))) volume := by
      simpa only [K] using integrable_exp_mul_piOneStoppedFourierDensity
        (volume : Measure E) hα hα2 hC0
    have h := integrable_conv_unitBall_conv_mul_exp (K 1) (0 : E) hK
    simpa only [inner_zero_right, Real.exp_zero, mul_one, R] using h
  have hGui : Integrable (fun x => R x * Real.exp (inner ℝ x u)) volume := by
    have hu1 : levyCoshPsi (PiOne α (volume : Measure E)) ((1 : ℝ) • u) < 1 := by
      simpa using hu
    have hK := hKi 1 one_pos hu1
    simpa only [R] using integrable_conv_unitBall_conv_mul_exp (K 1) u hK
  have hGi : Integrable G volume := by
    have h := hGui.const_mul α
    exact h.congr (ae_of_all _ fun x => by dsimp [G]; ring)
  have hG0 : ∀ᵐ x : E ∂volume, 0 ≤ G x := by
    filter_upwards with x
    have hK0 : ∀ y, 0 ≤ K 1 y := piLamStoppedFourierDensity_nonneg
      (volume : Measure E) hα hα2 one_pos
    have hb0 : ∀ y : E, 0 ≤ unitBallIndicator y := by
      intro y
      unfold unitBallIndicator
      split_ifs <;> norm_num
    exact mul_nonneg (mul_nonneg hα.le (conv_nonneg (conv_nonneg hK0 hb0) hK0 x))
      (Real.exp_pos _).le
  have hmass : Tendsto (fun l => slope m 1 l) (𝓝[≠] 1) (𝓝 (∫ x, G x)) := by
    have hd := (hasDerivAt_integral_exp_stoppedFourierDensity
      (volume : Measure E) hα hα2 hu).tendsto_slope
    have hrep := integral_stableReplacement_exp (volume : Measure E) hα hα2 hball hu
    have hGmass : (∫ x, G x) = α * (1 + ballCoshDefect (volume : Measure E)
        (innerSL ℝ u)) * (1 - levyCoshPsi (PiOne α (volume : Measure E)) u)⁻¹ ^ 2 := by
      calc
        (∫ x, G x) = α * ∫ x, R x * Real.exp (inner ℝ x u) := by
          simp_rw [G, mul_assoc]
          exact integral_const_mul _ _
        _ = _ := by
          rw [show (fun x => R x * Real.exp (inner ℝ x u)) = fun x =>
            conv volume (conv volume (K 1) unitBallIndicator) (K 1) x *
              Real.exp (inner ℝ x u) from rfl]
          dsimp only [K]
          rw [hrep]
          ring
    change Tendsto (slope m 1) (𝓝[≠] 1) (𝓝 (∫ x, G x))
    rw [hGmass]
    exact hd
  have hbase : Tendsto (fun l => ∫ x : E,
      ‖(K l x - K 1 x) / (l - 1) - α * R x‖) (𝓝[≠] 1) (𝓝 0) := by
    exact tendsto_integral_norm_piLamStoppedFourierDensity_ratio_sub_convBall
      (E := E) hα hα2 hball
  apply tendsto_of_seq_tendsto
  intro l hl
  have hpos : ∀ᶠ n in atTop, 0 < l n :=
    hl.eventually (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one))
  have hne : ∀ᶠ n in atTop, l n ≠ 1 := hl.eventually self_mem_nhdsWithin
  have hul : ∀ᶠ n in atTop, levyCoshPsi (PiOne α (volume : Measure E)) (l n • u) < 1 :=
    hl.eventually (mem_nhdsWithin_of_mem_nhds
      (eventually_levyCoshPsi_smul_lt_one (volume : Measure E) hα hα2 hu))
  have hratio_int : ∀ᶠ n in atTop, Integrable (fun x =>
      (K (l n) x - K 1 x) / (l n - 1)) volume := by
    filter_upwards [hpos] with n hn
    have hsub := (integrable_piLamStoppedFourierDensity (volume : Measure E)
      hα hα2 hn).sub (integrable_piLamStoppedFourierDensity
        (volume : Measure E) hα hα2 one_pos)
    exact (hsub.const_mul (l n - 1)⁻¹).congr (ae_of_all _ fun x => by
      simp only [Pi.sub_apply, K]
      ring)
  have hmeasure : TendstoInMeasure volume (fun n x =>
      (K (l n) x - K 1 x) / (l n - 1)) atTop (fun x => α * R x) := by
    apply tendstoInMeasure_of_integral_norm_sub_tendsto hratio_int (hRi.const_mul α)
    exact hbase.comp hl
  have hmass' : Tendsto (fun n => ∫ x, F (l n) x) atTop (𝓝 (∫ x, G x)) := by
    apply hmass.comp hl |>.congr'
    filter_upwards [hpos, hul] with n hn hnu
    exact (integral_stableRatio_mul_exp_eq_slope (volume : Measure E) hα hα2 hn hnu hu).symm
  change Tendsto (fun n => ∫ x, ‖F (l n) x - G x‖) atTop (𝓝 0)
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have hmns := hmeasure.comp hns
  obtain ⟨ms, hms, hpoint⟩ := hmns.exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  have hFint : ∀ᶠ n in atTop, Integrable (F (l (ns (ms n)))) volume := by
    have hp := hms.tendsto_atTop.eventually (hns.eventually hpos)
    have hu' := hms.tendsto_atTop.eventually (hns.eventually hul)
    filter_upwards [hp, hu'] with n hn hnu
    have h1 := hKi (l (ns (ms n))) hn hnu
    have h2 := hKi 1 one_pos (by simpa using hu)
    exact ((h1.sub h2).const_mul (l (ns (ms n)) - 1)⁻¹).congr
      (ae_of_all _ fun x => by dsimp [F]; ring)
  have hFmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (F (l (ns (ms n)))) volume :=
    hFint.mono fun _ h => h.aestronglyMeasurable
  have hF0 : ∀ᶠ n in atTop, ∀ᵐ x ∂volume, 0 ≤ F (l (ns (ms n))) x := by
    have hp := hms.tendsto_atTop.eventually (hns.eventually hpos)
    have hn' := hms.tendsto_atTop.eventually (hns.eventually hne)
    filter_upwards [hp, hn'] with n hn hnn
    filter_upwards [piLamStoppedFourierDensity_ratio_nonneg_ae
      (volume : Measure E) hα hα2 hball hn hnn] with x hx
    exact mul_nonneg hx (Real.exp_pos _).le
  have hpointW : ∀ᵐ x ∂volume, Tendsto (fun n => F (l (ns (ms n))) x)
      atTop (𝓝 (G x)) := by
    filter_upwards [hpoint] with x hx
    exact hx.mul_const (Real.exp (inner ℝ x u))
  have hmassW := (hmass'.comp hns).comp hms.tendsto_atTop
  exact tendsto_integral_norm_sub_of_nonneg_of_integral_tendsto
    hFmeas hFint hGi hF0 hG0 hpointW hmassW

end PercLib.CriticalLRP.LevyAnalysis


namespace PercLib.CriticalLRP.LevyAnalysis

open MeasureTheory Metric Set Filter ProbabilityTheory
open scoped BigOperators

/-- The product-form cutoff difference quotient at unit cutoff. -/
noncomputable def stableIndependentProductSlope
    {E : Type*} [Zero E] {n : ℕ} (K : ℝ → E → ℝ) (l : ℝ)
    (z : Fin n → E) : ℝ :=
  ((∏ i, K l (z i)) - (∏ i, K 1 (z i))) / (l - 1)

/-- The product rule derivative of an independent finite product, with one
replacement in each summand. -/
noncomputable def stableIndependentProductDerivative
    {E : Type*} [Zero E] {n : ℕ} (K D : E → ℝ) (z : Fin n → E) : ℝ :=
  ∑ j, D (z j) * ∏ i ∈ Finset.univ.erase j, K (z i)

/-- Exact ordered telescope for the independent-product difference quotient. -/
lemma stableIndependentProductSlope_eq_sum
    {E : Type*} [Zero E] {n : ℕ} (K : ℝ → E → ℝ) (l : ℝ)
    (z : Fin n → E) :
    stableIndependentProductSlope K l z =
      ∑ j : Fin n, ∏ i : Fin n,
        (if i = j then (K l (z i) - K 1 (z i)) / (l - 1)
          else if i < j then K 1 (z i) else K l (z i)) := by
  classical
  let A : Fin n → ℝ := fun i => K l (z i)
  let B : Fin n → ℝ := fun i => K 1 (z i)
  let RF : Fin n → Fin n → ℝ := fun j i =>
    if i = j then A i - B i else if i < j then B i else A i
  let TF : Fin n → Fin n → ℝ := fun j i =>
    if i = j then (A i - B i) / (l - 1) else if i < j then B i else A i
  change ((∏ i, A i) - (∏ i, B i)) / (l - 1) = ∑ j, ∏ i, TF j i
  rw [prod_sub_eq_sum_repl A B, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _hj
  change (∏ i, RF j i) / (l - 1) = ∏ i, TF j i
  have hrest : (∏ i ∈ Finset.univ.erase j, RF j i) =
      ∏ i ∈ Finset.univ.erase j, TF j i := by
    apply Finset.prod_congr rfl
    intro i hi
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    simp [RF, TF, hij]
  rw [← Finset.mul_prod_erase Finset.univ (RF j) (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (TF j) (Finset.mem_univ j), hrest]
  simp only [RF, TF, ite_true]
  ring

end PercLib.CriticalLRP.LevyAnalysis


namespace PercLib.CriticalLRP.LevyAnalysis

/-- The erase-form product derivative is also a product of coordinate
`if`-factors. -/
lemma stableIndependentProductDerivative_eq_sum_prod_ite
    {E : Type*} [Zero E] {n : ℕ} (K D : E → ℝ) (z : Fin n → E) :
    stableIndependentProductDerivative K D z =
      ∑ j : Fin n, ∏ i : Fin n, if i = j then D (z i) else K (z i) := by
  classical
  unfold stableIndependentProductDerivative
  apply Finset.sum_congr rfl
  intro j _hj
  let f : Fin n → ℝ := fun i => if i = j then D (z i) else K (z i)
  change D (z j) * (∏ i ∈ Finset.univ.erase j, K (z i)) = ∏ i, f i
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)]
  simp only [f, ite_true]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hij : i ≠ j := Finset.ne_of_mem_erase hi
  simp [hij]

end PercLib.CriticalLRP.LevyAnalysis


namespace PercLib.CriticalLRP.LevyAnalysis

open MeasureTheory Metric Set Filter ProbabilityTheory
open PercLib.CriticalLRP.TreeRecurrence
open scoped Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Full exponential-weighted `L¹` differentiation of finite independent
products of the actual stable stopped kernel. -/
theorem tendsto_integral_norm_stableIndependentProduct_mul_exp
    {n : ℕ} {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : (volume : Measure E) (Metric.closedBall (0 : E) 1) = 1)
    (U : Fin n → E) (hU : ∀ i, levyCoshPsi (PiOne α (volume : Measure E)) (U i) < 1) :
    let K : ℝ → E → ℝ := fun l => piLamStoppedFourierDensity (volume : Measure E) hα hα2 l
    let R : E → ℝ := fun x => conv volume (conv volume (K 1) unitBallIndicator) (K 1) x
    Tendsto (fun l => ∫ z : Fin n → E,
      ‖stableIndependentProductSlope K l z * Real.exp (∑ i, inner ℝ (z i) (U i)) -
        stableIndependentProductDerivative (K 1) (fun x => α * R x) z *
          Real.exp (∑ i, inner ℝ (z i) (U i))‖ ∂(Measure.pi fun _ : Fin n => volume))
      (𝓝[≠] 1) (𝓝 0) := by
  classical
  dsimp only
  let K : ℝ → E → ℝ := fun l => piLamStoppedFourierDensity (volume : Measure E) hα hα2 l
  let R : E → ℝ := fun x => conv volume (conv volume (K 1) unitBallIndicator) (K 1) x
  let D : E → ℝ := fun x => α * R x
  let e : Fin n → E → ℝ := fun i x => Real.exp (inner ℝ x (U i))
  let W : (Fin n → E) → ℝ := fun z => Real.exp (∑ i, inner ℝ (z i) (U i))
  let m : Fin n → ℝ → ℝ := fun i l => ∫ x, K l x * e i x
  let b : Fin n → ℝ := fun i => α * (1 + ballCoshDefect (volume : Measure E)
    (innerSL ℝ (U i))) * (1 - levyCoshPsi (PiOne α (volume : Measure E)) (U i))⁻¹ ^ 2
  let N : ℝ := ∑ j, b j * ∏ i ∈ Finset.univ.erase j, m i 1
  let F : ℝ → (Fin n → E) → ℝ := fun l z => stableIndependentProductSlope K l z * W z
  let G : (Fin n → E) → ℝ := fun z => stableIndependentProductDerivative (K 1) D z * W z
  let M : ℝ → ℝ := fun l => ∏ i, m i l
  change Tendsto (fun l => ∫ z, ‖F l z - G z‖ ∂(Measure.pi
      (fun _ : Fin n => volume))) (𝓝[≠] 1) (𝓝 0)
  have hW (z : Fin n → E) : W z = ∏ i, e i (z i) := by
    dsimp [W, e]
    exact Real.exp_sum Finset.univ (fun i => inner ℝ (z i) (U i))
  have hK1w (i : Fin n) : Integrable (fun x => K 1 x * e i x) volume := by
    have hu1 : levyCoshPsi (PiOne α (volume : Measure E)) ((1 : ℝ) • U i) < 1 := by
      simpa using hU i
    simpa only [K, e] using integrable_exp_mul_stoppedFourierDensity_smul
      (volume : Measure E) hα hα2 one_pos hu1
  have hKw (l : ℝ) (hl : 0 < l) (i : Fin n)
      (hlu : levyCoshPsi (PiOne α (volume : Measure E)) (l • U i) < 1) :
      Integrable (fun x => K l x * e i x) volume := by
    simpa only [K, e] using integrable_exp_mul_stoppedFourierDensity_smul
      (volume : Measure E) hα hα2 hl hlu
  have hDw (i : Fin n) : Integrable (fun x => D x * e i x) volume := by
    have h := integrable_conv_unitBall_conv_mul_exp (K 1) (U i) (hK1w i)
    have hαm := h.const_mul α
    exact hαm.congr (ae_of_all _ fun x => by dsimp [D, R, e] at *; ring)
  have hDmass (i : Fin n) : (∫ x, D x * e i x) = b i := by
    have hrep := integral_stableReplacement_exp (volume : Measure E) hα hα2 hball (hU i)
    calc
      (∫ x, D x * e i x) = α * ∫ x, R x * e i x := by
        simp_rw [D, mul_assoc]
        exact integral_const_mul _ _
      _ = b i := by
        dsimp only [R, e, b, K]
        rw [hrep]
        ring
  have hAint (l : ℝ) (hl : 0 < l)
      (hlU : ∀ i, levyCoshPsi (PiOne α (volume : Measure E)) (l • U i) < 1) :
      Integrable (fun z : Fin n → E => ∏ i, K l (z i) * e i (z i)) (Measure.pi
      (fun _ : Fin n => volume)) := by
    exact Integrable.fintype_prod (fun i => hKw l hl i (hlU i))
  have hA1int : Integrable (fun z : Fin n → E => ∏ i, K 1 (z i) * e i (z i)) (Measure.pi
      (fun _ : Fin n => volume)) := by
    exact Integrable.fintype_prod hK1w
  have hratio (l z) : F l z * 1 = F l z := mul_one _
  have hterm (j : Fin n) : (fun z : Fin n → E =>
      (D (z j) * ∏ i ∈ Finset.univ.erase j, K 1 (z i)) * W z) =
      (fun z => ∏ i, if i = j then D (z i) * e i (z i) else K 1 (z i) * e i (z i)) := by
    funext z
    let f : Fin n → ℝ := fun i =>
      if i = j then D (z i) * e i (z i) else K 1 (z i) * e i (z i)
    have hf : (∏ i, f i) = (D (z j) * e j (z j)) *
        ∏ i ∈ Finset.univ.erase j, K 1 (z i) * e i (z i) := by
      rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)]
      simp only [f, ite_true]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      simp [hij]
    rw [hW]
    change (D (z j) * ∏ i ∈ Finset.univ.erase j, K 1 (z i)) * (∏ i, e i (z i)) = ∏ i, f i
    rw [hf, Finset.prod_mul_distrib,
      ← Finset.mul_prod_erase Finset.univ (fun i => e i (z i)) (Finset.mem_univ j)]
    ring
  have hterm_int (j : Fin n) : Integrable (fun z : Fin n → E =>
      (D (z j) * ∏ i ∈ Finset.univ.erase j, K 1 (z i)) * W z) (Measure.pi
      (fun _ : Fin n => volume)) := by
    rw [hterm j]
    apply Integrable.fintype_prod
      (μ := fun _ : Fin n => (volume : Measure E))
      (f := fun i x => if i = j then D x * e i x else K 1 x * e i x)
    intro i
    by_cases hij : i = j
    · subst i
      simpa using hDw j
    · simpa [hij] using hK1w i
  have hGi : Integrable G (Measure.pi
      (fun _ : Fin n => volume)) := by
    change Integrable (fun z => stableIndependentProductDerivative (K 1) D z * W z) (Measure.pi
      (fun _ : Fin n => volume))
    simp only [stableIndependentProductDerivative, Finset.sum_mul]
    exact integrable_finsetSum Finset.univ (fun j _ => hterm_int j)
  have hG0 : ∀ᵐ z ∂(Measure.pi
      (fun _ : Fin n => volume)), 0 ≤ G z := by
    filter_upwards with z
    apply mul_nonneg _ (Real.exp_pos _).le
    rw [stableIndependentProductDerivative_eq_sum_prod_ite]
    apply Finset.sum_nonneg
    intro j _hj
    apply Finset.prod_nonneg
    intro i _hi
    by_cases hij : i = j
    · subst i
      simp only [ite_true, D, R]
      have hK0 : ∀ y, 0 ≤ K 1 y := piLamStoppedFourierDensity_nonneg
        (volume : Measure E) hα hα2 one_pos
      have hb0 : ∀ y : E, 0 ≤ unitBallIndicator y := by
        intro y
        unfold unitBallIndicator
        split_ifs <;> norm_num
      exact mul_nonneg hα.le (conv_nonneg (conv_nonneg hK0 hb0) hK0 _)
    · simp only [hij, ite_false, K]
      exact piLamStoppedFourierDensity_nonneg (volume : Measure E) hα hα2 one_pos _
  have hterm_mass (j : Fin n) :
      (∫ z, (D (z j) * ∏ i ∈ Finset.univ.erase j, K 1 (z i)) * W z ∂(Measure.pi
      (fun _ : Fin n => volume))) =
        b j * ∏ i ∈ Finset.univ.erase j, m i 1 := by
    rw [hterm j, MeasureTheory.integral_fintype_prod_eq_prod
      (μ := fun _ : Fin n => (volume : Measure E))
      (f := fun i x => if i = j then D x * e i x else K 1 x * e i x)]
    let c : Fin n → ℝ := fun i => if i = j then b i else m i 1
    calc
      (∏ i, ∫ x, if i = j then D x * e i x else K 1 x * e i x) = ∏ i, c i := by
        apply Finset.prod_congr rfl
        intro i _hi
        by_cases hij : i = j
        · subst i
          simp only [c, ite_true]
          rw [hDmass]
        · simp only [hij, ite_false, c, m]
      _ = b j * ∏ i ∈ Finset.univ.erase j, m i 1 := by
        rw [← Finset.mul_prod_erase Finset.univ c (Finset.mem_univ j)]
        simp only [c, ite_true]
        congr 1
        apply Finset.prod_congr rfl
        intro i hi
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        change (if i = j then b i else m i 1) = m i 1
        simp [hij]
  have hGmass : (∫ z, G z ∂(Measure.pi
      (fun _ : Fin n => volume))) = N := by
    change (∫ z, stableIndependentProductDerivative (K 1) D z * W z ∂(Measure.pi
      (fun _ : Fin n => volume))) = N
    simp only [stableIndependentProductDerivative, Finset.sum_mul]
    rw [MeasureTheory.integral_finsetSum (μ := (Measure.pi
      (fun _ : Fin n => volume))) Finset.univ (fun j _ => hterm_int j)]
    dsimp only [N]
    exact Finset.sum_congr rfl fun j _ => hterm_mass j
  have hdb (i : Fin n) : HasDerivAt (m i) (b i) 1 := by
    simpa only [m, b, K, e] using hasDerivAt_integral_exp_stoppedFourierDensity
      (volume : Measure E) hα hα2 (hU i)
  have hM : HasDerivAt M N 1 := by
    have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun i l => m i l) (f' := b) (fun i _ => hdb i)
    have hcoef : (∑ i, (∏ j ∈ Finset.univ.erase i, m j 1) • b i) = N := by
      dsimp only [N]
      apply Finset.sum_congr rfl
      intro j _hj
      simp only [smul_eq_mul]
      ring
    rw [hcoef] at h
    simpa only [M] using h
  have hmass : Tendsto (slope M 1) (𝓝[≠] 1) (𝓝 N) := hM.tendsto_slope
  have hpos : ∀ᶠ l in 𝓝[≠] (1 : ℝ), 0 < l :=
    nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  have hlU : ∀ᶠ l in 𝓝[≠] (1 : ℝ), ∀ i,
      levyCoshPsi (PiOne α (volume : Measure E)) (l • U i) < 1 := by
    apply Filter.eventually_all.2
    intro i
    exact nhdsWithin_le_nhds
      (eventually_levyCoshPsi_smul_lt_one (volume : Measure E) hα hα2 (hU i))
  have hraw (l : ℝ) (z : Fin n → E) : F l z =
      ((∏ i, K l (z i) * e i (z i)) - (∏ i, K 1 (z i) * e i (z i))) / (l - 1) := by
    dsimp only [F, stableIndependentProductSlope]
    rw [hW]
    simp_rw [Finset.prod_mul_distrib]
    ring
  have hFint : ∀ᶠ l in 𝓝[≠] (1 : ℝ), Integrable (F l) (Measure.pi
      (fun _ : Fin n => volume)) := by
    filter_upwards [hpos, hlU] with l hl hlUi
    have h := ((hAint l hl hlUi).sub hA1int).mul_const (l - 1)⁻¹
    exact h.congr (ae_of_all _ fun z => by
      rw [hraw]
      simp only [Pi.sub_apply]
      ring)
  have hmass_eq : ∀ᶠ l in 𝓝[≠] (1 : ℝ), (∫ z, F l z ∂(Measure.pi
      (fun _ : Fin n => volume))) = slope M 1 l := by
    filter_upwards [hpos, hlU] with l hl hlUi
    have hI := hAint l hl hlUi
    rw [show F l = fun z =>
      ((∏ i, K l (z i) * e i (z i)) - (∏ i, K 1 (z i) * e i (z i))) / (l - 1)
      from funext (hraw l)]
    simp_rw [div_eq_mul_inv]
    rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_sub hI hA1int]
    have hpl : (∫ z, ∏ i, K l (z i) * e i (z i) ∂(Measure.pi
      (fun _ : Fin n => volume))) = ∏ i, m i l := by
      exact MeasureTheory.integral_fintype_prod_eq_prod
        (μ := fun _ : Fin n => (volume : Measure E))
        (f := fun i x => K l x * e i x)
    have hp1 : (∫ z, ∏ i, K 1 (z i) * e i (z i) ∂(Measure.pi
      (fun _ : Fin n => volume))) = ∏ i, m i 1 := by
      exact MeasureTheory.integral_fintype_prod_eq_prod
        (μ := fun _ : Fin n => (volume : Measure E))
        (f := fun i x => K 1 x * e i x)
    rw [hpl, hp1]
    simp only [M, m, slope_def_field]
    ring
  have hmass' : Tendsto (fun l => ∫ z, F l z ∂(Measure.pi
      (fun _ : Fin n => volume))) (𝓝[≠] 1) (𝓝 (∫ z, G z ∂(Measure.pi
      (fun _ : Fin n => volume)))) := by
    rw [hGmass]
    apply hmass.congr'
    exact hmass_eq.mono fun _ h => h.symm
  have hbase : Tendsto (fun l => ∫ x : E,
      ‖(K l x - K 1 x) / (l - 1) - D x‖) (𝓝[≠] 1) (𝓝 0) := by
    exact tendsto_integral_norm_piLamStoppedFourierDensity_ratio_sub_convBall
      (E := E) hα hα2 hball
  have hRi : Integrable R volume := by
    have hC0 : levyCoshPsi (PiOne α (volume : Measure E)) (0 : E) < 1 := by
      rw [levyCoshPsi_zero]
      norm_num
    have hK : Integrable (fun x => K 1 x * Real.exp (inner ℝ x (0 : E))) volume := by
      simpa only [K] using integrable_exp_mul_piOneStoppedFourierDensity
        (volume : Measure E) hα hα2 hC0
    have h := integrable_conv_unitBall_conv_mul_exp (K 1) (0 : E) hK
    simpa only [inner_zero_right, Real.exp_zero, mul_one, R] using h
  apply tendsto_of_seq_tendsto
  intro l hl
  have hp : ∀ᶠ n in atTop, 0 < l n := hl.eventually hpos
  have hn : ∀ᶠ n in atTop, l n ≠ 1 := hl.eventually self_mem_nhdsWithin
  have hlu : ∀ᶠ n in atTop, ∀ i,
      levyCoshPsi (PiOne α (volume : Measure E)) (l n • U i) < 1 := hl.eventually hlU
  have hFseq : ∀ᶠ q in atTop, Integrable (F (l q)) (Measure.pi
      (fun _ : Fin n => volume)) := hl.eventually hFint
  have hratio_int : ∀ᶠ n in atTop, Integrable (fun x =>
      (K (l n) x - K 1 x) / (l n - 1)) volume := by
    filter_upwards [hp] with n hn'
    have hsub := (integrable_piLamStoppedFourierDensity (volume : Measure E)
      hα hα2 hn').sub (integrable_piLamStoppedFourierDensity
        (volume : Measure E) hα hα2 one_pos)
    exact (hsub.const_mul (l n - 1)⁻¹).congr (ae_of_all _ fun x => by
      simp only [Pi.sub_apply, K]
      ring)
  have hmeasure : TendstoInMeasure volume (fun n x =>
      (K (l n) x - K 1 x) / (l n - 1)) atTop D := by
    apply tendstoInMeasure_of_integral_norm_sub_tendsto hratio_int (hRi.const_mul α)
    exact hbase.comp hl
  have hmass_seq : Tendsto (fun q => ∫ z, F (l q) z ∂(Measure.pi
      (fun _ : Fin n => volume))) atTop (𝓝 (∫ z, G z ∂(Measure.pi
      (fun _ : Fin n => volume)))) :=
    hmass'.comp hl
  change Tendsto (fun q => ∫ z, ‖F (l q) z - G z‖ ∂(Measure.pi
      (fun _ : Fin n => volume))) atTop (𝓝 0)
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, hms, hpoint⟩ := (hmeasure.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  let L : ℕ → ℝ := fun q => l (ns (ms q))
  have hp' := hms.tendsto_atTop.eventually (hns.eventually hp)
  have hn' := hms.tendsto_atTop.eventually (hns.eventually hn)
  have hlu' := hms.tendsto_atTop.eventually (hns.eventually hlu)
  have hFint' : ∀ᶠ q in atTop, Integrable (F (L q)) (Measure.pi
      (fun _ : Fin n => volume)) := by
    exact hms.tendsto_atTop.eventually (hns.eventually hFseq)
  have hFmeas : ∀ᶠ q in atTop, AEStronglyMeasurable (F (L q)) (Measure.pi
      (fun _ : Fin n => volume)) :=
    hFint'.mono fun _ h => h.aestronglyMeasurable
  have hF0 : ∀ᶠ q in atTop, ∀ᵐ z ∂(Measure.pi
      (fun _ : Fin n => volume)), 0 ≤ F (L q) z := by
    filter_upwards [hp', hn'] with q hln hln1
    have hc : ∀ᵐ z : Fin n → E ∂(Measure.pi
      (fun _ : Fin n => volume)), ∀ i,
        0 ≤ (K (L q) (z i) - K 1 (z i)) / (L q - 1) := by
      apply Filter.eventually_all.2
      intro i
      exact (Measure.tendsto_eval_ae_ae
        (μ := fun _ : Fin n => (volume : Measure E)) (i := i)).eventually
        (piLamStoppedFourierDensity_ratio_nonneg_ae
          (volume : Measure E) hα hα2 hball hln hln1)
    filter_upwards [hc] with z hz
    apply mul_nonneg _ (Real.exp_pos _).le
    rw [stableIndependentProductSlope_eq_sum]
    apply Finset.sum_nonneg
    intro j _hj
    apply Finset.prod_nonneg
    intro i _hi
    by_cases hij : i = j
    · subst i
      simp only [ite_true]
      exact hz j
    · by_cases hij' : i < j
      · simp only [hij, hij', ite_false, ite_true, K]
        exact piLamStoppedFourierDensity_nonneg (volume : Measure E) hα hα2 one_pos _
      · simp only [hij, hij', ite_false, K]
        exact piLamStoppedFourierDensity_nonneg (volume : Measure E) hα hα2 hln _
  have hL : Tendsto L atTop (𝓝 1) :=
    ((hl.mono_right nhdsWithin_le_nhds).comp hns).comp hms.tendsto_atTop
  have hpointAll : ∀ᵐ z : Fin n → E ∂(Measure.pi
      (fun _ : Fin n => volume)), ∀ i,
      Tendsto (fun q => (K (L q) (z i) - K 1 (z i)) / (L q - 1)) atTop (𝓝 (D (z i))) := by
    apply Filter.eventually_all.2
    intro i
    exact (Measure.tendsto_eval_ae_ae
      (μ := fun _ : Fin n => (volume : Measure E)) (i := i)).eventually hpoint
  have hpointW : ∀ᵐ z ∂(Measure.pi
      (fun _ : Fin n => volume)), Tendsto (fun q => F (L q) z) atTop (𝓝 (G z)) := by
    filter_upwards [hpointAll] with z hz
    have hKlim (i : Fin n) : Tendsto (fun q => K (L q) (z i)) atTop (𝓝 (K 1 (z i))) := by
      have heq : ∀ᶠ q in atTop, K 1 (z i) + (L q - 1) *
          ((K (L q) (z i) - K 1 (z i)) / (L q - 1)) = K (L q) (z i) := by
        filter_upwards [hn'] with q hn1
        have hn0 : L q - 1 ≠ 0 := sub_ne_zero.mpr hn1
        field_simp [hn0]
        ring
      have ht := (tendsto_const_nhds (x := K 1 (z i))).add ((hL.sub_const 1).mul (hz i))
      have ht' : Tendsto (fun q => K 1 (z i) + (L q - 1) *
          ((K (L q) (z i) - K 1 (z i)) / (L q - 1))) atTop (𝓝 (K 1 (z i))) := by
        simpa using ht
      exact ht'.congr' heq
    have hprod (j : Fin n) : Tendsto (fun q => ∏ i : Fin n,
        (if i = j then (K (L q) (z i) - K 1 (z i)) / (L q - 1)
          else if i < j then K 1 (z i) else K (L q) (z i))) atTop
        (𝓝 (∏ i : Fin n, if i = j then D (z i) else K 1 (z i))) := by
      apply tendsto_finsetProd Finset.univ
      intro i _hi
      by_cases hij : i = j
      · simpa [hij] using hz i
      · by_cases hij' : i < j
        · simp [hij, hij']
        · simpa [hij, hij'] using hKlim i
    have hsum := tendsto_finsetSum Finset.univ (fun j _ => hprod j)
    have hfun : Tendsto (fun q => stableIndependentProductSlope K (L q) z) atTop
        (𝓝 (stableIndependentProductDerivative (K 1) D z)) := by
      simp_rw [stableIndependentProductSlope_eq_sum]
      rw [stableIndependentProductDerivative_eq_sum_prod_ite]
      exact hsum
    exact hfun.mul_const (W z)
  have hmassW := (hmass_seq.comp hns).comp hms.tendsto_atTop
  exact tendsto_integral_norm_sub_of_nonneg_of_integral_tendsto
    hFmeas hFint' hGi hF0 hG0 hpointW hmassW

end PercLib.CriticalLRP.LevyAnalysis


namespace PercLib.CriticalLRP.LevyAnalysis

open MeasureTheory Set Filter ProbabilityTheory
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The product-space direction whose exponential separates a finite set of
inner-product atoms into positive signs on `t` and negative signs off `t`. -/
noncomputable def stableSignDirection {n : ℕ} {τ : Type*} [DecidableEq τ]
    (s : Finset τ) (v : τ → Fin n) (u : τ → E) (t : Finset τ) (i : Fin n) : E :=
  (∑ q ∈ t with v q = i, u q) - (∑ q ∈ s \ t with v q = i, u q)

/-- Sign-separated exponentials are exactly the product-space exponential in
`stableSignDirection`. -/
lemma stableSignDirection_exp {n : ℕ} {τ : Type*} [DecidableEq τ]
    (s : Finset τ) (v : τ → Fin n) (u : τ → E) (t : Finset τ)
    (δ : ℝ) (z : Fin n → E) :
    (∏ q ∈ t, Real.exp (δ * inner ℝ (u q) (z (v q)))) *
        (∏ q ∈ s \ t, Real.exp (-δ * inner ℝ (u q) (z (v q)))) =
      Real.exp (∑ i, inner ℝ (z i) (δ • stableSignDirection s v u t i)) := by
  classical
  rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
  congr 1
  simp only [stableSignDirection, inner_sum, inner_sub_right, real_inner_smul_right,
    real_inner_comm]
  have hfilter (T : Finset τ) (i : Fin n) :
      (∑ q ∈ T with v q = i, inner ℝ (u q) (z i)) =
        ∑ q ∈ T with v q = i, inner ℝ (u q) (z (v q)) := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [← (Finset.mem_filter.mp hq).2]
  simp_rw [hfilter]
  rw [← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_fiberwise t v (fun q => inner ℝ (u q) (z (v q))),
    ← Finset.sum_fiberwise (s \ t) v (fun q => inner ℝ (u q) (z (v q)))]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- A product of nonnegative real factors respects a pointwise majorant. -/
lemma stable_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (h a (Finset.mem_insert_self a s))
        (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
          (fun b hb => h b (Finset.mem_insert_of_mem hb)))
        (Finset.prod_nonneg fun b hb => hf b (Finset.mem_insert_of_mem hb))
        (le_trans (hf a (Finset.mem_insert_self a s))
          (h a (Finset.mem_insert_self a s)))

end PercLib.CriticalLRP.LevyAnalysis


namespace PercLib.CriticalLRP.LevyAnalysis

open MeasureTheory Metric Set Filter ProbabilityTheory
open PercLib.CriticalLRP.TreeRecurrence
open scoped Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Weighted integrability of the original finite-product difference quotient. -/
theorem integrable_stableIndependentProductSlope_mul_exp
    {n : ℕ} {α : ℝ} (hα : 0 < α) (hα2 : α < 2) {l : ℝ} (hl : 0 < l)
    (U : Fin n → E)
    (hU : ∀ i, levyCoshPsi (PiOne α (volume : Measure E)) (U i) < 1)
    (hlU : ∀ i, levyCoshPsi (PiOne α (volume : Measure E)) (l • U i) < 1) :
    let K : ℝ → E → ℝ := fun t => piLamStoppedFourierDensity (volume : Measure E) hα hα2 t
    Integrable (fun z : Fin n → E => stableIndependentProductSlope K l z *
      Real.exp (∑ i, inner ℝ (z i) (U i)))
      (Measure.pi fun _ : Fin n => volume) := by
  classical
  dsimp only
  let K : ℝ → E → ℝ := fun t => piLamStoppedFourierDensity (volume : Measure E) hα hα2 t
  let e : Fin n → E → ℝ := fun i x => Real.exp (inner ℝ x (U i))
  let W : (Fin n → E) → ℝ := fun z => Real.exp (∑ i, inner ℝ (z i) (U i))
  have hW (z : Fin n → E) : W z = ∏ i, e i (z i) := by
    dsimp [W, e]
    exact Real.exp_sum Finset.univ (fun i => inner ℝ (z i) (U i))
  have hw (i : Fin n) (t : ℝ) (ht : 0 < t)
      (htU : levyCoshPsi (PiOne α (volume : Measure E)) (t • U i) < 1) :
      Integrable (fun x => K t x * e i x) volume := by
    simpa only [K, e] using integrable_exp_mul_stoppedFourierDensity_smul
      (volume : Measure E) hα hα2 ht htU
  have hAl : Integrable (fun z : Fin n → E => ∏ i, K l (z i) * e i (z i))
      (Measure.pi fun _ : Fin n => volume) := by
    exact Integrable.fintype_prod (fun i => hw i l hl (hlU i))
  have hA1 : Integrable (fun z : Fin n → E => ∏ i, K 1 (z i) * e i (z i))
      (Measure.pi fun _ : Fin n => volume) := by
    apply Integrable.fintype_prod
      (μ := fun _ : Fin n => (volume : Measure E))
      (f := fun i x => K 1 x * e i x)
    intro i
    exact hw i 1 one_pos (by simpa using hU i)
  have hraw (z : Fin n → E) : stableIndependentProductSlope K l z * W z =
      ((∏ i, K l (z i) * e i (z i)) - (∏ i, K 1 (z i) * e i (z i))) / (l - 1) := by
    unfold stableIndependentProductSlope
    rw [hW]
    simp_rw [Finset.prod_mul_distrib]
    ring
  change Integrable (fun z => stableIndependentProductSlope K l z * W z)
    (Measure.pi fun _ : Fin n => volume)
  exact ((hAl.sub hA1).mul_const (l - 1)⁻¹).congr (ae_of_all _ fun z => by
    change ((∏ i, K l (z i) * e i (z i)) - (∏ i, K 1 (z i) * e i (z i))) *
      (l - 1)⁻¹ = stableIndependentProductSlope K l z * W z
    rw [hraw]
    ring)

end PercLib.CriticalLRP.LevyAnalysis


namespace PercLib.CriticalLRP.LevyAnalysis

open MeasureTheory Metric Set Filter ProbabilityTheory
open PercLib.CriticalLRP.TreeRecurrence
open scoped Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Weighted integrability of the full replacement sum for an independent
finite product. -/
theorem integrable_stableIndependentProductDerivative_mul_exp
    {n : ℕ} {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (U : Fin n → E) (hU : ∀ i, levyCoshPsi (PiOne α (volume : Measure E)) (U i) < 1) :
    let K : ℝ → E → ℝ := fun t => piLamStoppedFourierDensity (volume : Measure E) hα hα2 t
    let R : E → ℝ := fun x => conv volume (conv volume (K 1) unitBallIndicator) (K 1) x
    Integrable (fun z : Fin n → E =>
      stableIndependentProductDerivative (K 1) (fun x => α * R x) z *
        Real.exp (∑ i, inner ℝ (z i) (U i)))
      (Measure.pi fun _ : Fin n => volume) := by
  classical
  dsimp only
  let K : ℝ → E → ℝ := fun t => piLamStoppedFourierDensity (volume : Measure E) hα hα2 t
  let R : E → ℝ := fun x => conv volume (conv volume (K 1) unitBallIndicator) (K 1) x
  let D : E → ℝ := fun x => α * R x
  let e : Fin n → E → ℝ := fun i x => Real.exp (inner ℝ x (U i))
  let W : (Fin n → E) → ℝ := fun z => Real.exp (∑ i, inner ℝ (z i) (U i))
  have hW (z : Fin n → E) : W z = ∏ i, e i (z i) := by
    dsimp [W, e]
    exact Real.exp_sum Finset.univ (fun i => inner ℝ (z i) (U i))
  have hK1w (i : Fin n) : Integrable (fun x => K 1 x * e i x) volume := by
    simpa only [K, e] using integrable_exp_mul_stoppedFourierDensity_smul
      (volume : Measure E) hα hα2 one_pos (by simpa using hU i)
  have hDw (i : Fin n) : Integrable (fun x => D x * e i x) volume := by
    have h := integrable_conv_unitBall_conv_mul_exp (K 1) (U i) (hK1w i)
    exact (h.const_mul α).congr (ae_of_all _ fun x => by
      dsimp only [D, R]
      ring)
  have hweighted (j : Fin n) (z : Fin n → E) :
      (∏ i, if i = j then D (z i) else K 1 (z i)) * W z =
        ∏ i, if i = j then D (z i) * e i (z i) else K 1 (z i) * e i (z i) := by
    rw [hW]
    calc
      (∏ i, if i = j then D (z i) else K 1 (z i)) * (∏ i, e i (z i)) =
          ∏ i, (if i = j then D (z i) else K 1 (z i)) * e i (z i) :=
        Finset.prod_mul_distrib.symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro i _hi
        by_cases hij : i = j <;> simp [hij]
  change Integrable (fun z => stableIndependentProductDerivative (K 1) D z * W z)
    (Measure.pi fun _ : Fin n => volume)
  simp_rw [stableIndependentProductDerivative_eq_sum_prod_ite, Finset.sum_mul]
  apply integrable_finsetSum Finset.univ
  intro j _hj
  have hprod : Integrable (fun z : Fin n → E =>
      ∏ i, if i = j then D (z i) * e i (z i) else K 1 (z i) * e i (z i))
      (Measure.pi fun _ : Fin n => volume) := by
    apply Integrable.fintype_prod
      (μ := fun _ : Fin n => (volume : Measure E))
      (f := fun i x => if i = j then D x * e i x else K 1 x * e i x)
    intro i
    by_cases hij : i = j
    · subst i
      simpa using hDw j
    · simpa [hij] using hK1w i
  exact hprod.congr (ae_of_all _ fun z => (hweighted j z).symm)

end PercLib.CriticalLRP.LevyAnalysis


namespace PercLib.CriticalLRP.LevyAnalysis

open MeasureTheory Metric Set Filter ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- One positive scale puts every sign-separated direction in the genuine
stable MGF domain. -/
lemma exists_stableSignDirections_mgf {n : ℕ} {τ : Type*} [DecidableEq τ]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (s : Finset τ) (v : τ → Fin n) (u : τ → E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ s.powerset, ∀ i,
      levyCoshPsi (PiOne α (volume : Measure E))
        (δ • stableSignDirection s v u t i) < 1 := by
  classical
  let C : E → ℝ := fun w => levyCoshPsi (PiOne α (volume : Measure E)) w
  have hsmall : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ t ∈ s.powerset, ∀ i,
      C (δ • stableSignDirection s v u t i) < 1 := by
    rw [Finset.eventually_all]
    intro t _ht
    apply Filter.eventually_all.2
    intro i
    have hcont : ContinuousAt (fun δ : ℝ => C (δ • stableSignDirection s v u t i)) 0 := by
      exact (continuous_levyCoshPsi_PiOne (volume : Measure E) hα hα2).continuousAt.comp
        (by fun_prop)
    exact hcont.eventually (isOpen_Iio.mem_nhds (by
      simp only [zero_smul, C, levyCoshPsi_zero]
      norm_num))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hsmall
  refine ⟨ε / 2, half_pos hε, fun t ht i => (hball ?_) t ht i⟩
  rw [mem_ball_zero_iff, Real.norm_of_nonneg (half_pos hε).le]
  linarith

end PercLib.CriticalLRP.LevyAnalysis


namespace PercLib.CriticalLRP.LevyAnalysis

open MeasureTheory Metric Set Filter ProbabilityTheory
open PercLib.CriticalLRP.TreeRecurrence
open scoped Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Actual mixed inner-product monomial differentiation of finite products of
the canonical stable stopped kernel. -/
theorem tendsto_integral_norm_stableIndependentProduct_mul_monomial
    {n : ℕ} {τ : Type*} {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : (volume : Measure E) (Metric.closedBall (0 : E) 1) = 1)
    (s : Finset τ) (v : τ → Fin n) (u : τ → E) (a : τ → ℕ) :
    let K : ℝ → E → ℝ := fun l => piLamStoppedFourierDensity (volume : Measure E) hα hα2 l
    let R : E → ℝ := fun x => conv volume (conv volume (K 1) unitBallIndicator) (K 1) x
    Tendsto (fun l => ∫ z : Fin n → E,
      ‖(stableIndependentProductSlope K l z -
          stableIndependentProductDerivative (K 1) (fun x => α * R x) z) *
        (∏ q ∈ s, (inner ℝ (u q) (z (v q))) ^ (a q))‖
      ∂(Measure.pi fun _ : Fin n => volume)) (𝓝[≠] 1) (𝓝 0) := by
  classical
  dsimp only
  obtain ⟨δ, hδ, hsmall⟩ := exists_stableSignDirections_mgf hα hα2 s v u
  let K : ℝ → E → ℝ := fun l => piLamStoppedFourierDensity (volume : Measure E) hα hα2 l
  let R : E → ℝ := fun x => conv volume (conv volume (K 1) unitBallIndicator) (K 1) x
  let D : E → ℝ := fun x => α * R x
  let P : (Fin n → E) → ℝ := fun z => ∏ q ∈ s, (inner ℝ (u q) (z (v q))) ^ (a q)
  let H : ℝ → (Fin n → E) → ℝ := fun l z =>
    stableIndependentProductSlope K l z - stableIndependentProductDerivative (K 1) D z
  let V : Finset τ → Fin n → E := fun t i => δ • stableSignDirection s v u t i
  let W : Finset τ → (Fin n → E) → ℝ := fun t z => Real.exp (∑ i, inner ℝ (z i) (V t i))
  let C : τ → ℝ := fun q => ((a q : ℝ) / δ) ^ (a q : ℝ)
  let Q : ℝ := ∏ q ∈ s, C q
  let A : ℝ → ℝ := fun l => ∑ t ∈ s.powerset, Q *
    ∫ z, ‖H l z * W t z‖ ∂(Measure.pi fun _ : Fin n => volume)
  change Tendsto (fun l => ∫ z, ‖H l z * P z‖ ∂(Measure.pi fun _ : Fin n => volume))
    (𝓝[≠] 1) (𝓝 0)
  have hC (q : τ) : 0 ≤ C q := by
    exact Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hδ.le) _
  have hQ : 0 ≤ Q := Finset.prod_nonneg fun q _ => hC q
  have hexp (t : Finset τ) (ht : t ∈ s.powerset) :
      Tendsto (fun l => ∫ z, ‖H l z * W t z‖ ∂(Measure.pi fun _ : Fin n => volume))
        (𝓝[≠] 1) (𝓝 0) := by
    have h := tendsto_integral_norm_stableIndependentProduct_mul_exp
      hα hα2 hball (V t) (hsmall t ht)
    apply h.congr'
    filter_upwards with l
    apply integral_congr_ae
    filter_upwards with z
    congr 1
    dsimp only [H, W]
    ring
  have hA : Tendsto A (𝓝[≠] 1) (𝓝 0) := by
    have hsum := tendsto_finsetSum s.powerset (fun t ht => (hexp t ht).const_mul Q)
    simpa only [A, mul_zero, Finset.sum_const_zero] using hsum
  have hpos : ∀ᶠ l in 𝓝[≠] (1 : ℝ), 0 < l :=
    nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  have hlV (t : Finset τ) (ht : t ∈ s.powerset) : ∀ᶠ l in 𝓝[≠] (1 : ℝ), ∀ i,
      levyCoshPsi (PiOne α (volume : Measure E)) (l • V t i) < 1 := by
    apply Filter.eventually_all.2
    intro i
    exact nhdsWithin_le_nhds
      (eventually_levyCoshPsi_smul_lt_one (volume : Measure E) hα hα2 (hsmall t ht i))
  have hexpInt (l : ℝ) (hl : 0 < l) (t : Finset τ) (ht : t ∈ s.powerset)
      (hlVt : ∀ i, levyCoshPsi (PiOne α (volume : Measure E)) (l • V t i) < 1) :
      Integrable (fun z => ‖H l z * W t z‖) (Measure.pi fun _ : Fin n => volume) := by
    have h1 := integrable_stableIndependentProductSlope_mul_exp hα hα2 hl (V t)
      (hsmall t ht) hlVt
    have h2 := integrable_stableIndependentProductDerivative_mul_exp hα hα2 (V t)
      (hsmall t ht)
    exact (h1.sub h2).norm.congr (ae_of_all _ fun z => by
      dsimp only [H, W]
      simp only [Pi.sub_apply, K, R, D]
      congr 1
      ring)
  have hmainMeas (l : ℝ) (hl : 0 < l) :
      AEStronglyMeasurable (fun z => H l z * P z) (Measure.pi fun _ : Fin n => volume) := by
    have hKl : Measurable (K l) := by
      exact measurable_piLamStoppedFourierDensity (volume : Measure E) hα hα2 hl
    have hK1 : Measurable (K 1) := by
      exact measurable_piLamStoppedFourierDensity (volume : Measure E) hα hα2 one_pos
    have hDm : Measurable D := by
      apply Measurable.const_mul
      apply measurable_conv
      · apply measurable_conv
        · exact hK1
        · unfold unitBallIndicator
          exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
            measurable_const measurable_const
      · exact hK1
    have hprodK (t : ℝ) (htm : Measurable (K t)) :
        Measurable (fun z : Fin n → E => ∏ i, K t (z i)) := by
      apply Finset.measurable_prod
      intro i _hi
      exact htm.comp (measurable_pi_apply i)
    have hslope : Measurable (fun z : Fin n → E => stableIndependentProductSlope K l z) := by
      unfold stableIndependentProductSlope
      exact ((hprodK l hKl).sub (hprodK 1 hK1)).div_const (l - 1)
    have hderiv : Measurable (fun z : Fin n → E =>
        stableIndependentProductDerivative (K 1) D z) := by
      unfold stableIndependentProductDerivative
      apply Finset.measurable_sum
      intro j _hj
      apply Measurable.mul
      · exact hDm.comp (measurable_pi_apply j)
      · apply Finset.measurable_prod
        intro i _hi
        exact hK1.comp (measurable_pi_apply i)
    apply Measurable.aestronglyMeasurable
    apply Measurable.mul
    · exact hslope.sub hderiv
    · dsimp only [P]
      fun_prop
  have hatom (q : τ) (z : Fin n → E) :
      ‖(inner ℝ (u q) (z (v q))) ^ (a q)‖ ≤ C q *
        (Real.exp (δ * inner ℝ (u q) (z (v q))) +
          Real.exp (-δ * inner ℝ (u q) (z (v q)))) := by
    have h := ProbabilityTheory.rpow_abs_le_mul_max_exp_of_pos
      (inner ℝ (u q) (z (v q))) (p := (a q : ℝ)) (t := δ) (by positivity) hδ
    rw [Real.rpow_natCast, Real.rpow_natCast] at h
    calc
      ‖(inner ℝ (u q) (z (v q))) ^ (a q)‖ =
          |inner ℝ (u q) (z (v q))| ^ (a q) := by
        rw [norm_pow, Real.norm_eq_abs]
      _ ≤ C q * max (Real.exp (δ * inner ℝ (u q) (z (v q))))
          (Real.exp (-δ * inner ℝ (u q) (z (v q)))) := by
        simpa only [C, Real.rpow_natCast] using h
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (hC q)
        exact max_le (le_add_of_nonneg_right (Real.exp_pos _).le)
          (le_add_of_nonneg_left (Real.exp_pos _).le)
  have hPbound (z : Fin n → E) : ‖P z‖ ≤ Q * ∑ t ∈ s.powerset, W t z := by
    calc
      ‖P z‖ = ∏ q ∈ s, ‖(inner ℝ (u q) (z (v q))) ^ (a q)‖ := by
        dsimp only [P]
        exact norm_prod s (fun q => (inner ℝ (u q) (z (v q))) ^ (a q))
      _ ≤ ∏ q ∈ s, C q * (Real.exp (δ * inner ℝ (u q) (z (v q))) +
          Real.exp (-δ * inner ℝ (u q) (z (v q)))) := by
        exact stable_prod_le_prod_of_nonneg s (fun q _ => norm_nonneg _) (fun q _ => hatom q z)
      _ = Q * ∏ q ∈ s, (Real.exp (δ * inner ℝ (u q) (z (v q))) +
          Real.exp (-δ * inner ℝ (u q) (z (v q)))) := by
        dsimp only [Q]
        rw [Finset.prod_mul_distrib]
      _ = Q * ∑ t ∈ s.powerset, W t z := by
        rw [Finset.prod_add]
        congr 1
        apply Finset.sum_congr rfl
        intro t ht
        dsimp only [W, V]
        exact stableSignDirection_exp s v u t δ z
  have hpoint (l : ℝ) (z : Fin n → E) :
      ‖H l z * P z‖ ≤ ∑ t ∈ s.powerset, Q * ‖H l z * W t z‖ := by
    calc
      ‖H l z * P z‖ = ‖H l z‖ * ‖P z‖ := norm_mul _ _
      _ ≤ ‖H l z‖ * (Q * ∑ t ∈ s.powerset, W t z) := by
        apply mul_le_mul_of_nonneg_left (hPbound z) (norm_nonneg _)
      _ = Q * ∑ t ∈ s.powerset, ‖H l z‖ * W t z := by
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _ht
        ring
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _ht
        congr 1
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hcompare (l : ℝ) (hl : 0 < l)
      (hlAll : ∀ t ∈ s.powerset, ∀ i,
        levyCoshPsi (PiOne α (volume : Measure E)) (l • V t i) < 1) :
      (∫ z, ‖H l z * P z‖ ∂(Measure.pi fun _ : Fin n => volume)) ≤ A l := by
    have hmajorInt : Integrable (fun z => ∑ t ∈ s.powerset, Q * ‖H l z * W t z‖)
        (Measure.pi fun _ : Fin n => volume) := by
      apply integrable_finsetSum
      intro t ht
      exact (hexpInt l hl t ht (hlAll t ht)).const_mul Q
    have hmainInt : Integrable (fun z => ‖H l z * P z‖)
        (Measure.pi fun _ : Fin n => volume) := by
      apply hmajorInt.mono' (hmainMeas l hl).norm
      filter_upwards with z
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hpoint l z
    have hle : (∫ z, ‖H l z * P z‖ ∂(Measure.pi fun _ : Fin n => volume)) ≤
        ∫ z, ∑ t ∈ s.powerset, Q * ‖H l z * W t z‖
          ∂(Measure.pi fun _ : Fin n => volume) :=
      integral_mono hmainInt hmajorInt (hpoint l)
    calc
      (∫ z, ‖H l z * P z‖ ∂(Measure.pi fun _ : Fin n => volume)) ≤
          ∫ z, ∑ t ∈ s.powerset, Q * ‖H l z * W t z‖
            ∂(Measure.pi fun _ : Fin n => volume) := hle
      _ = A l := by
        dsimp only [A]
        rw [MeasureTheory.integral_finsetSum (μ := Measure.pi fun _ : Fin n => volume)
          s.powerset (fun t ht => (hexpInt l hl t ht (hlAll t ht)).const_mul Q)]
        apply Finset.sum_congr rfl
        intro t _ht
        rw [MeasureTheory.integral_const_mul]
  have hlAllEvent : ∀ᶠ l in 𝓝[≠] (1 : ℝ), ∀ t ∈ s.powerset, ∀ i,
      levyCoshPsi (PiOne α (volume : Measure E)) (l • V t i) < 1 := by
    rw [Finset.eventually_all]
    intro t ht
    exact hlV t ht
  apply squeeze_zero' (Eventually.of_forall fun l => integral_nonneg fun z => norm_nonneg _)
    _ hA
  filter_upwards [hpos, hlAllEvent] with l hl hlAll
  exact hcompare l hl hlAll

end PercLib.CriticalLRP.LevyAnalysis


namespace PercLib.CriticalLRP.LevyAnalysis

open MeasureTheory Set Filter
open PercLib.CriticalLRP.TreeRecurrence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Reindex the independent-product derivative as the literal ordered-edge
replacement sum on an arbitrary tree. -/
lemma stableIndependentProductDerivative_comp_incidence
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree) (K D : E → ℝ)
    (z : Fin k → E) :
    stableIndependentProductDerivative K D z =
      ∑ q ∈ orderedEdges G,
        D (rootExtend ((incidenceLinearEquiv hG.connected
            (orderedEdgesFinEquiv hG)).symm z) q.1 -
          rootExtend ((incidenceLinearEquiv hG.connected
            (orderedEdgesFinEquiv hG)).symm z) q.2) *
        ∏ q' ∈ (orderedEdges G).erase q,
          K (rootExtend ((incidenceLinearEquiv hG.connected
              (orderedEdgesFinEquiv hG)).symm z) q'.1 -
            rootExtend ((incidenceLinearEquiv hG.connected
              (orderedEdgesFinEquiv hG)).symm z) q'.2) := by
  classical
  let e := orderedEdgesFinEquiv hG
  let J : (Fin k → E) ≃ₗ[ℝ] (Fin k → E) := incidenceLinearEquiv hG.connected e
  have hroot (i : Fin k) :
      rootExtend (J.symm z) (e i).1.1 - rootExtend (J.symm z) (e i).1.2 = z i := by
    calc
      _ = J (J.symm z) i := (incidenceLinearEquiv_apply hG.connected e (J.symm z) i).symm
      _ = z i := congrFun (J.apply_symm_apply z) i
  have hterm (j : Fin k) :
      D (z j) * (∏ i ∈ Finset.univ.erase j, K (z i)) =
        D (rootExtend (J.symm z) (e j).1.1 - rootExtend (J.symm z) (e j).1.2) *
          ∏ q ∈ (orderedEdges G).erase (e j).1,
            K (rootExtend (J.symm z) q.1 - rootExtend (J.symm z) q.2) := by
    rw [hroot j]
    congr 1
    apply Finset.prod_bij (fun i _ => (e i).1)
    · intro i hi
      apply Finset.mem_erase.mpr
      refine ⟨?_, (e i).2⟩
      intro heq
      have hij : i = j := e.injective (Subtype.ext heq)
      exact (Finset.mem_erase.mp hi).1 hij
    · intro i₁ hi₁ i₂ hi₂ heq
      exact e.injective (Subtype.ext heq)
    · intro q hq
      let i : Fin k := e.symm ⟨q, (Finset.mem_erase.mp hq).2⟩
      have hei : e i = ⟨q, (Finset.mem_erase.mp hq).2⟩ := e.apply_symm_apply _
      refine ⟨i, ?_, congrArg Subtype.val hei⟩
      apply Finset.mem_erase.mpr
      refine ⟨?_, Finset.mem_univ i⟩
      intro hij
      apply (Finset.mem_erase.mp hq).1
      calc
        q = (e i).1 := (congrArg Subtype.val hei).symm
        _ = (e j).1 := congrArg (fun r : Fin k => (e r).1) hij
    · intro i _hi
      rw [hroot i]
  unfold stableIndependentProductDerivative
  change (∑ j, D (z j) * ∏ i ∈ Finset.univ.erase j, K (z i)) = _
  calc
    (∑ j, D (z j) * ∏ i ∈ Finset.univ.erase j, K (z i)) =
        ∑ j, (fun q : {q // q ∈ orderedEdges G} =>
          D (rootExtend (J.symm z) q.1.1 - rootExtend (J.symm z) q.1.2) *
            ∏ q' ∈ (orderedEdges G).erase q.1,
              K (rootExtend (J.symm z) q'.1 - rootExtend (J.symm z) q'.2)) (e j) := by
      apply Finset.sum_congr rfl
      intro j _hj
      exact hterm j
    _ = ∑ q : {q // q ∈ orderedEdges G},
        D (rootExtend (J.symm z) q.1.1 - rootExtend (J.symm z) q.1.2) *
          ∏ q' ∈ (orderedEdges G).erase q.1,
            K (rootExtend (J.symm z) q'.1 - rootExtend (J.symm z) q'.2) :=
      e.sum_comp (fun q : {q // q ∈ orderedEdges G} =>
        D (rootExtend (J.symm z) q.1.1 - rootExtend (J.symm z) q.1.2) *
          ∏ q' ∈ (orderedEdges G).erase q.1,
            K (rootExtend (J.symm z) q'.1 - rootExtend (J.symm z) q'.2))
    _ = _ := by
      rw [← Finset.attach_eq_univ]
      exact Finset.sum_attach (orderedEdges G)
        (fun q => D (rootExtend (J.symm z) q.1 - rootExtend (J.symm z) q.2) *
          ∏ q' ∈ (orderedEdges G).erase q,
            K (rootExtend (J.symm z) q'.1 - rootExtend (J.symm z) q'.2))

end PercLib.CriticalLRP.LevyAnalysis


namespace PercLib.CriticalLRP.LevyAnalysis

open MeasureTheory Set Filter ProbabilityTheory
open PercLib.CriticalLRP.TreeRecurrence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Full kernel products interchange with the tree incidence equivalence. -/
lemma stable_tree_kernelProduct_comp_incidence
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    (K : E → ℝ) (z : Fin k → E) :
    (∏ j : Fin k, K (z j)) =
      ∏ q ∈ orderedEdges G,
        K (rootExtend ((incidenceLinearEquiv hG.connected
            (orderedEdgesFinEquiv hG)).symm z) q.1 -
          rootExtend ((incidenceLinearEquiv hG.connected
            (orderedEdgesFinEquiv hG)).symm z) q.2) := by
  classical
  let e := orderedEdgesFinEquiv hG
  let J : (Fin k → E) ≃ₗ[ℝ] (Fin k → E) := incidenceLinearEquiv hG.connected e
  have hroot (i : Fin k) :
      rootExtend (J.symm z) (e i).1.1 - rootExtend (J.symm z) (e i).1.2 = z i := by
    calc
      _ = J (J.symm z) i := (incidenceLinearEquiv_apply hG.connected e (J.symm z) i).symm
      _ = z i := congrFun (J.apply_symm_apply z) i
  apply Finset.prod_bij (fun j _ => (e j).1)
  · intro j _hj
    exact (e j).2
  · intro j₁ _hj₁ j₂ _hj₂ heq
    exact e.injective (Subtype.ext heq)
  · intro q hq
    let j : Fin k := e.symm ⟨q, hq⟩
    refine ⟨j, Finset.mem_univ j, ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨q, hq⟩)
  · intro j _hj
    rw [hroot j]

/-- A grouped vertex monomial product regroups into one product over atoms. -/
lemma stable_prod_vertexMonomial {k : ℕ} {τ : Type*}
    (s : Finset τ) (v : τ → Fin k) (u : τ → E) (a : τ → ℕ) (x : Fin k → E) :
    (∏ i, vertexMonomial s v u a i (x i)) =
      ∏ q ∈ s, (inner ℝ (u q) (x (v q))) ^ (a q) := by
  classical
  unfold vertexMonomial
  calc
    (∏ i, ∏ q ∈ s with v q = i, (inner ℝ (u q) (x i)) ^ (a q)) =
        ∏ i, ∏ q ∈ s with v q = i, (inner ℝ (u q) (x (v q))) ^ (a q) := by
      apply Finset.prod_congr rfl
      intro i _hi
      apply Finset.prod_congr rfl
      intro q hq
      rw [(Finset.mem_filter.mp hq).2]
    _ = _ := Finset.prod_fiberwise s v
      (fun q => inner ℝ (u q) (x (v q)) ^ (a q))

end PercLib.CriticalLRP.LevyAnalysis


namespace PercLib.CriticalLRP.LevyAnalysis

open MeasureTheory Set Filter

/-- Differentiation under an integral from the genuine spatial `L¹` difference
quotient limit. -/
lemma hasDerivAt_integral_of_l1_slope
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F : ℝ → X → ℝ) (G : X → ℝ)
    (hF : ∀ᶠ l in 𝓝[≠] (1 : ℝ), Integrable (F l) μ)
    (hF1 : Integrable (F 1) μ) (hG : Integrable G μ)
    (hlim : Tendsto (fun l => ∫ x, ‖(F l x - F 1 x) / (l - 1) - G x‖ ∂μ)
      (𝓝[≠] 1) (𝓝 0)) :
    HasDerivAt (fun l => ∫ x, F l x ∂μ) (∫ x, G x ∂μ) 1 := by
  let A : ℝ → ℝ := fun l => ∫ x, F l x ∂μ
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hslope : ∀ᶠ l in 𝓝[≠] (1 : ℝ), slope A 1 l =
      ∫ x, (F l x - F 1 x) / (l - 1) ∂μ := by
    filter_upwards [hF] with l hl
    dsimp only [A]
    rw [slope_def_field, div_eq_mul_inv, ← MeasureTheory.integral_sub hl hF1,
      ← MeasureTheory.integral_mul_const]
    apply integral_congr_ae
    filter_upwards with x
    ring
  apply squeeze_zero' (Eventually.of_forall fun l => norm_nonneg _)
    _ hlim
  filter_upwards [hslope, hF] with l hls hl
  have hli : Integrable (fun x => (F l x - F 1 x) / (l - 1)) μ := by
    exact (hl.sub hF1).const_mul (l - 1)⁻¹ |>.congr (ae_of_all _ fun x => by
      simp only [Pi.sub_apply]
      ring)
  rw [hls, ← MeasureTheory.integral_sub hli hG]
  exact norm_integral_le_integral_norm _

end PercLib.CriticalLRP.LevyAnalysis


namespace PercLib.CriticalLRP.LevyAnalysis

open MeasureTheory Metric Set Filter ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Sign aggregation for arbitrary linear-function representatives on a product
(or any other real inner-product) carrier. -/
noncomputable def stableLinearSignDirection {τ : Type*} [DecidableEq τ]
    (s : Finset τ) (w : τ → X) (t : Finset τ) : X :=
  (∑ q ∈ t, w q) - (∑ q ∈ s \ t, w q)

lemma stableLinearSignDirection_exp {τ : Type*} [DecidableEq τ]
    (s : Finset τ) (w : τ → X) (t : Finset τ) (δ : ℝ) (z : X) :
    (∏ q ∈ t, Real.exp (δ * inner ℝ (w q) z)) *
        (∏ q ∈ s \ t, Real.exp (-δ * inner ℝ (w q) z)) =
      Real.exp (inner ℝ z (δ • stableLinearSignDirection s w t)) := by
  classical
  rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
  congr 1
  simp only [stableLinearSignDirection, inner_sum, inner_sub_right,
    real_inner_smul_right, real_inner_comm]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  simp_rw [mul_sub]
  ring

lemma stable_product_inner_coords {n : ℕ} (z U : Fin n → X) :
    (∑ i, inner ℝ (z i) (U i)) =
      inner ℝ (WithLp.toLp 2 z) (WithLp.toLp 2 U) := by
  rw [PiLp.inner_apply]

end PercLib.CriticalLRP.LevyAnalysis


namespace PercLib.CriticalLRP.LevyAnalysis

open MeasureTheory Metric Set Filter ProbabilityTheory
open PercLib.CriticalLRP.TreeRecurrence
open scoped Convolution RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- A common positive scale for all sign-aggregated linear-form directions. -/
lemma exists_stableLinearSignDirections_mgf {n : ℕ} {τ : Type*} [DecidableEq τ]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (s : Finset τ) (w : τ → PiLp 2 (fun _ : Fin n => E)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ s.powerset, ∀ i,
      levyCoshPsi (PiOne α (volume : Measure E))
        ((δ • stableLinearSignDirection s w t).ofLp i) < 1 := by
  classical
  let C : E → ℝ := fun x => levyCoshPsi (PiOne α (volume : Measure E)) x
  have hsmall : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ t ∈ s.powerset, ∀ i,
      C ((δ • stableLinearSignDirection s w t).ofLp i) < 1 := by
    rw [Finset.eventually_all]
    intro t _ht
    apply Filter.eventually_all.2
    intro i
    have hcont : ContinuousAt
        (fun δ : ℝ => C ((δ • stableLinearSignDirection s w t).ofLp i)) 0 := by
      exact (continuous_levyCoshPsi_PiOne (volume : Measure E) hα hα2).continuousAt.comp
        (by fun_prop)
    have hzero : levyCoshPsi (PiOne α (volume : Measure E)) (0 : E) < 1 := by
      rw [levyCoshPsi_zero]
      norm_num
    exact hcont.eventually (isOpen_Iio.mem_nhds (by simpa using hzero))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hsmall
  refine ⟨ε / 2, half_pos hε, fun t ht i => (hball ?_) t ht i⟩
  rw [mem_ball_zero_iff, Real.norm_of_nonneg (half_pos hε).le]
  linarith

/-- General continuous-linear-form monomials on finite products of the actual
stable stopped kernel. -/
theorem tendsto_integral_norm_stableIndependentProduct_mul_linearMonomial
    {n : ℕ} {τ : Type*} {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : (volume : Measure E) (Metric.closedBall (0 : E) 1) = 1)
    (s : Finset τ) (L : τ → StrongDual ℝ (PiLp 2 (fun _ : Fin n => E))) (a : τ → ℕ) :
    let K : ℝ → E → ℝ := fun l => piLamStoppedFourierDensity (volume : Measure E) hα hα2 l
    let R : E → ℝ := fun x => conv volume (conv volume (K 1) unitBallIndicator) (K 1) x
    Tendsto (fun l => ∫ z : Fin n → E,
      ‖(stableIndependentProductSlope K l z -
          stableIndependentProductDerivative (K 1) (fun x => α * R x) z) *
        (∏ q ∈ s, (L q (WithLp.toLp 2 z)) ^ (a q))‖
      ∂(Measure.pi fun _ : Fin n => volume)) (𝓝[≠] 1) (𝓝 0) := by
  classical
  dsimp only
  let w : τ → PiLp 2 (fun _ : Fin n => E) := fun q =>
    (InnerProductSpace.toDual ℝ _).symm (L q)
  have hL (q : τ) (z : Fin n → E) :
      L q (WithLp.toLp 2 z) = inner ℝ (w q) (WithLp.toLp 2 z) := by
    exact InnerProductSpace.toDual_symm_apply.symm
  obtain ⟨δ, hδ, hsmall⟩ := exists_stableLinearSignDirections_mgf hα hα2 s w
  let K : ℝ → E → ℝ := fun l => piLamStoppedFourierDensity (volume : Measure E) hα hα2 l
  let R : E → ℝ := fun x => conv volume (conv volume (K 1) unitBallIndicator) (K 1) x
  let D : E → ℝ := fun x => α * R x
  let P : (Fin n → E) → ℝ := fun z =>
    ∏ q ∈ s, (inner ℝ (w q) (WithLp.toLp 2 z)) ^ (a q)
  let H : ℝ → (Fin n → E) → ℝ := fun l z =>
    stableIndependentProductSlope K l z - stableIndependentProductDerivative (K 1) D z
  let V : Finset τ → Fin n → E := fun t i => (δ • stableLinearSignDirection s w t).ofLp i
  let W : Finset τ → (Fin n → E) → ℝ := fun t z => Real.exp (∑ i, inner ℝ (z i) (V t i))
  let C : τ → ℝ := fun q => ((a q : ℝ) / δ) ^ (a q : ℝ)
  let Q : ℝ := ∏ q ∈ s, C q
  let A : ℝ → ℝ := fun l => ∑ t ∈ s.powerset, Q *
    ∫ z, ‖H l z * W t z‖ ∂(Measure.pi fun _ : Fin n => volume)
  simp_rw [hL]
  change Tendsto (fun l => ∫ z, ‖H l z * P z‖ ∂(Measure.pi fun _ : Fin n => volume))
    (𝓝[≠] 1) (𝓝 0)
  have hC (q : τ) : 0 ≤ C q := Real.rpow_nonneg
    (div_nonneg (Nat.cast_nonneg _) hδ.le) _
  have hQ : 0 ≤ Q := Finset.prod_nonneg fun q _ => hC q
  have hexp (t : Finset τ) (ht : t ∈ s.powerset) :
      Tendsto (fun l => ∫ z, ‖H l z * W t z‖ ∂(Measure.pi fun _ : Fin n => volume))
        (𝓝[≠] 1) (𝓝 0) := by
    have h := tendsto_integral_norm_stableIndependentProduct_mul_exp
      hα hα2 hball (V t) (hsmall t ht)
    apply h.congr'
    filter_upwards with l
    apply integral_congr_ae
    filter_upwards with z
    congr 1
    dsimp only [H, W]
    ring
  have hA : Tendsto A (𝓝[≠] 1) (𝓝 0) := by
    have hsum := tendsto_finsetSum s.powerset (fun t ht => (hexp t ht).const_mul Q)
    simpa only [A, mul_zero, Finset.sum_const_zero] using hsum
  have hpos : ∀ᶠ l in 𝓝[≠] (1 : ℝ), 0 < l :=
    nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  have hlV (t : Finset τ) (ht : t ∈ s.powerset) : ∀ᶠ l in 𝓝[≠] (1 : ℝ), ∀ i,
      levyCoshPsi (PiOne α (volume : Measure E)) (l • V t i) < 1 := by
    apply Filter.eventually_all.2
    intro i
    exact nhdsWithin_le_nhds
      (eventually_levyCoshPsi_smul_lt_one (volume : Measure E) hα hα2 (hsmall t ht i))
  have hexpInt (l : ℝ) (hl : 0 < l) (t : Finset τ) (ht : t ∈ s.powerset)
      (hlVt : ∀ i, levyCoshPsi (PiOne α (volume : Measure E)) (l • V t i) < 1) :
      Integrable (fun z => ‖H l z * W t z‖) (Measure.pi fun _ : Fin n => volume) := by
    have h1 := integrable_stableIndependentProductSlope_mul_exp hα hα2 hl (V t)
      (hsmall t ht) hlVt
    have h2 := integrable_stableIndependentProductDerivative_mul_exp hα hα2 (V t)
      (hsmall t ht)
    exact (h1.sub h2).norm.congr (ae_of_all _ fun z => by
      dsimp only [H, W]
      simp only [Pi.sub_apply, K, R, D]
      congr 1
      ring)
  have hmainMeas (l : ℝ) (hl : 0 < l) :
      AEStronglyMeasurable (fun z => H l z * P z) (Measure.pi fun _ : Fin n => volume) := by
    have hKl : Measurable (K l) := measurable_piLamStoppedFourierDensity
      (volume : Measure E) hα hα2 hl
    have hK1 : Measurable (K 1) := measurable_piLamStoppedFourierDensity
      (volume : Measure E) hα hα2 one_pos
    have hDm : Measurable D := by
      apply Measurable.const_mul
      apply measurable_conv
      · apply measurable_conv
        · exact hK1
        · unfold unitBallIndicator
          exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
            measurable_const measurable_const
      · exact hK1
    have hprodK (t : ℝ) (htm : Measurable (K t)) :
        Measurable (fun z : Fin n → E => ∏ i, K t (z i)) := by
      apply Finset.measurable_prod
      intro i _hi
      exact htm.comp (measurable_pi_apply i)
    have hslope : Measurable (fun z : Fin n → E => stableIndependentProductSlope K l z) := by
      unfold stableIndependentProductSlope
      exact ((hprodK l hKl).sub (hprodK 1 hK1)).div_const (l - 1)
    have hderiv : Measurable (fun z : Fin n → E =>
        stableIndependentProductDerivative (K 1) D z) := by
      unfold stableIndependentProductDerivative
      apply Finset.measurable_sum
      intro j _hj
      apply Measurable.mul
      · exact hDm.comp (measurable_pi_apply j)
      · apply Finset.measurable_prod
        intro i _hi
        exact hK1.comp (measurable_pi_apply i)
    apply Measurable.aestronglyMeasurable
    apply Measurable.mul
    · exact hslope.sub hderiv
    · dsimp only [P]
      fun_prop
  have hatom (q : τ) (z : Fin n → E) :
      ‖(inner ℝ (w q) (WithLp.toLp 2 z)) ^ (a q)‖ ≤ C q *
        (Real.exp (δ * inner ℝ (w q) (WithLp.toLp 2 z)) +
          Real.exp (-δ * inner ℝ (w q) (WithLp.toLp 2 z))) := by
    have h := ProbabilityTheory.rpow_abs_le_mul_max_exp_of_pos
      (inner ℝ (w q) (WithLp.toLp 2 z)) (p := (a q : ℝ)) (t := δ) (by positivity) hδ
    rw [Real.rpow_natCast, Real.rpow_natCast] at h
    calc
      ‖(inner ℝ (w q) (WithLp.toLp 2 z)) ^ (a q)‖ =
          |inner ℝ (w q) (WithLp.toLp 2 z)| ^ (a q) := by
        rw [norm_pow, Real.norm_eq_abs]
      _ ≤ C q * max (Real.exp (δ * inner ℝ (w q) (WithLp.toLp 2 z)))
          (Real.exp (-δ * inner ℝ (w q) (WithLp.toLp 2 z))) := by
        simpa only [C, Real.rpow_natCast] using h
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (hC q)
        exact max_le (le_add_of_nonneg_right (Real.exp_pos _).le)
          (le_add_of_nonneg_left (Real.exp_pos _).le)
  have hPbound (z : Fin n → E) : ‖P z‖ ≤ Q * ∑ t ∈ s.powerset, W t z := by
    calc
      ‖P z‖ = ∏ q ∈ s, ‖(inner ℝ (w q) (WithLp.toLp 2 z)) ^ (a q)‖ := by
        dsimp only [P]
        exact norm_prod s (fun q => (inner ℝ (w q) (WithLp.toLp 2 z)) ^ (a q))
      _ ≤ ∏ q ∈ s, C q * (Real.exp (δ * inner ℝ (w q) (WithLp.toLp 2 z)) +
          Real.exp (-δ * inner ℝ (w q) (WithLp.toLp 2 z))) := by
        exact stable_prod_le_prod_of_nonneg s (fun q _ => norm_nonneg _) (fun q _ => hatom q z)
      _ = Q * ∏ q ∈ s, (Real.exp (δ * inner ℝ (w q) (WithLp.toLp 2 z)) +
          Real.exp (-δ * inner ℝ (w q) (WithLp.toLp 2 z))) := by
        dsimp only [Q]
        rw [Finset.prod_mul_distrib]
      _ = Q * ∑ t ∈ s.powerset, W t z := by
        rw [Finset.prod_add]
        congr 1
        apply Finset.sum_congr rfl
        intro t ht
        dsimp only [W, V]
        rw [stable_product_inner_coords]
        exact stableLinearSignDirection_exp s w t δ (WithLp.toLp 2 z)
  have hpoint (l : ℝ) (z : Fin n → E) :
      ‖H l z * P z‖ ≤ ∑ t ∈ s.powerset, Q * ‖H l z * W t z‖ := by
    calc
      ‖H l z * P z‖ = ‖H l z‖ * ‖P z‖ := norm_mul _ _
      _ ≤ ‖H l z‖ * (Q * ∑ t ∈ s.powerset, W t z) :=
        mul_le_mul_of_nonneg_left (hPbound z) (norm_nonneg _)
      _ = Q * ∑ t ∈ s.powerset, ‖H l z‖ * W t z := by
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _ht
        ring
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _ht
        congr 1
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hcompare (l : ℝ) (hl : 0 < l)
      (hlAll : ∀ t ∈ s.powerset, ∀ i,
        levyCoshPsi (PiOne α (volume : Measure E)) (l • V t i) < 1) :
      (∫ z, ‖H l z * P z‖ ∂(Measure.pi fun _ : Fin n => volume)) ≤ A l := by
    have hmajorInt : Integrable (fun z => ∑ t ∈ s.powerset, Q * ‖H l z * W t z‖)
        (Measure.pi fun _ : Fin n => volume) := by
      apply integrable_finsetSum
      intro t ht
      exact (hexpInt l hl t ht (hlAll t ht)).const_mul Q
    have hmainInt : Integrable (fun z => ‖H l z * P z‖)
        (Measure.pi fun _ : Fin n => volume) := by
      apply hmajorInt.mono' (hmainMeas l hl).norm
      filter_upwards with z
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hpoint l z
    have hle : (∫ z, ‖H l z * P z‖ ∂(Measure.pi fun _ : Fin n => volume)) ≤
        ∫ z, ∑ t ∈ s.powerset, Q * ‖H l z * W t z‖
          ∂(Measure.pi fun _ : Fin n => volume) :=
      integral_mono hmainInt hmajorInt (hpoint l)
    calc
      (∫ z, ‖H l z * P z‖ ∂(Measure.pi fun _ : Fin n => volume)) ≤
          ∫ z, ∑ t ∈ s.powerset, Q * ‖H l z * W t z‖
            ∂(Measure.pi fun _ : Fin n => volume) := hle
      _ = A l := by
        dsimp only [A]
        rw [MeasureTheory.integral_finsetSum (μ := Measure.pi fun _ : Fin n => volume)
          s.powerset (fun t ht => (hexpInt l hl t ht (hlAll t ht)).const_mul Q)]
        apply Finset.sum_congr rfl
        intro t _ht
        rw [MeasureTheory.integral_const_mul]
  have hlAllEvent : ∀ᶠ l in 𝓝[≠] (1 : ℝ), ∀ t ∈ s.powerset, ∀ i,
      levyCoshPsi (PiOne α (volume : Measure E)) (l • V t i) < 1 := by
    rw [Finset.eventually_all]
    intro t ht
    exact hlV t ht
  apply squeeze_zero' (Eventually.of_forall fun l => integral_nonneg fun z => norm_nonneg _)
    _ hA
  filter_upwards [hpos, hlAllEvent] with l hl hlAll
  exact hcompare l hl hlAll

end PercLib.CriticalLRP.LevyAnalysis


namespace PercLib.CriticalLRP.LevyAnalysis

open MeasureTheory Metric Set Filter ProbabilityTheory
open PercLib.CriticalLRP.TreeRecurrence
open scoped Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Differentiation of every ordered-tree spatial diagram for the actual
canonical stable stopped density, with arbitrary grouped inner-product atoms. -/
theorem hasDerivAt_parametricIntegral_stable_tree
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : (volume : Measure E) (Metric.closedBall (0 : E) 1) = 1)
    {τ : Type*} (s : Finset τ) (v : τ → Fin k) (u : τ → E) (a : τ → ℕ) :
    let K : ℝ → E → ℝ := fun l => piLamStoppedFourierDensity (volume : Measure E) hα hα2 l
    let R : E → ℝ := fun x => conv volume (conv volume (K 1) unitBallIndicator) (K 1) x
    let P : Fin k → E → ℝ := vertexMonomial s v u a
    HasDerivAt (parametricIntegral G K P (Measure.pi fun _ : Fin k => volume))
      (∑ q ∈ orderedEdges G, ∫ x,
        parametricReplacedIntegrand G K (fun _ => fun y => α * R y) P q 1 x
          ∂(Measure.pi fun _ : Fin k => volume)) 1 := by
  classical
  dsimp only
  let K : ℝ → E → ℝ := fun l => piLamStoppedFourierDensity (volume : Measure E) hα hα2 l
  let R : E → ℝ := fun x => conv volume (conv volume (K 1) unitBallIndicator) (K 1) x
  let D : E → ℝ := fun y => α * R y
  let P : Fin k → E → ℝ := vertexMonomial s v u a
  let ρ : Measure (Fin k → E) := Measure.pi fun _ => volume
  let e := orderedEdgesFinEquiv hG
  let J : (Fin k → E) ≃ₗ[ℝ] (Fin k → E) := incidenceLinearEquiv hG.connected e
  let Jc : (Fin k → E) ≃L[ℝ] (Fin k → E) := J.toContinuousLinearEquiv
  let L := stableTreeAtomCLM hG v u
  let F : ℝ → (Fin k → E) → ℝ := fun l x => parametricIntegrand G K P l x
  let Gd : (Fin k → E) → ℝ := fun x =>
    ∑ q ∈ orderedEdges G, parametricReplacedIntegrand G K (fun _ => D) P q 1 x
  let H : ℝ → (Fin k → E) → ℝ := fun l x => (F l x - F 1 x) / (l - 1) - Gd x
  let Z : ℝ → (Fin k → E) → ℝ := fun l z =>
    (stableIndependentProductSlope K l z - stableIndependentProductDerivative (K 1) D z) *
      ∏ q ∈ s, (L q (WithLp.toLp 2 z)) ^ (a q)
  have hL (q : τ) (z : Fin k → E) : L q (WithLp.toLp 2 z) = inner ℝ (u q) (J.symm z (v q)) := by
    exact stableTreeAtomCLM_apply hG v u q z
  have hFint (l : ℝ) (hl : 0 < l) : Integrable (F l) ρ := by
    let Dmg : Set E := {w | levyCoshPsi (PiOne α (volume : Measure E)) (l • w) < 1}
    have hDmg : Dmg ∈ 𝓝 0 := by
      have hc : ContinuousAt (fun w : E => levyCoshPsi (PiOne α (volume : Measure E)) (l • w)) 0 :=
        (continuous_levyCoshPsi_PiOne (volume : Measure E) hα hα2).continuousAt.comp
          (by fun_prop)
      have hzero : levyCoshPsi (PiOne α (volume : Measure E)) (0 : E) < 1 := by
        rw [levyCoshPsi_zero]
        norm_num
      exact hc (isOpen_Iio.mem_nhds (by simpa using hzero))
    have hfam := integrable_tree_diagram_family hG e (fun _ => K l)
      (fun _ => measurable_piLamStoppedFourierDensity (volume : Measure E) hα hα2 hl)
      (fun _ x => piLamStoppedFourierDensity_nonneg (volume : Measure E) hα hα2 hl x)
      Dmg hDmg (fun w hw _ => integrable_exp_mul_stoppedFourierDensity_smul
        (volume : Measure E) hα hα2 hl hw) s v u a
    refine hfam.congr (ae_of_all _ fun x => ?_)
    dsimp only [F, P]
    unfold parametricIntegrand
    rw [stable_prod_vertexMonomial s v u a x]
  have hRint : ∀ q ∈ orderedEdges G,
      Integrable (parametricReplacedIntegrand G K (fun _ => D) P q 1) ρ := by
    intro q hq
    have h0 := integrable_replacedIntegrand_stoppedKernel_convBall_prod
      (volume : Measure E) hα hα2 hG hq s v u a
    exact (h0.const_mul α).congr (ae_of_all _ fun x => by
      dsimp only [D, R, K, P]
      unfold parametricReplacedIntegrand replacedIntegrand vertexMonomial
      ring)
  have hF1 : Integrable (F 1) ρ := hFint 1 one_pos
  have hGd : Integrable Gd ρ := by
    exact integrable_finsetSum (μ := ρ) (orderedEdges G) hRint
  have hZ : Tendsto (fun l => ∫ z, ‖Z l z‖ ∂ρ) (𝓝[≠] 1) (𝓝 0) := by
    simpa only [Z, K, R, D, ρ] using
      tendsto_integral_norm_stableIndependentProduct_mul_linearMonomial hα hα2 hball s L a
  have hpoint (l : ℝ) (z : Fin k → E) : Z l z = H l (J.symm z) := by
    dsimp only [Z, H, F, Gd, P]
    rw [stableIndependentProductDerivative_comp_incidence hG]
    simp only [stableIndependentProductSlope, parametricIntegrand,
      parametricReplacedIntegrand]
    simp_rw [hL]
    rw [← stable_tree_kernelProduct_comp_incidence hG (K l) z,
      ← stable_tree_kernelProduct_comp_incidence hG (K 1) z,
      ← stable_prod_vertexMonomial s v u a (J.symm z)]
    simp only [e, J]
    ring_nf
    simp only [Finset.sum_mul]
    ring
  let _ : ρ.IsAddHaarMeasure := by
    dsimp only [ρ]
    exact { lt_top_of_isCompact := fun _ hK => IsCompact.measure_lt_top hK }
  let c : ℝ≥0∞ := ENNReal.ofReal |(LinearMap.det (J.symm : (Fin k → E) →ₗ[ℝ]
    (Fin k → E)))⁻¹|
  let cR : ℝ := c.toReal
  have hdet : LinearMap.det (J.symm : (Fin k → E) →ₗ[ℝ] (Fin k → E)) ≠ 0 :=
    J.symm.isUnit_det'.ne_zero
  have hcpos : 0 < c := ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero hdet))
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcR : cR = |(LinearMap.det (J.symm : (Fin k → E) →ₗ[ℝ]
      (Fin k → E)))⁻¹| := by
    dsimp only [cR, c]
    exact ENNReal.toReal_ofReal (abs_nonneg _)
  have hcR0 : cR ≠ 0 := by
    rw [hcR]
    exact abs_ne_zero.mpr (inv_ne_zero hdet)
  have hmap : Measure.map (Jc.symm : (Fin k → E) → (Fin k → E)) ρ = c • ρ := by
    change Measure.map (J.symm : (Fin k → E) →ₗ[ℝ] (Fin k → E)) ρ = c • ρ
    exact Measure.map_linearMap_addHaar_eq_smul_addHaar ρ hdet
  have hscale {f : (Fin k → E) → ℝ} (hf : Integrable f ρ) : Integrable f (c • ρ) :=
    (integrable_smul_measure hcpos.ne' hctop).mpr hf
  have hIntEq : ∀ᶠ l in 𝓝[≠] (1 : ℝ), (∫ z, ‖Z l z‖ ∂ρ) =
      cR * ∫ x, ‖H l x‖ ∂ρ := by
    have hpos : ∀ᶠ l in 𝓝[≠] (1 : ℝ), 0 < l :=
      nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
    filter_upwards [hpos] with l hl
    have hFl : Integrable (F l) (c • ρ) := hscale (hFint l hl)
    have hF1c : Integrable (F 1) (c • ρ) := hscale hF1
    have hDc : Integrable Gd (c • ρ) := hscale hGd
    have hdiv : Integrable (fun x => (F l x - F 1 x) / (l - 1)) (c • ρ) := by
      exact ((hFl.sub hF1c).const_mul (l - 1)⁻¹).congr (ae_of_all _ fun x => by
        simp only [Pi.sub_apply]
        ring)
    have hHc : Integrable (H l) (c • ρ) := hdiv.sub hDc
    have hHmc : AEStronglyMeasurable (fun x => ‖H l x‖)
        (Measure.map (Jc.symm : (Fin k → E) → (Fin k → E)) ρ) := by
      rw [hmap]
      exact hHc.norm.aestronglyMeasurable
    have hmapInt := MeasureTheory.integral_map
      (μ := ρ) (φ := (Jc.symm : (Fin k → E) → (Fin k → E)))
      (Jc.symm.continuous.measurable.aemeasurable) hHmc
    calc
      (∫ z, ‖Z l z‖ ∂ρ) = ∫ z, ‖H l (J.symm z)‖ ∂ρ := by
        apply integral_congr_ae
        filter_upwards with z
        rw [hpoint]
      _ = ∫ x, ‖H l x‖ ∂(Measure.map (Jc.symm : (Fin k → E) → (Fin k → E)) ρ) :=
        hmapInt.symm
      _ = ∫ x, ‖H l x‖ ∂(c • ρ) := by rw [hmap]
      _ = cR * ∫ x, ‖H l x‖ ∂ρ := by
        rw [MeasureTheory.integral_smul_measure]
        simp only [cR, smul_eq_mul]
  have hscaled : Tendsto (fun l => cR * ∫ x, ‖H l x‖ ∂ρ) (𝓝[≠] 1) (𝓝 0) := by
    apply hZ.congr'
    exact hIntEq
  have hlim : Tendsto (fun l => ∫ x, ‖H l x‖ ∂ρ) (𝓝[≠] 1) (𝓝 0) := by
    have hdiv := hscaled.const_mul cR⁻¹
    have hdiv0 := hdiv.congr' (by
      filter_upwards with l
      rw [← mul_assoc, inv_mul_cancel₀ hcR0, one_mul])
    simpa using hdiv0
  have hpos : ∀ᶠ l in 𝓝[≠] (1 : ℝ), 0 < l :=
    nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  have hFev : ∀ᶠ l in 𝓝[≠] (1 : ℝ), Integrable (F l) ρ := hpos.mono hFint
  have hderiv := hasDerivAt_integral_of_l1_slope ρ F Gd hFev hF1 hGd hlim
  rw [MeasureTheory.integral_finsetSum (μ := ρ) (orderedEdges G) hRint] at hderiv
  change HasDerivAt (fun l => ∫ x, F l x ∂ρ)
    (∑ q ∈ orderedEdges G, ∫ x, parametricReplacedIntegrand G K (fun _ => D) P q 1 x ∂ρ) 1
  exact hderiv

end PercLib.CriticalLRP.LevyAnalysis
namespace PercLib.CriticalLRP.TreeRecurrence

open MeasureTheory Set Filter
open scoped Topology BigOperators

theorem spatialIntegral_eq_scaled_parametricIntegral_of_stable_kernel_scaling_homogeneous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {k : ℕ} (G : SimpleGraph (Fin (k + 1))) (hG : G.IsTree)
    (κ : E → ℝ) (Q : ℝ → E → ℝ) (degree : Fin k → ℕ) (P : Fin k → E → ℝ)
    (p : ℕ) (hp : ∑ i, degree i = p)
    (hP : ∀ i c z, P i (c • z) = c ^ degree i * P i z)
    (μ : Measure (Fin k → E)) [μ.IsAddHaarMeasure]
    (a : ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hkernel : ∀ z, κ z =
      lam ^ ((Module.finrank ℝ E : ℝ) - a) * Q lam (lam • z)) :
    spatialIntegral G κ P μ =
      lam ^ (-((p : ℝ) + a * (k : ℝ))) * parametricIntegral G Q P μ lam := by
  classical
  have hpoint (z : Fin k → E) :
      spatialIntegrand G κ P (lam⁻¹ • z) =
        (lam ^ ((Module.finrank ℝ E : ℝ) - a)) ^ k * (lam⁻¹) ^ p *
          parametricIntegrand G Q P lam z := by
    have hedge (e : Fin (k + 1) × Fin (k + 1)) :
        κ (rootExtend (lam⁻¹ • z) e.1 - rootExtend (lam⁻¹ • z) e.2) =
          lam ^ ((Module.finrank ℝ E : ℝ) - a) *
            Q lam (rootExtend z e.1 - rootExtend z e.2) := by
      rw [rootExtend_smul_apply, rootExtend_smul_apply, ← smul_sub,
        hkernel, smul_inv_smul₀ hlam.ne']
    simp only [spatialIntegrand, parametricIntegrand]
    simp_rw [hedge]
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_const, card_orderedEdges_of_isTree hG]
    change (lam ^ ((Module.finrank ℝ E : ℝ) - a)) ^ k * _ *
        (∏ i, P i ((lam⁻¹ • z) i)) =
      (lam ^ ((Module.finrank ℝ E : ℝ) - a)) ^ k * (lam⁻¹) ^ p *
        ((∏ e ∈ orderedEdges G, Q lam (rootExtend z e.1 - rootExtend z e.2)) *
          ∏ i, P i (z i))
    have hmono : (∏ i, P i ((lam⁻¹ • z) i)) =
        (lam⁻¹) ^ p * ∏ i, P i (z i) := by
      simp only [Pi.smul_apply, hP, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, hp]
    rw [hmono]
    ring
  have hfin : Module.finrank ℝ (Fin k → E) = k * Module.finrank ℝ E := by
    rw [Module.finrank_pi_fintype]
    simp
  have haar := Measure.integral_comp_inv_smul_of_nonneg μ
    (spatialIntegrand G κ P) hlam.le
  rw [hfin, smul_eq_mul] at haar
  have hL : (lam ^ ((Module.finrank ℝ E : ℝ) - a)) ^ k =
      lam ^ ((k : ℝ) * ((Module.finrank ℝ E : ℝ) - a)) := by
    calc
      (lam ^ ((Module.finrank ℝ E : ℝ) - a)) ^ k =
          (lam ^ ((Module.finrank ℝ E : ℝ) - a)) ^ (k : ℝ) :=
        (Real.rpow_natCast _ _).symm
      _ = lam ^ (((Module.finrank ℝ E : ℝ) - a) * (k : ℝ)) :=
        (Real.rpow_mul hlam.le _ _).symm
      _ = lam ^ ((k : ℝ) * ((Module.finrank ℝ E : ℝ) - a)) := by
        congr 1
        ring
  have hInv : (lam⁻¹) ^ p = lam ^ (-(p : ℝ)) := by
    calc
      (lam⁻¹) ^ p = (lam⁻¹) ^ (p : ℝ) := (Real.rpow_natCast _ _).symm
      _ = (lam ^ (p : ℝ))⁻¹ := Real.inv_rpow hlam.le _
      _ = lam ^ (-(p : ℝ)) := (Real.rpow_neg hlam.le _).symm
  have hfactor : (lam ^ ((Module.finrank ℝ E : ℝ) - a)) ^ k * (lam⁻¹) ^ p =
      lam ^ ((k * Module.finrank ℝ E : ℕ) : ℝ) *
        lam ^ (-((p : ℝ) + a * (k : ℝ))) := by
    rw [hL, hInv, ← Real.rpow_add hlam, ← Real.rpow_add hlam]
    congr 1
    push_cast
    ring
  have hint : lam ^ (k * Module.finrank ℝ E) * spatialIntegral G κ P μ =
      lam ^ (k * Module.finrank ℝ E) *
        (lam ^ (-((p : ℝ) + a * (k : ℝ))) * parametricIntegral G Q P μ lam) := by
    calc
      lam ^ (k * Module.finrank ℝ E) * spatialIntegral G κ P μ =
          ∫ z, spatialIntegrand G κ P (lam⁻¹ • z) ∂μ := haar.symm
      _ = ∫ z, (lam ^ ((Module.finrank ℝ E : ℝ) - a)) ^ k * (lam⁻¹) ^ p *
          parametricIntegrand G Q P lam z ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hpoint
      _ = (lam ^ ((Module.finrank ℝ E : ℝ) - a)) ^ k * (lam⁻¹) ^ p *
          parametricIntegral G Q P μ lam := by
        unfold parametricIntegral
        simp only [MeasureTheory.integral_const_mul]
      _ = lam ^ (k * Module.finrank ℝ E) *
          (lam ^ (-((p : ℝ) + a * (k : ℝ))) * parametricIntegral G Q P μ lam) := by
        rw [← Real.rpow_natCast lam (k * Module.finrank ℝ E), hfactor,
          Real.rpow_natCast, mul_assoc]
  exact mul_left_cancel₀ (pow_ne_zero (k * Module.finrank ℝ E) hlam.ne') hint


end PercLib.CriticalLRP.TreeRecurrence

namespace PercLib.CriticalLRP.LevyAnalysis

open MeasureTheory Set Filter ProbabilityTheory
open PercLib.CriticalLRP.TreeRecurrence
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Exact scaling of every grouped inner-product monomial tree integral for the
actual canonical stable stopped density. -/
theorem spatialIntegral_stable_tree_scaling
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    {τ : Type*} (s : Finset τ) (v : τ → Fin k) (u : τ → E) (a : τ → ℕ)
    (p : ℕ) (hp : ∑ q ∈ s, a q = p) {lam : ℝ} (hlam : 0 < lam) :
    let K : ℝ → E → ℝ := fun t => piLamStoppedFourierDensity (volume : Measure E) hα hα2 t
    let P : Fin k → E → ℝ := vertexMonomial s v u a
    spatialIntegral G (K 1) P (Measure.pi fun _ : Fin k => volume) =
      lam ^ (-((p : ℝ) + α * (k : ℝ))) *
        parametricIntegral G K P (Measure.pi fun _ : Fin k => volume) lam := by
  classical
  dsimp only
  let K : ℝ → E → ℝ := fun t => piLamStoppedFourierDensity (volume : Measure E) hα hα2 t
  let P : Fin k → E → ℝ := vertexMonomial s v u a
  let ρ : Measure (Fin k → E) := Measure.pi fun _ => volume
  let _ : ρ.IsAddHaarMeasure := by
    dsimp only [ρ]
    exact { lt_top_of_isCompact := fun _ hK => IsCompact.measure_lt_top hK }
  apply spatialIntegral_eq_scaled_parametricIntegral_of_stable_kernel_scaling_homogeneous
    G hG (K 1) K (stableVertexMonomialDegree s v a) P p
    ((sum_stableVertexMonomialDegree s v a).trans hp)
  · intro i c z
    exact stableVertexMonomial_smul s v u a i c z
  · exact hlam
  · intro z
    exact piLamStoppedFourierDensity_scaling (volume : Measure E) hα hα2 hlam z

end PercLib.CriticalLRP.LevyAnalysis


namespace PercLib.CriticalLRP.LevyAnalysis

open MeasureTheory Metric Set Filter ProbabilityTheory
open PercLib.CriticalLRP.TreeRecurrence
open scoped Convolution RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **Canonical stable recurrence (I.5.39).**  Under the exact volume-one
unit-closed-ball normalization, every ordered tree and every finite collection
of inner-product monomial atoms satisfies the source coefficient recurrence. -/
theorem stable_tree_recurrence
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : (volume : Measure E) (Metric.closedBall (0 : E) 1) = 1)
    {τ : Type*} (s : Finset τ) (v : τ → Fin k) (u : τ → E) (a : τ → ℕ)
    (p : ℕ) (hp : ∑ q ∈ s, a q = p) :
    let K : ℝ → E → ℝ := fun l => piLamStoppedFourierDensity (volume : Measure E) hα hα2 l
    let R : E → ℝ := fun x => conv volume (conv volume (K 1) unitBallIndicator) (K 1) x
    let P : Fin k → E → ℝ := vertexMonomial s v u a
    let ρ : Measure (Fin k → E) := Measure.pi fun _ => volume
    ((p : ℝ) + α * (k : ℝ)) * spatialIntegral G (K 1) P ρ =
      α * ∑ q ∈ orderedEdges G, replacedIntegral G (K 1) R P ρ q := by
  classical
  dsimp only
  let K : ℝ → E → ℝ := fun l => piLamStoppedFourierDensity (volume : Measure E) hα hα2 l
  let R : E → ℝ := fun x => conv volume (conv volume (K 1) unitBallIndicator) (K 1) x
  let D : E → ℝ := fun y => α * R y
  let P : Fin k → E → ℝ := vertexMonomial s v u a
  let ρ : Measure (Fin k → E) := Measure.pi fun _ => volume
  have hderiv := hasDerivAt_parametricIntegral_stable_tree hG hα hα2 hball s v u a
  have hone : parametricIntegral G K P ρ 1 = spatialIntegral G (K 1) P ρ :=
    parametricIntegral_one_eq_spatialIntegral G K (K 1) P ρ rfl
  have hedge (q : Fin (k + 1) × Fin (k + 1)) :
      (∫ x, parametricReplacedIntegrand G K (fun _ => D) P q 1 x ∂ρ) =
        α * replacedIntegral G (K 1) R P ρ q := by
    apply parametricReplacedIntegral_one_eq G K (fun _ => D) (K 1) R P ρ q α rfl
    rfl
  have hsum : (∑ q ∈ orderedEdges G,
      ∫ x, parametricReplacedIntegrand G K (fun _ => D) P q 1 x ∂ρ) =
      α * ∑ q ∈ orderedEdges G, replacedIntegral G (K 1) R P ρ q := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => hedge q
  change HasDerivAt (parametricIntegral G K P ρ)
    (∑ q ∈ orderedEdges G,
      ∫ x, parametricReplacedIntegrand G K (fun _ => D) P q 1 x ∂ρ) 1 at hderiv
  rw [hsum] at hderiv
  have hscale : ∀ lam : ℝ, 0 < lam → spatialIntegral G (K 1) P ρ =
      lam ^ (-((p : ℝ) + α * (k : ℝ))) * parametricIntegral G K P ρ lam := by
    intro lam hlam
    exact spatialIntegral_stable_tree_scaling hG hα hα2 s v u a p hp hlam
  rw [← hone] at hscale
  rw [← hone]
  exact recurrence_of_scaled_constant (parametricIntegral G K P ρ) _ _ hderiv hscale

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

-- The general homogeneous lemma is covered transitively above.

end PercLib.CriticalLRP.LevyAnalysis
