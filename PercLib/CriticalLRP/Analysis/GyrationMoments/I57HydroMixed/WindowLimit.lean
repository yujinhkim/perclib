module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57HydroMixed.Asymptotic

/-! # `o(r^(4α))` for the actual residual window diagrams -/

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

/-- Every residual two-point window diagram is little-`o` of `r^(4α)` in the
marginal Hydro regime, after taking its real shadow. -/
theorem tendsto_windowDiagram_toReal_div_fourAlpha (M : SourceModelData)
    (A : ℝ → M.V → M.V → ℝ≥0∞)
    (hA : ∀ r : ℝ, (∑ y ∈ (M.finite_ball r).toFinset,
      ∑ z ∈ (M.finite_ball r).toFinset, A r y z) ≤
      ((M.finite_ball r).toFinset.card : ℝ≥0∞) * M.cutMoment 1 r)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) :
    Tendsto (fun r : ℝ =>
      (∑ y ∈ (M.finite_ball r).toFinset, ∑ z ∈ (M.finite_ball r).toFinset,
        (M.cutLaw r (connSet (0 : M.V) y ∩ connSet (0 : M.V) z)) ^ (1 / 2 : ℝ) *
          A r y z ^ (1 / 4 : ℝ)).toReal / r ^ (4 * M.α)) atTop (𝓝 0) := by
  let C₁ : ℝ := Tightness.momentConst 1 1
  have hC₁ : 0 < C₁ := by
    change 0 < Tightness.momentConst 1 1
    rw [Tightness.momentConst]
    positivity
  have h2fin : ∀ᶠ r : ℝ in atTop, M.cutMoment 2 r ≠ ⊤ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact M.allCutoffMomentsFinite_of_firstMoment_asymptotic hP r hr 2 (by omega)
  have hT := CaseTwo.tightInterSecond_momentConst M h2fin
  have hD : ∀ᶠ r : ℝ in atTop,
      (∑ y ∈ (M.finite_ball r).toFinset, ∑ z ∈ (M.finite_ball r).toFinset,
        (M.cutLaw r (connSet (0 : M.V) y ∩ connSet (0 : M.V) z)) ^ (1 / 2 : ℝ) *
          A r y z ^ (1 / 4 : ℝ)) ≤
        (ENNReal.ofReal (C₁ * (M.Mr r : ℝ) * (M.cutMoment 1 r).toReal)) ^ (1 / 2 : ℝ) *
        ((((M.finite_ball r).toFinset.card : ℝ≥0∞) * M.cutMoment 1 r) ^ (1 / 4 : ℝ) *
          (((M.finite_ball r).toFinset.card : ℝ≥0∞) *
            (M.finite_ball r).toFinset.card) ^ (1 / 4 : ℝ)) := by
    filter_upwards [hT.2] with r hr
    calc
      _ ≤ (Analysis.I420Case2.interSecond M r) ^ (1 / 2 : ℝ) *
          ((((M.finite_ball r).toFinset.card : ℝ≥0∞) * M.cutMoment 1 r) ^
            (1 / 4 : ℝ) * (((M.finite_ball r).toFinset.card : ℝ≥0∞) *
              (M.finite_ball r).toFinset.card) ^ (1 / 4 : ℝ)) :=
        windowDiagram_le_of_sum_twoPoint_le M r (A r) (hA r)
      _ ≤ _ := by
        gcongr
  have hlim := tendsto_windowFactor_div_fourAlpha M hC₁ hP hd hH
  have hlim' : Tendsto (fun r : ℝ =>
      ((ENNReal.ofReal (C₁ * (M.Mr r : ℝ) * (M.cutMoment 1 r).toReal)) ^ (1 / 2 : ℝ) *
        ((((M.finite_ball r).toFinset.card : ℝ≥0∞) * M.cutMoment 1 r) ^ (1 / 4 : ℝ) *
          (((M.finite_ball r).toFinset.card : ℝ≥0∞) *
            (M.finite_ball r).toFinset.card) ^ (1 / 4 : ℝ))).toReal /
        r ^ (4 * M.α)) atTop (𝓝 0) := by
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hnonneg : 0 ≤ C₁ * (M.Mr r : ℝ) * (M.cutMoment 1 r).toReal := by positivity
    simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal hnonneg, ENNReal.toReal_natCast]
    rw [← Real.sqrt_eq_rpow]
    have hcard : ((M.finite_ball r).toFinset.card : ℝ) = ((M.ball r).ncard : ℝ) := by
      exact_mod_cast (Set.ncard_eq_toFinset_card (M.ball r)
        (BallAverage.ball_finite M r)).symm
    have hncardpow : (((M.ball r).ncard : ℝ) ^ (2 : ℝ)) ^ (1 / 4 : ℝ) =
        ((M.ball r).ncard : ℝ) ^ (1 / 2 : ℝ) :=
      (Real.rpow_mul (x := ((M.ball r).ncard : ℝ)) (by positivity) (2 : ℝ)
        (1 / 4 : ℝ)).symm.trans (by norm_num)
    rw [hcard, show ((M.ball r).ncard : ℝ) * ((M.ball r).ncard : ℝ) =
      ((M.ball r).ncard : ℝ) ^ 2 by ring, ← Real.rpow_natCast ((M.ball r).ncard : ℝ) 2]
    ring_nf
  apply squeeze_zero' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    positivity) ?_ hlim'
  filter_upwards [hD, eventually_gt_atTop (0 : ℝ)] with r hDr hr
  have h1 : M.cutMoment 1 r ≠ ⊤ := M.cutMoment_one_ne_top_of_asymptotic hP r
  have htop :
      (ENNReal.ofReal (C₁ * (M.Mr r : ℝ) * (M.cutMoment 1 r).toReal)) ^ (1 / 2 : ℝ) *
        ((((M.finite_ball r).toFinset.card : ℝ≥0∞) * M.cutMoment 1 r) ^ (1 / 4 : ℝ) *
          (((M.finite_ball r).toFinset.card : ℝ≥0∞) *
            (M.finite_ball r).toFinset.card) ^ (1 / 4 : ℝ)) ≠ ⊤ := by
    have hcard : (((M.finite_ball r).toFinset.card : ℝ≥0∞) * M.cutMoment 1 r) ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) h1
    have hcardsq : (((M.finite_ball r).toFinset.card : ℝ≥0∞) *
        (M.finite_ball r).toFinset.card) ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) (by simp)
    exact ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hcard)
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hcardsq))
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono htop hDr)
    (Real.rpow_pos_of_pos hr _).le

end PercLib.CriticalLRP.I57CaseFour

namespace PercLib.CriticalLRP.I57CaseFour

open PercLib.CriticalLRP Orchestration

/-- The residual window diagram with `τ(y,z)` islittle-`o` of `r^(4α)`. -/
theorem tendsto_twoPoint_windowDiagram_toReal_div_fourAlpha (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) :
    Tendsto (fun r : ℝ =>
      (∑ y ∈ (M.finite_ball r).toFinset, ∑ z ∈ (M.finite_ball r).toFinset,
        (M.cutLaw r (connSet (0 : M.V) y ∩ connSet (0 : M.V) z)) ^ (1 / 2 : ℝ) *
          M.cutTwoPointE r y z ^ (1 / 4 : ℝ)).toReal /
        r ^ (4 * M.α)) atTop (𝓝 0) :=
  tendsto_windowDiagram_toReal_div_fourAlpha M (fun r y z => M.cutTwoPointE r y z)
    (fun r => sum_twoPoint_window_le M r) hP hd hH

/-- The residual window diagram with `τ(0,y)` is little-`o` of `r^(4α)`. -/
theorem tendsto_originLeft_windowDiagram_toReal_div_fourAlpha (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) :
    Tendsto (fun r : ℝ =>
      (∑ y ∈ (M.finite_ball r).toFinset, ∑ z ∈ (M.finite_ball r).toFinset,
        (M.cutLaw r (connSet (0 : M.V) y ∩ connSet (0 : M.V) z)) ^ (1 / 2 : ℝ) *
          M.cutTwoPointE r 0 y ^ (1 / 4 : ℝ)).toReal /
        r ^ (4 * M.α)) atTop (𝓝 0) :=
  tendsto_windowDiagram_toReal_div_fourAlpha M (fun r y _ => M.cutTwoPointE r 0 y)
    (fun r => sum_origin_left_window_le M r) hP hd hH

/-- The residual window diagram with `τ(0,z)` is little-`o` of `r^(4α)`. -/
theorem tendsto_originRight_windowDiagram_toReal_div_fourAlpha (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) :
    Tendsto (fun r : ℝ =>
      (∑ y ∈ (M.finite_ball r).toFinset, ∑ z ∈ (M.finite_ball r).toFinset,
        (M.cutLaw r (connSet (0 : M.V) y ∩ connSet (0 : M.V) z)) ^ (1 / 2 : ℝ) *
          M.cutTwoPointE r 0 z ^ (1 / 4 : ℝ)).toReal /
        r ^ (4 * M.α)) atTop (𝓝 0) :=
  tendsto_windowDiagram_toReal_div_fourAlpha M (fun r _ z => M.cutTwoPointE r 0 z)
    (fun r => sum_origin_right_window_le M r) hP hd hH

end PercLib.CriticalLRP.I57CaseFour
