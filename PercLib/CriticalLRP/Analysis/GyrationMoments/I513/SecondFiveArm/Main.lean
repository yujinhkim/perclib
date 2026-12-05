module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I513.SecondFiveArm.Basic

/-!
# Analytic assembly for the second five-arm error of I.5.13

No expectation factorization or derivative identity is asserted here.  This file
only bounds the literal five-arm analytic diagram.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal BigOperators Topology

namespace PercLib.CriticalLRP.Orchestration.I513

open PercLib.CriticalLRP Orchestration CriticalLRPConv
open I512

attribute [local instance] Classical.propDecidable

/-- The normalized first-moment limit supplies an eventual positive lower
power comparison, with no new sharpness premise. -/
theorem exists_cutMoment_lower_data_of_asymptotic (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) :
    ∃ a rχ : ℝ, 0 < a ∧ 1 ≤ rχ ∧ ∀ r : ℝ, rχ ≤ r →
      ENNReal.ofReal (a * r ^ M.α) ≤ M.cutMoment 1 r := by
  have hβ : (M.betaCrit : ℝ) ≠ 0 := M.betaCrit_coe_ne_zero_of_hP hP
  let κ : ℝ := M.α / (M.betaCrit : ℝ)
  have hκ : 0 < κ := div_pos M.hα (M.betaCrit_coe_pos hβ)
  have hlt : ∀ᶠ r : ℝ in atTop,
      (1 / 2 : ℝ) < (M.cutMassAt r 0).toReal / (κ * r ^ M.α) :=
    (tendsto_order.1 hP).1 (1 / 2) (by norm_num)
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hlt.and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨κ / 2, max 1 R, by positivity, le_max_left _ _, fun r hr => ?_⟩
  have hrR : R ≤ r := (le_max_right _ _).trans hr
  have hrr := (hR r hrR).1
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hr0 : 0 < r := by linarith
  have hκr : 0 < κ * r ^ M.α := mul_pos hκ (Real.rpow_pos_of_pos hr0 _)
  rw [SourceModelData.cutMassAt_zero_eq_cutMoment, lt_div_iff₀ hκr] at hrr
  have hreal : (κ / 2) * r ^ M.α ≤ (M.cutMoment 1 r).toReal := by
    nlinarith
  calc
    ENNReal.ofReal ((κ / 2) * r ^ M.α) ≤
        ENNReal.ofReal (M.cutMoment 1 r).toReal := ENNReal.ofReal_le_ofReal hreal
    _ = M.cutMoment 1 r := ENNReal.ofReal_toReal (M.cutMoment_one_ne_top_of_asymptotic hP r)

/-- Lemma I.5.11 at `p = 1`, Case 2, in gyration-moment form. -/
theorem exists_gyrationMoment_lower_case2 (M : SourceModelData) (h2 : M.Case2HD)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) :
    ∃ b r₀ : ℝ, 0 < b ∧ 1 ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
      ENNReal.ofReal (b * r ^ (2 * M.α)) ≤ M2.gyrationMoment M r := by
  obtain ⟨a, rχ, ha, hrχ, hχ⟩ := exists_cutMoment_lower_data_of_asymptotic M hP
  obtain ⟨C, hC, hHD⟩ := M.exists_one_le_twoPoint_bound_of_case2HD h2
  obtain ⟨b, r₀, hb, hr₀, hlow⟩ :=
    I511.exists_case2_radial_moment_expectation_lower_of_eventual
      M h2.1 C (zero_lt_one.trans_le hC) hHD a rχ ha hrχ hχ 1
  refine ⟨b, r₀, hb, hr₀, fun r hr => ?_⟩
  unfold M2.gyrationMoment
  simpa only [Nat.cast_one, one_add_one_eq_two, pow_one] using hlow r hr

/-- Lemma I.5.11 at `p = 1`, Case 3, retaining the source logarithm. -/
theorem exists_gyrationMoment_lower_case3 (M : SourceModelData) (h3 : M.Case3HD)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) :
    ∃ b r₀ : ℝ, 0 < b ∧ 1 < r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
      ENNReal.ofReal (b * r ^ (2 * M.α) * Real.log r) ≤ M2.gyrationMoment M r := by
  obtain ⟨a, rχ, ha, hrχ, hχ⟩ := exists_cutMoment_lower_data_of_asymptotic M hP
  have hχ2 : ∀ r : ℝ, rχ ≤ r →
      ENNReal.ofReal (a * r ^ (2 : ℕ)) ≤ M.cutMoment 1 r := by
    intro r hr
    simpa only [h3.2.1, Real.rpow_two] using hχ r hr
  obtain ⟨b, r₀, hb, hr₀, hlow⟩ :=
    I511.exists_case3_radial_moment_expectation_lower_of_eventual
      M h3 a rχ ha hrχ hχ2 1
  refine ⟨b, r₀, hb, hr₀, fun r hr => ?_⟩
  unfold M2.gyrationMoment
  simpa only [Nat.cast_one, one_add_one_eq_two, h3.2.1, pow_one] using hlow r hr


/-- The shifted Case-2 branch, calibrated by the uncut triangle ball sum. -/
theorem exists_secondShiftFiveArm_case2_bound (M : SourceModelData) (h2 : M.Case2HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
      secondShiftFiveArm M r ≤ M2.gyrationMoment M r * ENNReal.ofReal
        (C * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))) := by
  have hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) := by
    simpa only [SourceModelData.cutMassReal] using
      tendsto_cutMassReal_ratio_of_HD23 M (Or.inl h2) hsub htop
  obtain ⟨A, hA, hmoment⟩ := I512.exists_cutMoment_one_le_ofReal_of_asymptotic M hP
  obtain ⟨B, hB, hball⟩ := exists_openTriangle_ballSum_case2 M h2
  have hdR : (6 : ℝ) < M.d := by exact_mod_cast h2.1
  have hδ : 0 < (M.d : ℝ) - 6 := by linarith
  have hlogs := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hδ).eventuallyLE
  refine ⟨A * B, mul_pos hA hB, ?_⟩
  filter_upwards [hlogs, eventually_ge_atTop (Real.exp 1)] with r hlog hr
  have hr2 : 2 ≤ r := by linarith [Real.exp_one_gt_two]
  have hr0 : 0 < r := by linarith
  have hlog0 : 0 < Real.log r := by
    have h := Real.log_le_log (Real.exp_pos 1) hr
    simp only [Real.log_exp] at h
    linarith
  have hlog' : (Real.log r) ^ 2 ≤ r ^ ((M.d : ℝ) - 6) := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _), Real.rpow_two] at hlog
    exact hlog
  have hmul : r ^ (6 : ℝ) * (Real.log r) ^ 2 ≤ r ^ (M.d : ℝ) := by
    calc
      r ^ (6 : ℝ) * (Real.log r) ^ 2 ≤
          r ^ (6 : ℝ) * r ^ ((M.d : ℝ) - 6) :=
        mul_le_mul_of_nonneg_left hlog' (Real.rpow_nonneg hr0.le _)
      _ = r ^ (M.d : ℝ) := by
        rw [← Real.rpow_add hr0]
        congr 1
        ring
  have h6 : r ^ (6 : ℝ) ≤ r ^ (M.d : ℝ) * (Real.log r) ^ (-2 : ℝ) :=
    le_mul_log_neg_two_of_mul_log_sq_le hlog0 hmul
  have hreal : (A * r ^ M.α) * (B * r ^ (6 : ℝ)) ≤
      (A * r ^ M.α) * (B * (r ^ (M.d : ℝ) * (Real.log r) ^ (-2 : ℝ))) := by
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 hB.le)
      (mul_nonneg hA.le (Real.rpow_nonneg hr0.le _))
  have hpow : r ^ M.α * r ^ (M.d : ℝ) = r ^ ((M.d : ℝ) + M.α) := by
    rw [← Real.rpow_add hr0]
    congr 1
    ring
  calc
    secondShiftFiveArm M r ≤ M2.gyrationMoment M r *
        (M.cutMoment 1 r * BallAverage.ballSum M (BallAverage.openTriangleNabla M) r) :=
      secondShiftFiveArm_le_gyration_mul_moment_mul_uncutBall M r
    _ ≤ M2.gyrationMoment M r *
        (ENNReal.ofReal (A * r ^ M.α) * ENNReal.ofReal (B * r ^ (6 : ℝ))) :=
      mul_le_mul' le_rfl (mul_le_mul' (hmoment r hr2) (hball r hr2))
    _ = M2.gyrationMoment M r * ENNReal.ofReal ((A * r ^ M.α) * (B * r ^ (6 : ℝ))) := by
      rw [ENNReal.ofReal_mul (mul_nonneg hA.le (Real.rpow_nonneg hr0.le _))]
    _ ≤ M2.gyrationMoment M r * ENNReal.ofReal
        ((A * r ^ M.α) * (B * (r ^ (M.d : ℝ) * (Real.log r) ^ (-2 : ℝ)))) := by
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hreal)
    _ = M2.gyrationMoment M r * ENNReal.ofReal
        ((A * B) * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))) := by
      congr 2
      rw [← hpow]
      ring

/-- The shifted Case-3 branch, including the exact inverse-square logarithm. -/
theorem exists_secondShiftFiveArm_case3_bound (M : SourceModelData) (h3 : M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
      secondShiftFiveArm M r ≤ M2.gyrationMoment M r * ENNReal.ofReal
        (C * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))) := by
  have hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) := by
    simpa only [SourceModelData.cutMassReal] using
      tendsto_cutMassReal_ratio_of_HD23 M (Or.inr h3) hsub htop
  obtain ⟨A, hA, hmoment⟩ := I512.exists_cutMoment_one_le_ofReal_of_asymptotic M hP
  obtain ⟨B, hB, hball⟩ := exists_openTriangle_ballSum_case3 M h3
  refine ⟨A * B, mul_pos hA hB, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with r hr
  have hr0 : 0 < r := by linarith
  have hpow : r ^ M.α * r ^ (6 : ℝ) = r ^ ((M.d : ℝ) + M.α) := by
    rw [← Real.rpow_add hr0, h3.1]
    congr 1
    ring
  calc
    secondShiftFiveArm M r ≤ M2.gyrationMoment M r *
        (M.cutMoment 1 r * BallAverage.ballSum M (BallAverage.openTriangleNabla M) r) :=
      secondShiftFiveArm_le_gyration_mul_moment_mul_uncutBall M r
    _ ≤ M2.gyrationMoment M r * (ENNReal.ofReal (A * r ^ M.α) *
        ENNReal.ofReal (B * (r ^ (6 : ℝ) * (Real.log r) ^ (-2 : ℝ)))) :=
      mul_le_mul' le_rfl (mul_le_mul' (hmoment r hr) (hball r hr))
    _ = M2.gyrationMoment M r * ENNReal.ofReal
        ((A * r ^ M.α) * (B * (r ^ (6 : ℝ) * (Real.log r) ^ (-2 : ℝ)))) := by
      rw [ENNReal.ofReal_mul (mul_nonneg hA.le (Real.rpow_nonneg hr0.le _))]
    _ = M2.gyrationMoment M r * ENNReal.ofReal
        ((A * B) * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))) := by
      congr 2
      rw [← hpow]
      ring


/-- Absorb the pure polynomial term by a second-moment lower comparison. -/
theorem secondOrigin_le_scaled_gyration_of_lower (M : SourceModelData) {r C₀ b : ℝ}
    (hC₀ : 0 < C₀) (hb : 0 < b) (hr0 : 0 < r)
    (horigin : secondOriginFiveArm M r ≤ ENNReal.ofReal
      (C₀ * (r ^ ((M.d : ℝ) + 3 * M.α) * (Real.log r) ^ (-2 : ℝ))))
    (hlower : ENNReal.ofReal (b * r ^ (2 * M.α)) ≤ M2.gyrationMoment M r) :
    secondOriginFiveArm M r ≤ M2.gyrationMoment M r * ENNReal.ofReal
      ((C₀ / b) * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))) := by
  have hpow : r ^ (2 * M.α) * r ^ ((M.d : ℝ) + M.α) =
      r ^ ((M.d : ℝ) + 3 * M.α) := by
    rw [← Real.rpow_add hr0]
    congr 1
    ring
  have hreal : C₀ * (r ^ ((M.d : ℝ) + 3 * M.α) * (Real.log r) ^ (-2 : ℝ)) =
      (b * r ^ (2 * M.α)) * ((C₀ / b) *
        (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))) := by
    symm
    calc
      (b * r ^ (2 * M.α)) * ((C₀ / b) *
          (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))) =
          C₀ * ((r ^ (2 * M.α) * r ^ ((M.d : ℝ) + M.α)) *
            (Real.log r) ^ (-2 : ℝ)) := by
        field_simp [hb.ne']
      _ = C₀ * (r ^ ((M.d : ℝ) + 3 * M.α) * (Real.log r) ^ (-2 : ℝ)) := by
        rw [hpow]
  calc
    secondOriginFiveArm M r ≤ ENNReal.ofReal
        (C₀ * (r ^ ((M.d : ℝ) + 3 * M.α) * (Real.log r) ^ (-2 : ℝ))) := horigin
    _ = ENNReal.ofReal ((b * r ^ (2 * M.α)) * ((C₀ / b) *
        (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ)))) := by rw [← hreal]
    _ = ENNReal.ofReal (b * r ^ (2 * M.α)) * ENNReal.ofReal ((C₀ / b) *
        (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))) := by
      rw [ENNReal.ofReal_mul (mul_nonneg hb.le (Real.rpow_nonneg hr0.le _))]
    _ ≤ M2.gyrationMoment M r * ENNReal.ofReal ((C₀ / b) *
        (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))) :=
      mul_le_mul' hlower le_rfl

/-- Case-2 origin branch after absorption by I.5.11. -/
theorem exists_secondOriginFiveArm_case2_scaled_bound
    (M : SourceModelData) (h2 : M.Case2HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
      secondOriginFiveArm M r ≤ M2.gyrationMoment M r * ENNReal.ofReal
        (C * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))) := by
  have hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) := by
    simpa only [SourceModelData.cutMassReal] using
      tendsto_cutMassReal_ratio_of_HD23 M (Or.inl h2) hsub htop
  obtain ⟨C₀, hC₀, horigin⟩ := exists_secondOriginFiveArm_error_bound M (Or.inl h2) hsub htop
  obtain ⟨b, r₀, hb, hr₀, hlower⟩ := exists_gyrationMoment_lower_case2 M h2 hP
  refine ⟨C₀ / b, div_pos hC₀ hb, ?_⟩
  filter_upwards [horigin, eventually_ge_atTop r₀, eventually_ge_atTop (2 : ℝ)] with r ho hr hr2
  exact secondOrigin_le_scaled_gyration_of_lower M hC₀ hb (by linarith) ho (hlower r hr)

/-- Case-3 origin branch after absorption by I.5.11.  The extra source
logarithm in the lower comparison is only used through `1 ≤ log r`. -/
theorem exists_secondOriginFiveArm_case3_scaled_bound
    (M : SourceModelData) (h3 : M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
      secondOriginFiveArm M r ≤ M2.gyrationMoment M r * ENNReal.ofReal
        (C * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))) := by
  have hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) := by
    simpa only [SourceModelData.cutMassReal] using
      tendsto_cutMassReal_ratio_of_HD23 M (Or.inr h3) hsub htop
  obtain ⟨C₀, hC₀, horigin⟩ := exists_secondOriginFiveArm_error_bound M (Or.inr h3) hsub htop
  obtain ⟨b, r₀, hb, hr₀, hlower⟩ := exists_gyrationMoment_lower_case3 M h3 hP
  refine ⟨C₀ / b, div_pos hC₀ hb, ?_⟩
  filter_upwards [horigin, eventually_ge_atTop r₀,
    eventually_ge_atTop (Real.exp 1)] with r ho hr hr'
  have hr0 : 0 < r := by linarith [Real.exp_one_gt_two]
  have hrge : r₀ ≤ r := hr
  have hlog : 1 ≤ Real.log r := by
    have h := Real.log_le_log (Real.exp_pos 1) hr'
    simpa only [Real.log_exp] using h
  have hweak : ENNReal.ofReal (b * r ^ (2 * M.α)) ≤ M2.gyrationMoment M r := by
    calc
      ENNReal.ofReal (b * r ^ (2 * M.α)) ≤
          ENNReal.ofReal (b * r ^ (2 * M.α) * Real.log r) := by
        apply ENNReal.ofReal_le_ofReal
        calc
          b * r ^ (2 * M.α) = b * r ^ (2 * M.α) * 1 := (mul_one _).symm
          _ ≤ b * r ^ (2 * M.α) * Real.log r :=
            mul_le_mul_of_nonneg_left hlog
              (mul_nonneg hb.le (Real.rpow_nonneg hr0.le _))
      _ ≤ M2.gyrationMoment M r := hlower r hrge
  exact secondOrigin_le_scaled_gyration_of_lower M hC₀ hb hr0 ho hweak

/-- **Second analytic five-arm estimate of I.5.13.**  The conclusion is the
source's relative error against the actual cutoff second spatial moment.  It
does not assert an expectation gap or the final ODE. -/
theorem exists_secondFiveArm_error_bound
    (M : SourceModelData) (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
      secondFiveArm M r ≤ M2.gyrationMoment M r * ENNReal.ofReal
        (C * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))) := by
  rcases hreg with h2 | h3
  · obtain ⟨C₁, hC₁, ho⟩ := exists_secondOriginFiveArm_case2_scaled_bound M h2 hsub htop
    obtain ⟨C₂, hC₂, hs⟩ := exists_secondShiftFiveArm_case2_bound M h2 hsub htop
    refine ⟨3 * (C₁ + C₂), by positivity, ?_⟩
    filter_upwards [ho, hs, eventually_ge_atTop (2 : ℝ)] with r h₁ h₂ hr
    calc
      secondFiveArm M r ≤ 3 * (secondOriginFiveArm M r + secondShiftFiveArm M r) :=
        secondFiveArm_le_origin_add_shift M r
      _ ≤ 3 * ((M2.gyrationMoment M r * ENNReal.ofReal
          (C₁ * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ)))) +
        (M2.gyrationMoment M r * ENNReal.ofReal
          (C₂ * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))))) :=
        mul_le_mul' le_rfl (add_le_add h₁ h₂)
      _ = M2.gyrationMoment M r * ENNReal.ofReal
          ((3 * (C₁ + C₂)) * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))) := by
        rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 3 * (C₁ + C₂))]
        rw [ENNReal.ofReal_mul hC₁.le, ENNReal.ofReal_mul hC₂.le]
        rw [show 3 * (C₁ + C₂) = 3 * C₁ + 3 * C₂ by ring]
        rw [ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ 3 * C₁)
          (by positivity : (0 : ℝ) ≤ 3 * C₂)]
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
        ring
  · obtain ⟨C₁, hC₁, ho⟩ := exists_secondOriginFiveArm_case3_scaled_bound M h3 hsub htop
    obtain ⟨C₂, hC₂, hs⟩ := exists_secondShiftFiveArm_case3_bound M h3 hsub htop
    refine ⟨3 * (C₁ + C₂), by positivity, ?_⟩
    filter_upwards [ho, hs, eventually_ge_atTop (2 : ℝ)] with r h₁ h₂ hr
    calc
      secondFiveArm M r ≤ 3 * (secondOriginFiveArm M r + secondShiftFiveArm M r) :=
        secondFiveArm_le_origin_add_shift M r
      _ ≤ 3 * ((M2.gyrationMoment M r * ENNReal.ofReal
          (C₁ * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ)))) +
        (M2.gyrationMoment M r * ENNReal.ofReal
          (C₂ * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))))) :=
        mul_le_mul' le_rfl (add_le_add h₁ h₂)
      _ = M2.gyrationMoment M r * ENNReal.ofReal
          ((3 * (C₁ + C₂)) * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))) := by
        rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 3 * (C₁ + C₂))]
        rw [ENNReal.ofReal_mul hC₁.le, ENNReal.ofReal_mul hC₂.le]
        rw [show 3 * (C₁ + C₂) = 3 * C₁ + 3 * C₂ by ring]
        rw [ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ 3 * C₁)
          (by positivity : (0 : ℝ) ≤ 3 * C₂)]
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
        ring

/-- The same second five-arm estimate with the literal `x,z,a,b,y` source
summation unfolded. -/
theorem exists_secondFiveArm_sourceOrder_error_bound
    (M : SourceModelData) (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
      (∑' x, ∑' z, ∑' a, ∑' b, ∑' y,
        if y ∈ M.ball r then
          ENNReal.ofReal (sqEuclid x) * M.cutTwoPointE r 0 a * M.cutTwoPointE r a x *
            M.cutTwoPointE r a b * M.cutTwoPointE r b y * M.cutTwoPointE r b z
        else 0) ≤ M2.gyrationMoment M r * ENNReal.ofReal
        (C * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))) := by
  simpa only [secondFiveArm, weightedFiveArm] using
    exists_secondFiveArm_error_bound M hreg hsub htop

end PercLib.CriticalLRP.Orchestration.I513
