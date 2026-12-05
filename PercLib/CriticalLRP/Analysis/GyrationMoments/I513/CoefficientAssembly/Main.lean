/-
# Source-leading coefficient replacement for I.5.13

This module keeps each coefficient error explicit.  It does not infer a
logarithmic power rate from ratio convergence.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I513.CoefficientAssembly.Basic

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

open MeasureTheory Measure Finset Filter
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.Orchestration.I513.CoefficientAssembly

open PercLib.CriticalLRP Orchestration CriticalLRPConv
open PercLib.CriticalLRP.I58FluxTransport I58Canonical
open PercLib.CriticalLRP.I58Covariance I58Aggregation I58Factoring
open PercLib.CriticalLRP.Orchestration.I513.NormalizedAssembly

/-- Elementary Cauchy--Schwarz in the form used on the source unit ball. -/
theorem dot_sq_le_card_mul_norm_sq_mul_uNormSq {d : ℕ}
    (y u : Fin d → ℝ) :
    M2.dot y u ^ 2 ≤ (d : ℝ) * ‖y‖ ^ 2 * I58.uNormSq u := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) y u
  have hs : (∑ i : Fin d, y i ^ 2) ≤ (d : ℝ) * ‖y‖ ^ 2 := by
    calc
      (∑ i : Fin d, y i ^ 2) ≤ ∑ _i : Fin d, ‖y‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hnorm : |y i| ≤ ‖y‖ := by
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm y i
        have hyi : |y i| ^ 2 = y i ^ 2 := sq_abs (y i)
        rw [← hyi]
        exact pow_le_pow_left₀ (abs_nonneg _) hnorm 2
      _ = (d : ℝ) * ‖y‖ ^ 2 := by simp [nsmul_eq_mul]
  calc
    M2.dot y u ^ 2 ≤ (∑ i : Fin d, y i ^ 2) * I58.uNormSq u := by
      simpa only [M2.dot, I58.uNormSq] using hcs
    _ ≤ ((d : ℝ) * ‖y‖ ^ 2) * I58.uNormSq u :=
      mul_le_mul_of_nonneg_right hs (I58.uNormSq_nonneg u)

namespace SourceModelData

variable (M : SourceModelData)

/-- The chosen kernel error has the exact model derivative identity. -/
theorem kernelError_spec (r : ℝ) (hr : 0 < r) :
    |deriv M.K r| = (1 + kernelError M r) *
      r ^ (-(M.d : ℝ) - M.α - 1) :=
  (Classical.choose_spec M.exists_error).1 r hr

/-- The chosen kernel error is the model's logarithmic error function. -/
theorem kernelError_isLogErrorFunction :
    Analysis.IsLogErrorFunction (kernelError M) :=
  (Classical.choose_spec M.exists_error).2

/-- Directional second moments are dominated by the Euclidean gyration moment,
with the exact `‖u‖₂²` factor and no finiteness assumption. -/
theorem displacementMoment_one_le_uNormSq_mul_gyrationMoment (r : ℝ)
    (u : Fin M.d → ℝ) :
    M2.displacementMoment M 1 r u ≤
      ENNReal.ofReal (I58.uNormSq u) * M2.gyrationMoment M r := by
  rw [M2.displacementMoment_eq_tsum, M2.gyrationMoment_eq_tsum,
    ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun y => ?_
  calc
    ENNReal.ofReal (M2.dot (toVec y) u ^ (2 * 1)) * M2.cutTwoPointE M r y ≤
        (ENNReal.ofReal (I58.uNormSq u) *
          ENNReal.ofReal (M2.dot (toVec y) (toVec y))) * M2.cutTwoPointE M r y := by
      apply mul_le_mul_of_nonneg_right _ zero_le
      rw [← ENNReal.ofReal_mul (I58.uNormSq_nonneg u)]
      apply ENNReal.ofReal_le_ofReal
      simp only [Nat.mul_one, pow_two]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M.d))
        (fun i => (toVec y i : ℝ)) u
      simpa only [M2.dot, I58.uNormSq, mul_comm, pow_two] using hcs
    _ = ENNReal.ofReal (I58.uNormSq u) *
        (ENNReal.ofReal (M2.dot (toVec y) (toVec y)) * M2.cutTwoPointE M r y) := by ring

/-- Finite-real form of directional domination. -/
theorem displacementMoment_one_toReal_le (r : ℝ) (u : Fin M.d → ℝ)
    (hG : M2.gyrationMoment M r ≠ ⊤) :
    (M2.displacementMoment M 1 r u).toReal ≤
      I58.uNormSq u * (M2.gyrationMoment M r).toReal := by
  have hmajor : ENNReal.ofReal (I58.uNormSq u) * M2.gyrationMoment M r ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG
  have h := ENNReal.toReal_mono hmajor
    (displacementMoment_one_le_uNormSq_mul_gyrationMoment M r u)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (I58.uNormSq_nonneg u)] at h

/-- The directional source-ball moment is bounded by a source-geometry constant
times `‖u‖₂²`. -/
theorem exists_sourceBallMoment_le (u : Fin M.d → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      M2.DirectionalCovariance.sourceBallMoment M.S u ≤ C * I58.uNormSq u := by
  obtain ⟨m, hm, hmle⟩ := M2.DirectionalCovariance.exists_pos_mul_norm_le M.S
    (by have hd := M.hd; omega)
  let C : ℝ := (M.d : ℝ) / m ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  have hf : IntegrableOn (fun y : Fin M.d → ℝ => M2.dot y u ^ 2)
      (M2.DirectionalCovariance.sourceUnitBall M.S) :=
    M2.DirectionalCovariance.integrableOn_sourceUnitBall M.S
      (by have hd := M.hd; omega) (by unfold M2.dot; fun_prop)
  have hg : IntegrableOn (fun _ : Fin M.d → ℝ => C * I58.uNormSq u)
      (M2.DirectionalCovariance.sourceUnitBall M.S) :=
    M2.DirectionalCovariance.integrableOn_sourceUnitBall M.S
      (by have hd := M.hd; omega) continuous_const
  calc
    M2.DirectionalCovariance.sourceBallMoment M.S u ≤
        ∫ _y in M2.DirectionalCovariance.sourceUnitBall M.S, C * I58.uNormSq u := by
      apply MeasureTheory.setIntegral_mono_on hf hg
        (M2.DirectionalCovariance.sourceUnitBall_isClosed M.S).measurableSet
      intro y hy
      have hmy : m * ‖y‖ ≤ 1 := (hmle y).trans hy
      have hnorm : ‖y‖ ≤ 1 / m := (le_div_iff₀ hm).2 (by simpa [mul_comm] using hmy)
      have hsquare : ‖y‖ ^ 2 ≤ (1 / m) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      calc
        M2.dot y u ^ 2 ≤ (M.d : ℝ) * ‖y‖ ^ 2 * I58.uNormSq u :=
          dot_sq_le_card_mul_norm_sq_mul_uNormSq y u
        _ ≤ ((M.d : ℝ) * (1 / m) ^ 2) * I58.uNormSq u := by
          apply mul_le_mul_of_nonneg_right _ (I58.uNormSq_nonneg u)
          exact mul_le_mul_of_nonneg_left hsquare (Nat.cast_nonneg _)
        _ = C * I58.uNormSq u := by dsimp [C]; field_simp
    _ = C * I58.uNormSq u := by
      change (∫ _y in {y : Fin M.d → ℝ | M.S.ρ y ≤ 1}, C * I58.uNormSq u) = _
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, measureReal_def,
        M.S.unitBall_volume]
      simp

/-- Exact factorization of the first raw leading coefficient. -/
theorem first_rawCoefficient_factorization {r : ℝ} (hr : 0 < r)
    (hβ : 0 < (M.betaCrit : ℝ)) :
    (M.betaCrit : ℝ) * |deriv M.K r| *
        (2 * ((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal) =
      (2 * M.α / r) * (1 + firstCoefficientError M r) := by
  have hP : (M.cutMoment 1 r).toReal / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α) =
      1 + M.p2H r := by
    simp only [SourceModelData.p2H]
    ring
  have hratio := beta_mul_firstCoefficient_ratio
    (α := M.α) (β := (M.betaCrit : ℝ)) (J := |deriv M.K r|)
    (B := ((M.ball r).ncard : ℝ)) (χ := (M.cutMoment 1 r).toReal) (r := r)
    hr hβ M.hα
  rw [hP, ← M.one_sub_cutE0 r] at hratio
  have hS : 2 * M.α / r ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) M.hα.ne') hr.ne'
  have h := (div_eq_iff hS).mp hratio
  unfold firstCoefficientError
  calc
    (M.betaCrit : ℝ) * |deriv M.K r| *
        (2 * ((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal) =
        ((1 - PivotFlux.cutE0 M r) * (1 + M.p2H r)) * (2 * M.α / r) := h
    _ = (2 * M.α / r) *
        (1 + ((1 - PivotFlux.cutE0 M r) * (1 + M.p2H r) - 1)) := by ring

/-- Exact factorization of the second raw leading coefficient for a nonzero
direction. -/
theorem second_rawCoefficient_factorization {r : ℝ} (hr : 0 < r)
    (hβ : 0 < (M.betaCrit : ℝ)) {u : Fin M.d → ℝ} (hu : u ≠ 0) :
    (M.betaCrit : ℝ) * |deriv M.K r| *
        ((M.cutMoment 1 r).toReal ^ 2 *
          ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2) =
      ((M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) *
        M2.DirectionalCovariance.sourceBallMoment M.S u) *
        (1 + secondCoefficientError M u r) := by
  have hI : M2.DirectionalCovariance.sourceBallMoment M.S u ≠ 0 :=
    (M2.DirectionalCovariance.sourceBallMoment_pos M.S
      (by have hd := M.hd; omega) hu).ne'
  have hP : (M.cutMoment 1 r).toReal / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α) =
      1 + M.p2H r := by
    simp only [SourceModelData.p2H]
    ring
  have hR : (∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2) /
      (r ^ (M.d + 2) * M2.DirectionalCovariance.sourceBallMoment M.S u) =
      1 + riemannRatioError M u r := by
    simp only [riemannRatioError]
    ring
  have hratio := beta_mul_secondCoefficient_ratio
    (d := M.d) (α := M.α) (β := (M.betaCrit : ℝ)) (χ := (M.cutMoment 1 r).toReal)
    (Q := ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2)
    (I := M2.DirectionalCovariance.sourceBallMoment M.S u)
    (δ := kernelError M r) (r := r) hr hβ hI
  rw [hP, hR] at hratio
  have hS : (M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) *
      M2.DirectionalCovariance.sourceBallMoment M.S u ≠ 0 := by
    apply mul_ne_zero _ hI
    apply mul_ne_zero _ (Real.rpow_pos_of_pos hr _).ne'
    exact div_ne_zero (pow_ne_zero _ M.hα.ne') hβ.ne'
  rw [kernelError_spec M r hr]
  have h := (div_eq_iff hS).mp hratio
  unfold secondCoefficientError
  calc
    (M.betaCrit : ℝ) * ((1 + kernelError M r) * r ^ (-(M.d : ℝ) - M.α - 1)) *
        ((M.cutMoment 1 r).toReal ^ 2 *
          ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2) =
        ((1 + kernelError M r) * (1 + M.p2H r) ^ 2 * (1 + riemannRatioError M u r)) *
          ((M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) *
            M2.DirectionalCovariance.sourceBallMoment M.S u) := by
      simpa only [mul_assoc] using h
    _ = ((M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) *
        M2.DirectionalCovariance.sourceBallMoment M.S u) *
        (1 + ((1 + kernelError M r) * (1 + M.p2H r) ^ 2 *
          (1 + riemannRatioError M u r) - 1)) := by ring

/-- First coefficient-replacement error, charged to the directional moment. -/
theorem abs_firstCoefficient_replacement_le {r : ℝ} (hr : 0 < r)
    (hβ : 0 < (M.betaCrit : ℝ)) (u : Fin M.d → ℝ)
    (hG : M2.gyrationMoment M r ≠ ⊤) :
    |(M.betaCrit : ℝ) * |deriv M.K r| *
        ((2 * ((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal) *
          (M2.displacementMoment M 1 r u).toReal) -
        (2 * M.α / r) * (M2.displacementMoment M 1 r u).toReal| ≤
      ((2 * M.α / r) * (I58.uNormSq u * (M2.gyrationMoment M r).toReal)) *
        |firstCoefficientError M r| := by
  have hfac := first_rawCoefficient_factorization M hr hβ
  have hF0 : 0 ≤ (M2.displacementMoment M 1 r u).toReal := ENNReal.toReal_nonneg
  have hS : 0 < 2 * M.α / r := div_pos (mul_pos (by norm_num) M.hα) hr
  have hid :
      |(M.betaCrit : ℝ) * |deriv M.K r| *
          ((2 * ((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal) *
            (M2.displacementMoment M 1 r u).toReal) -
          (2 * M.α / r) * (M2.displacementMoment M 1 r u).toReal| =
        ((2 * M.α / r) * (M2.displacementMoment M 1 r u).toReal) *
          |firstCoefficientError M r| := by
    calc
      _ = |(((M.betaCrit : ℝ) * |deriv M.K r| *
          (2 * ((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal)) -
          (2 * M.α / r)) * (M2.displacementMoment M 1 r u).toReal| := by
            congr 1
            ring
      _ = |(((2 * M.α / r) * (1 + firstCoefficientError M r)) -
          (2 * M.α / r)) * (M2.displacementMoment M 1 r u).toReal| := by rw [hfac]
      _ = ((2 * M.α / r) * (M2.displacementMoment M 1 r u).toReal) *
          |firstCoefficientError M r| := by
        rw [show ((2 * M.α / r) * (1 + firstCoefficientError M r) - 2 * M.α / r) =
          (2 * M.α / r) * firstCoefficientError M r by ring]
        rw [mul_assoc, abs_mul, abs_mul, abs_of_pos hS, abs_of_nonneg hF0]
        ring
  rw [hid]
  have hF := displacementMoment_one_toReal_le M r u hG
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hF hS.le) (abs_nonneg _)

/-- The exact second source coefficient is controlled by the lower gyration
bound.  The factor `r^(1-α)` is retained, including when it grows. -/
theorem secondSourceCoefficient_le_scaled_gyration {r C b : ℝ} (hr : 0 < r)
    (hβ : 0 < (M.betaCrit : ℝ)) (hC : 0 ≤ C) (hb : 0 < b)
    (u : Fin M.d → ℝ)
    (hI : M2.DirectionalCovariance.sourceBallMoment M.S u ≤ C * I58.uNormSq u)
    (hlower : b * r ^ (2 * M.α) ≤ (M2.gyrationMoment M r).toReal) :
    (M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) *
        M2.DirectionalCovariance.sourceBallMoment M.S u ≤
      ((M.α ^ 2 / (M.betaCrit : ℝ)) * C / b) * I58.uNormSq u *
        ((M2.gyrationMoment M r).toReal * r ^ (1 - M.α)) := by
  have hA : 0 ≤ M.α ^ 2 / (M.betaCrit : ℝ) := div_nonneg (sq_nonneg _) hβ.le
  have hpow : r ^ (2 * M.α) * r ^ (1 - M.α) = r ^ (M.α + 1) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have hscaled : r ^ (M.α + 1) ≤
      (M2.gyrationMoment M r).toReal * r ^ (1 - M.α) / b := by
    rw [← hpow]
    apply (le_div_iff₀ hb).2
    calc
      r ^ (2 * M.α) * r ^ (1 - M.α) * b =
          (b * r ^ (2 * M.α)) * r ^ (1 - M.α) := by ring
      _ ≤ (M2.gyrationMoment M r).toReal * r ^ (1 - M.α) :=
        mul_le_mul_of_nonneg_right hlower (Real.rpow_nonneg hr.le _)
  calc
    (M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) *
        M2.DirectionalCovariance.sourceBallMoment M.S u ≤
        (M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) * (C * I58.uNormSq u) := by
      exact mul_le_mul_of_nonneg_left hI
        (mul_nonneg hA (Real.rpow_nonneg hr.le _))
    _ = ((M.α ^ 2 / (M.betaCrit : ℝ)) * C) * I58.uNormSq u * r ^ (M.α + 1) := by
      ring
    _ ≤ ((M.α ^ 2 / (M.betaCrit : ℝ)) * C) * I58.uNormSq u *
        ((M2.gyrationMoment M r).toReal * r ^ (1 - M.α) / b) := by
      apply mul_le_mul_of_nonneg_left hscaled
      exact mul_nonneg (mul_nonneg hA hC) (I58.uNormSq_nonneg u)
    _ = ((M.α ^ 2 / (M.betaCrit : ℝ)) * C / b) * I58.uNormSq u *
        ((M2.gyrationMoment M r).toReal * r ^ (1 - M.α)) := by ring

/-- Second coefficient-replacement error, with its complete gyration scale. -/
theorem abs_secondCoefficient_replacement_le {r C b : ℝ} (hr : 0 < r)
    (hβ : 0 < (M.betaCrit : ℝ)) (hC : 0 ≤ C) (hb : 0 < b)
    {u : Fin M.d → ℝ} (hu : u ≠ 0)
    (hI : M2.DirectionalCovariance.sourceBallMoment M.S u ≤ C * I58.uNormSq u)
    (hlower : b * r ^ (2 * M.α) ≤ (M2.gyrationMoment M r).toReal) :
    |(M.betaCrit : ℝ) * |deriv M.K r| *
        ((M.cutMoment 1 r).toReal ^ 2 *
          ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2) -
        (M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) *
          M2.DirectionalCovariance.sourceBallMoment M.S u| ≤
      (((M.α ^ 2 / (M.betaCrit : ℝ)) * C / b) * I58.uNormSq u *
        ((M2.gyrationMoment M r).toReal * r ^ (1 - M.α))) *
        |secondCoefficientError M u r| := by
  have hIpos : 0 < M2.DirectionalCovariance.sourceBallMoment M.S u :=
    M2.DirectionalCovariance.sourceBallMoment_pos M.S (by have hd := M.hd; omega) hu
  have hS : 0 < (M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) *
      M2.DirectionalCovariance.sourceBallMoment M.S u := by
    exact mul_pos (mul_pos (div_pos (sq_pos_of_pos M.hα) hβ)
      (Real.rpow_pos_of_pos hr _)) hIpos
  have hfac := second_rawCoefficient_factorization M hr hβ hu
  have hid :
      |(M.betaCrit : ℝ) * |deriv M.K r| *
          ((M.cutMoment 1 r).toReal ^ 2 *
            ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2) -
          (M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) *
            M2.DirectionalCovariance.sourceBallMoment M.S u| =
        ((M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) *
          M2.DirectionalCovariance.sourceBallMoment M.S u) *
          |secondCoefficientError M u r| := by
    rw [hfac]
    rw [show (M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) *
        M2.DirectionalCovariance.sourceBallMoment M.S u * (1 + secondCoefficientError M u r) -
        (M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) *
          M2.DirectionalCovariance.sourceBallMoment M.S u =
        ((M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) *
          M2.DirectionalCovariance.sourceBallMoment M.S u) * secondCoefficientError M u r by ring]
    rw [abs_mul, abs_of_pos hS]
  rw [hid]
  have hscale := secondSourceCoefficient_le_scaled_gyration M hr hβ hC hb u hI hlower
  exact mul_le_mul_of_nonneg_right hscale (abs_nonneg _)

/-- The quadratic Riemann ratio error is genuinely `O(1/r)`, with no rate
inferred from convergence. -/
theorem exists_riemannRatioError_bound {u : Fin M.d → ℝ} (hu : u ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in atTop,
      |riemannRatioError M u r| ≤ C * r⁻¹ := by
  have hd : 0 < M.d := by have h := M.hd; omega
  have hI : 0 < M2.DirectionalCovariance.sourceBallMoment M.S u :=
    M2.DirectionalCovariance.sourceBallMoment_pos M.S hd hu
  obtain ⟨K, hK, hbound⟩ :=
    M.S.toLatticeBallRiemann.latticeBall_wmono_sub_scaledIntegral_isBigO hd u 1
  have hset (r : ℝ) :
      M.S.toLatticeBallRiemann.ballFinset hd r = (M.finite_ball r).toFinset := by
    ext y
    simp only [I518.SourceModelData.mem_riemannBallFinset_iff_mem_ball,
      Set.Finite.mem_toFinset]
  have hsum (r : ℝ) :
      (∑ y ∈ M.S.toLatticeBallRiemann.ballFinset hd r,
        LongRangePercolation.LatticeBallRiemann.SourceNormData.wmono u 1
          (LongRangePercolation.LatticeBallRiemann.toReal y)) =
        ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2 := by
    rw [hset]
    apply Finset.sum_congr rfl
    intro y hy
    simp [LongRangePercolation.LatticeBallRiemann.SourceNormData.wmono, M2.dot,
      I58Covariance.SourceModelData.dotR_eq_M2_dot, toVec]
  have hint : I518.SourceModelData.sourceBallPow M u 1 =
      M2.DirectionalCovariance.sourceBallMoment M.S u := rfl
  refine ⟨K / M2.DirectionalCovariance.sourceBallMoment M.S u,
    div_nonneg hK hI.le, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 M.S.toLatticeBallRiemann.cubeConst)]
    with r hr
  have hr1 : 1 ≤ r := le_trans (le_max_left _ _) hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hden : 0 < r ^ (M.d + 2) * M2.DirectionalCovariance.sourceBallMoment M.S u :=
    mul_pos (pow_pos hr0 _) hI
  have herr : |(∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2) -
      r ^ (M.d + 2) * M2.DirectionalCovariance.sourceBallMoment M.S u| ≤
      K * r ^ (M.d + 1) := by
    have hb := hbound r hr
    simp only [hsum, Nat.mul_one] at hb
    change |(∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2) -
      r ^ (M.d + 2) * I518.SourceModelData.sourceBallPow M u 1| ≤
        K * r ^ (M.d + 1) at hb
    simpa only [hint] using hb
  have hid : riemannRatioError M u r =
      ((∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2) -
        r ^ (M.d + 2) * M2.DirectionalCovariance.sourceBallMoment M.S u) /
        (r ^ (M.d + 2) * M2.DirectionalCovariance.sourceBallMoment M.S u) := by
    unfold riemannRatioError
    field_simp
  rw [hid, abs_div, abs_of_pos hden]
  calc
    |(∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2) -
        r ^ (M.d + 2) * M2.DirectionalCovariance.sourceBallMoment M.S u| /
        (r ^ (M.d + 2) * M2.DirectionalCovariance.sourceBallMoment M.S u) ≤
        (K * r ^ (M.d + 1)) /
          (r ^ (M.d + 2) * M2.DirectionalCovariance.sourceBallMoment M.S u) :=
      div_le_div_of_nonneg_right herr hden.le
    _ = (K / M2.DirectionalCovariance.sourceBallMoment M.S u) * r⁻¹ := by
      rw [show M.d + 2 = M.d + 1 + 1 by omega, pow_succ]
      field_simp
      ring

/-- The first normalization error tends to zero from the actual first-moment
ratio and the model's standardization limit. -/
theorem tendsto_firstCoefficientError
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) :
    Tendsto (firstCoefficientError M) atTop (𝓝 0) := by
  have hH := M.p2H_tendsto_zero_of_hP hP
  have hE := PivotFlux.tendsto_cutE0 M
  have hA : Tendsto (fun r => 1 - PivotFlux.cutE0 M r) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hE
  have hB : Tendsto (fun r => 1 + M.p2H r) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hH
  have h := (hA.mul hB).sub_const 1
  unfold firstCoefficientError
  simpa using h

/-- The Riemann ratio error tends to zero, independently of any rate claim. -/
theorem tendsto_riemannRatioError {u : Fin M.d → ℝ} (hu : u ≠ 0) :
    Tendsto (riemannRatioError M u) atTop (𝓝 0) := by
  have hQ := I513.NormalizedAssembly.SourceModelData.tendsto_finiteBall_dotR_div_pow_mul_sourceBallMoment M hu
  have h := hQ.sub_const 1
  unfold riemannRatioError
  simpa using h

/-- The second normalization error tends to zero for every nonzero direction.
No polynomial or logarithmic rate follows from this theorem alone. -/
theorem tendsto_secondCoefficientError
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    {u : Fin M.d → ℝ} (hu : u ≠ 0) :
    Tendsto (secondCoefficientError M u) atTop (𝓝 0) := by
  have hδ := (kernelError_isLogErrorFunction M).2
  have hH := M.p2H_tendsto_zero_of_hP hP
  have hR := tendsto_riemannRatioError M hu
  have hA : Tendsto (fun r => 1 + kernelError M r) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hδ
  have hB : Tendsto (fun r => 1 + M.p2H r) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hH
  have hC : Tendsto (fun r => 1 + riemannRatioError M u r) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hR
  have h := ((hA.mul (hB.pow 2)).mul hC).sub_const 1
  unfold secondCoefficientError
  simpa using h

/-- Eventual replacement of both raw leading terms, with the two exact error
functions and their correct gyration scales. -/
theorem exists_coefficient_replacement_bound
    (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    {u : Fin M.d → ℝ} (hu : u ≠ 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ r : ℝ in atTop,
      |(M.betaCrit : ℝ) * |deriv M.K r| * rawLeading M u r - sourceLeading M u r| ≤
        ((2 * M.α / r) * (I58.uNormSq u * (M2.gyrationMoment M r).toReal)) *
          |firstCoefficientError M r| +
        (D * I58.uNormSq u * ((M2.gyrationMoment M r).toReal * r ^ (1 - M.α))) *
          |secondCoefficientError M u r| := by
  have hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) := by
    simpa only [SourceModelData.cutMassReal] using
      I512.tendsto_cutMassReal_ratio_of_HD23 M hreg hsub htop
  have hβ0 : (M.betaCrit : ℝ) ≠ 0 := M.betaCrit_coe_ne_zero_of_hP hP
  have hβ : 0 < (M.betaCrit : ℝ) := M.betaCrit_coe_pos hβ0
  obtain ⟨C, hC, hI⟩ := exists_sourceBallMoment_le M u
  obtain ⟨b, r₀, hb, hr₀, hlower⟩ :=
    I513.CrossTerms.SourceModelData.exists_gyrationMoment_twoAlpha_lower M hreg hP
  let D : ℝ := (M.α ^ 2 / (M.betaCrit : ℝ)) * C / b
  have hD : 0 ≤ D := by
    dsimp [D]
    exact div_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) hβ.le) hC) hb.le
  refine ⟨D, hD, ?_⟩
  filter_upwards [eventually_ge_atTop r₀] with r hr
  have hr1 : 1 ≤ r := hr₀.trans hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hG := I513.SecondExpectation.SourceModelData.gyrationMoment_ne_top_of_asymptotic
    M hP r hr0.le
  have hreal : b * r ^ (2 * M.α) ≤ (M2.gyrationMoment M r).toReal := by
    have hb0 : 0 ≤ b * r ^ (2 * M.α) :=
      mul_nonneg hb.le (Real.rpow_nonneg hr0.le _)
    have h := ENNReal.toReal_mono hG (hlower r hr)
    rwa [ENNReal.toReal_ofReal hb0] at h
  have hfirst := abs_firstCoefficient_replacement_le M hr0 hβ u hG
  have hsecond := abs_secondCoefficient_replacement_le M hr0 hβ hC hb hu hI hreal
  unfold rawLeading sourceLeading
  calc
    |(M.betaCrit : ℝ) * |deriv M.K r| *
        (2 * ((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal *
            (M2.displacementMoment M 1 r u).toReal +
          (M.cutMoment 1 r).toReal ^ 2 *
            ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2) -
        ((2 * M.α / r) * (M2.displacementMoment M 1 r u).toReal +
          (M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) *
            M2.DirectionalCovariance.sourceBallMoment M.S u)| =
        |((M.betaCrit : ℝ) * |deriv M.K r| *
          ((2 * ((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal) *
            (M2.displacementMoment M 1 r u).toReal) -
          (2 * M.α / r) * (M2.displacementMoment M 1 r u).toReal) +
        ((M.betaCrit : ℝ) * |deriv M.K r| *
          ((M.cutMoment 1 r).toReal ^ 2 *
            ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2) -
          (M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) *
            M2.DirectionalCovariance.sourceBallMoment M.S u)| := by
              congr 1
              ring
    _ ≤ |(M.betaCrit : ℝ) * |deriv M.K r| *
          ((2 * ((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal) *
            (M2.displacementMoment M 1 r u).toReal) -
          (2 * M.α / r) * (M2.displacementMoment M 1 r u).toReal| +
        |(M.betaCrit : ℝ) * |deriv M.K r| *
          ((M.cutMoment 1 r).toReal ^ 2 *
            ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2) -
          (M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) *
            M2.DirectionalCovariance.sourceBallMoment M.S u| := abs_add_le _ _
    _ ≤ ((2 * M.α / r) * (I58.uNormSq u * (M2.gyrationMoment M r).toReal)) *
          |firstCoefficientError M r| +
        (((M.α ^ 2 / (M.betaCrit : ℝ)) * C / b) * I58.uNormSq u *
          ((M2.gyrationMoment M r).toReal * r ^ (1 - M.α))) *
          |secondCoefficientError M u r| := add_le_add hfirst hsecond
    _ = ((2 * M.α / r) * (I58.uNormSq u * (M2.gyrationMoment M r).toReal)) *
          |firstCoefficientError M r| +
        (D * I58.uNormSq u * ((M2.gyrationMoment M r).toReal * r ^ (1 - M.α))) *
          |secondCoefficientError M u r| := rfl

/-- The complete literal bracket against the source leading sum for a nonzero
direction.  This is intentionally an explicit-error theorem, not the unproved
uniform `O((log r)^(-2))` coefficient replacement. -/
theorem exists_sourceLeading_explicit_error_of_ne_zero
    (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    {u : Fin M.d → ℝ} (hu : u ≠ 0) :
    ∃ C D : ℝ, 0 < C ∧ 0 ≤ D ∧ ∀ᶠ r : ℝ in atTop,
      |(M.betaCrit : ℝ) * |deriv M.K r| * fourTermBracket M u r -
        sourceLeading M u r| ≤
        C * I58.uNormSq u * ((M2.gyrationMoment M r).toReal *
          (r ^ (-1 : ℝ) * (Real.log r) ^ (-2 : ℝ))) +
        ((2 * M.α / r) * (I58.uNormSq u * (M2.gyrationMoment M r).toReal)) *
          |firstCoefficientError M r| +
        (D * I58.uNormSq u * ((M2.gyrationMoment M r).toReal * r ^ (1 - M.α))) *
          |secondCoefficientError M u r| := by
  obtain ⟨C, hC, hraw₀⟩ :=
    I513.NormalizedAssembly.SourceModelData.exists_betaAbsDeriv_mul_sourceBall_four_sub_i58_leading_sourceError
      M hreg hsub htop u
  have hraw : ∀ᶠ r : ℝ in atTop,
      ((M.betaCrit : ℝ) * |deriv M.K r|) *
        |fourTermBracket M u r - rawLeading M u r| ≤
        C * I58.uNormSq u * ((M2.gyrationMoment M r).toReal *
          (r ^ (-1 : ℝ) * (Real.log r) ^ (-2 : ℝ))) := by
    simpa only [fourTermBracket, rawLeading] using hraw₀
  obtain ⟨D, hD, hcoeff⟩ := exists_coefficient_replacement_bound M hreg hsub htop hu
  refine ⟨C, D, hC, hD, ?_⟩
  filter_upwards [hraw, hcoeff] with r hr hc
  have hκ : 0 ≤ (M.betaCrit : ℝ) * |deriv M.K r| :=
    mul_nonneg (by positivity) (abs_nonneg _)
  calc
    |(M.betaCrit : ℝ) * |deriv M.K r| * fourTermBracket M u r -
        sourceLeading M u r| =
        |((M.betaCrit : ℝ) * |deriv M.K r|) *
            (fourTermBracket M u r - rawLeading M u r) +
          ((M.betaCrit : ℝ) * |deriv M.K r| * rawLeading M u r -
            sourceLeading M u r)| := by
              congr 1
              ring
    _ ≤ |((M.betaCrit : ℝ) * |deriv M.K r|) *
          (fourTermBracket M u r - rawLeading M u r)| +
        |(M.betaCrit : ℝ) * |deriv M.K r| * rawLeading M u r -
          sourceLeading M u r| := abs_add_le _ _
    _ = ((M.betaCrit : ℝ) * |deriv M.K r|) *
          |fourTermBracket M u r - rawLeading M u r| +
        |(M.betaCrit : ℝ) * |deriv M.K r| * rawLeading M u r -
          sourceLeading M u r| := by
      rw [abs_mul, abs_of_nonneg hκ]
    _ ≤ C * I58.uNormSq u * ((M2.gyrationMoment M r).toReal *
          (r ^ (-1 : ℝ) * (Real.log r) ^ (-2 : ℝ))) +
        (((2 * M.α / r) * (I58.uNormSq u * (M2.gyrationMoment M r).toReal)) *
          |firstCoefficientError M r| +
        (D * I58.uNormSq u * ((M2.gyrationMoment M r).toReal * r ^ (1 - M.α))) *
          |secondCoefficientError M u r|) := add_le_add hr hc
    _ = C * I58.uNormSq u * ((M2.gyrationMoment M r).toReal *
          (r ^ (-1 : ℝ) * (Real.log r) ^ (-2 : ℝ))) +
        ((2 * M.α / r) * (I58.uNormSq u * (M2.gyrationMoment M r).toReal)) *
          |firstCoefficientError M r| +
        (D * I58.uNormSq u * ((M2.gyrationMoment M r).toReal * r ^ (1 - M.α))) *
          |secondCoefficientError M u r| := by ring

/-- General-direction version.  The zero direction is handled by direct
vanishing of both leading sums, so no degenerate Riemann denominator is used. -/
theorem exists_sourceLeading_explicit_error
    (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (u : Fin M.d → ℝ) :
    ∃ C D : ℝ, 0 < C ∧ 0 ≤ D ∧ ∀ᶠ r : ℝ in atTop,
      |(M.betaCrit : ℝ) * |deriv M.K r| * fourTermBracket M u r -
        sourceLeading M u r| ≤
        C * I58.uNormSq u * ((M2.gyrationMoment M r).toReal *
          (r ^ (-1 : ℝ) * (Real.log r) ^ (-2 : ℝ))) +
        ((2 * M.α / r) * (I58.uNormSq u * (M2.gyrationMoment M r).toReal)) *
          |firstCoefficientError M r| +
        (D * I58.uNormSq u * ((M2.gyrationMoment M r).toReal * r ^ (1 - M.α))) *
          |secondCoefficientError M u r| := by
  by_cases hu : u = 0
  · subst u
    obtain ⟨C, hC, hraw₀⟩ :=
      I513.NormalizedAssembly.SourceModelData.exists_betaAbsDeriv_mul_sourceBall_four_sub_i58_leading_sourceError
        M hreg hsub htop (0 : Fin M.d → ℝ)
    have hraw : ∀ᶠ r : ℝ in atTop,
        ((M.betaCrit : ℝ) * |deriv M.K r|) *
          |fourTermBracket M (0 : Fin M.d → ℝ) r - rawLeading M (0 : Fin M.d → ℝ) r| ≤
          C * I58.uNormSq (0 : Fin M.d → ℝ) * ((M2.gyrationMoment M r).toReal *
            (r ^ (-1 : ℝ) * (Real.log r) ^ (-2 : ℝ))) := by
      simpa only [fourTermBracket, rawLeading] using hraw₀
    refine ⟨C, 0, hC, le_rfl, ?_⟩
    filter_upwards [hraw] with r hr
    have hκ : 0 ≤ (M.betaCrit : ℝ) * |deriv M.K r| :=
      mul_nonneg (by positivity) (abs_nonneg _)
    have hF : (M2.displacementMoment M 1 r (0 : Fin M.d → ℝ)).toReal = 0 := by
      rw [M2.displacementMoment_eq_tsum]
      simp [M2.dot]
    have hR : rawLeading M (0 : Fin M.d → ℝ) r = 0 := by
      simp [rawLeading, hF, dotR]
    have hS : sourceLeading M (0 : Fin M.d → ℝ) r = 0 := by
      simp [sourceLeading, hF, M2.DirectionalCovariance.sourceBallMoment, M2.dot]
    have hu0 : I58.uNormSq (0 : Fin M.d → ℝ) = 0 := by simp [I58.uNormSq]
    simp only [hu0, zero_mul, mul_zero, add_zero] at hr ⊢
    simpa only [hR, hS, sub_zero, abs_mul, abs_of_nonneg hκ] using hr
  · exact exists_sourceLeading_explicit_error_of_ne_zero M hreg hsub htop hu

/-- Genuine a.e. derivative form of the explicit source error on arbitrary
compact positive tail windows.  No every-radius or attained-corner derivative
is asserted. -/
theorem exists_compact_tail_ae_hasDerivAt_sourceError
    (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (A : ℕ → Finset M.V) (hAmono : Monotone A) (hA : ∀ x : M.V, ∃ n, x ∈ A n)
    (S : ℕ → Finset (Sym2 M.V)) (hSmono : Monotone S)
    (hS : ∀ e : Sym2 M.V, ∃ n, e ∈ S n) (u : Fin M.d → ℝ) :
    ∃ R C D : ℝ, 1 ≤ R ∧ 0 < C ∧ 0 ≤ D ∧
      ∀ {I : Set ℝ} {a b c : ℝ}, (∀ r ∈ I, R ≤ r) →
      (∀ r ∈ I, r ≤ c) → Set.uIcc a b ⊆ I → a ≤ b → b < c →
      ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo a b →
        HasDerivAt (fun r => (M2.displacementMoment M 1 r u).toReal)
          ((M.betaCrit : ℝ) * |deriv M.K x| * fourTermBracket M u x) x ∧
        |deriv (fun r => (M2.displacementMoment M 1 r u).toReal) x -
          sourceLeading M u x| ≤ sourceError C D M u x := by
  have hβR : 0 < (M.betaCrit : ℝ) :=
    PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hβ : 0 < M.betaCrit := by exact_mod_cast hβR
  obtain ⟨R₀, hR₀1, hKneg, hreview⟩ :=
    I58FinalReview.Orchestration.SourceModelData.exists_ac_and_ae_normalized_secondDisplacementMoment_i58_of_subcritical_first
      M hβ hsub
  obtain ⟨C, D, hC, hD, hbound⟩ :=
    exists_sourceLeading_explicit_error M hreg hsub htop u
  obtain ⟨N, hN⟩ := eventually_atTop.1 hbound
  let R : ℝ := max R₀ N
  have hR : 1 ≤ R := le_trans hR₀1 (le_max_left _ _)
  refine ⟨R, C, D, hR, hC, hD, ?_⟩
  intro I a b c hRI hIc hsubI hab hbc
  have hRI₀ : ∀ r ∈ I, R₀ ≤ r := by
    intro r hr
    exact le_trans (le_max_left _ _) (hRI r hr)
  rcases hreview hRI₀ hIc hsubI A hAmono hA S hSmono hS u hab hbc with
    ⟨hAC, hInt, hFTC, C₀, hC₀, hCle, hDer⟩
  filter_upwards [hDer] with x hx
  intro hxab
  have hxI : x ∈ I := hsubI (Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hxab))
  have hxN : N ≤ x := le_trans (le_max_right _ _) (hRI x hxI)
  have hder : HasDerivAt (fun r => (M2.displacementMoment M 1 r u).toReal)
      ((M.betaCrit : ℝ) * |deriv M.K x| * fourTermBracket M u x) x := by
    simpa only [fourTermBracket] using (hx hxab).2.1
  refine ⟨hder, ?_⟩
  rw [hder.deriv]
  simpa only [sourceError] using hN x hxN

end SourceModelData
end PercLib.CriticalLRP.Orchestration.I513.CoefficientAssembly

end
