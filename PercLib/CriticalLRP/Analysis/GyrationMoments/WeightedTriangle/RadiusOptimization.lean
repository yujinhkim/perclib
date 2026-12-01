/-
Accepted and independently rebuilt from Ultramath `smx52mqyn`, member `m3`.
Production review base `2aa944bc412e387592af74a505c0c93eb3896598`;
reviewed scratch source `.ultramath/smx52mqyn/m3/RadiusOptimization.lean`.

-/

module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.NearEight
public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.AdapterSeven
public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.Shifted.Basic
public import PercLib.CriticalLRP.Analysis.SecondMomentCase1.Source.Main

/-!
# Radius optimization for the Case-2 weighted triangle

This module specializes the finite-radius near/far estimates at
`R = 2 * r ^ (α / 2)`.  The factor `2` and the explicitly retained hypothesis
`2 ≤ α` prove the source side condition `2 * r ≤ R` for every `r ≥ 2`.
The cutoff first moment is compared only through a supplied, source-compatible
power upper bound; no moment finiteness is inferred from the model alone.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false

@[expose] public section

open scoped ENNReal BigOperators Topology

namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv Filter

/-- The constant-scaled source radius satisfies `2r ≤ R` when `2 ≤ α`. -/
theorem two_mul_le_two_mul_rpow_div_two {r α : ℝ} (hr : 1 ≤ r) (hα : 2 ≤ α) :
    2 * r ≤ 2 * r ^ (α / 2) := by
  have h : r ^ (1 : ℝ) ≤ r ^ (α / 2) :=
    Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  simpa only [Real.rpow_one] using mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)

/-- Logarithm of the constant-scaled optimization radius. -/
theorem log_two_mul_rpow_div_two {r α : ℝ} (hr : 0 < r) :
    Real.log (2 * r ^ (α / 2)) = Real.log 2 + (α / 2) * Real.log r := by
  rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hr _).ne', Real.log_rpow hr]

/-- Convert the logarithm of `2r^(α/2)` to the logarithm of `r`, without
identifying either shifted or unshifted logarithms. -/
theorem one_add_log_two_mul_rpow_div_two_le {r α : ℝ}
    (hr : 2 ≤ r) (hα : 2 ≤ α) :
    1 + Real.log (2 * r ^ (α / 2)) ≤ (2 + α / 2) * (1 + Real.log r) := by
  have hr0 : 0 < r := by linarith
  have hlogr : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  have h2a : 0 ≤ 2 + α / 2 := by positivity
  rw [log_two_mul_rpow_div_two hr0]
  nlinarith [Real.log_two_lt_d9, mul_nonneg h2a hlogr]

/-- At `r ≥ 2`, `1 + log r ≤ 3 log r`, using `log 2 > 1/2`. -/
theorem one_add_log_le_three_mul_log {r : ℝ} (hr : 2 ≤ r) :
    1 + Real.log r ≤ 3 * Real.log r := by
  have hmono : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr
  nlinarith [Real.log_two_gt_d9]

/-- Exact power balance at the optimized radius.  No exponent relation is
assumed; the remaining exponent is displayed explicitly. -/
theorem two_mul_rpow_div_two_rpow_neg_mul_rpow {r α e : ℝ} (hr : 0 < r) :
    (2 * r ^ (α / 2)) ^ (-e) * r ^ α =
      2 ^ (-e) * r ^ (α - e * (α / 2)) := by
  calc
    (2 * r ^ (α / 2)) ^ (-e) * r ^ α =
        (2 ^ (-e) * r ^ ((α / 2) * (-e))) * r ^ α := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hr.le _),
        ← Real.rpow_mul hr.le]
    _ = 2 ^ (-e) * (r ^ ((α / 2) * (-e)) * r ^ α) := by ring
    _ = 2 ^ (-e) * r ^ ((α / 2) * (-e) + α) := by
      rw [Real.rpow_add hr]
    _ = 2 ^ (-e) * r ^ (α - e * (α / 2)) := by
      congr 2
      ring

/-- Dimension seven: the scaled source radius balances the near term and the
far term at order `r^(α/2)`.  The first-moment comparison is an explicit
source-data hypothesis, not a finiteness or asymptotic assertion manufactured
from the weighted-triangle bound. -/
theorem weightedTriangleX_le_seven_optimized_sourceBall
    (M : SourceModelData) (hd : M.d = 7) {C C₁ : ℝ} (hC : 1 ≤ C) (hC₁ : 0 < C₁)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (hα : 2 ≤ M.α)
    (r : ℝ) (z : M.V) (hr : 2 ≤ r) (hz : z ∈ M.ball r)
    (hm : M.cutMoment 1 r ≤ ENNReal.ofReal (C₁ * r ^ M.α)) :
    weightedTriangleX M r z ≤ ENNReal.ofReal
      ((2 * case2NearConst M C * CriticalLRPConv.ballShellConst 7 1 0 *
          (5 / 4 + 1 / (2 * srcLowerUnit M.S)) +
        7 * case2TwoConst M C * (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 * C₁ *
          2 ^ (-1 : ℝ)) * r ^ (M.α / 2)) := by
  have hr0 : 0 < r := by linarith
  have hR : 2 * r ≤ 2 * r ^ (M.α / 2) :=
    two_mul_le_two_mul_rpow_div_two (by linarith) hα
  have hbase := weightedTriangleX_le_seven_near_eval_add_far_sourceBall
    M hd hC hHD r (2 * r ^ (M.α / 2)) z hr hR hz
  refine hbase.trans ?_
  have hN : 0 ≤ case2NearConst M C := case2NearConst_nonneg M (by omega) hC
  have hK₂ : 0 ≤ case2TwoConst M C := case2TwoConst_nonneg M (by omega) hC
  have hK : 0 ≤ CriticalLRPConv.ballShellConst 7 1 0 :=
    CriticalLRPConv.ballShellConst_nonneg (by norm_num) (by norm_num) (by norm_num)
  have hsrc : 0 < srcLowerUnit M.S := srcLowerUnit_pos M.S M.hd
  have hA : 0 ≤ 5 / 4 + 1 / (2 * srcLowerUnit M.S) := by positivity
  have hF : 0 ≤ case2FarConst M C (1 / (2 * srcLowerUnit M.S))
      (2 * r ^ (M.α / 2)) := by
    unfold case2FarConst
    positivity
  have hfarformula : case2FarConst M C (1 / (2 * srcLowerUnit M.S))
      (2 * r ^ (M.α / 2)) =
        7 * case2TwoConst M C * (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 *
          (2 * r ^ (M.α / 2)) ^ (-1 : ℝ) := by
    simp only [case2FarConst, hd, Nat.cast_ofNat]
    norm_num
  have hpow := two_mul_rpow_div_two_rpow_neg_mul_rpow
    (r := r) (α := M.α) (e := 1) hr0
  rw [show M.α - 1 * (M.α / 2) = M.α / 2 by ring] at hpow
  calc
    ENNReal.ofReal (case2NearConst M C) * ENNReal.ofReal
          (CriticalLRPConv.ballShellConst 7 1 0 *
            (5 / 4 + 1 / (2 * srcLowerUnit M.S)) * (2 * r ^ (M.α / 2))) +
        ENNReal.ofReal (case2FarConst M C (1 / (2 * srcLowerUnit M.S))
          (2 * r ^ (M.α / 2))) * M.cutMoment 1 r ≤
      ENNReal.ofReal (case2NearConst M C) * ENNReal.ofReal
          (CriticalLRPConv.ballShellConst 7 1 0 *
            (5 / 4 + 1 / (2 * srcLowerUnit M.S)) * (2 * r ^ (M.α / 2))) +
        ENNReal.ofReal (case2FarConst M C (1 / (2 * srcLowerUnit M.S))
          (2 * r ^ (M.α / 2))) * ENNReal.ofReal (C₁ * r ^ M.α) := by
      exact add_le_add le_rfl (mul_le_mul le_rfl hm bot_le bot_le)
    _ = ENNReal.ofReal (case2NearConst M C *
          (CriticalLRPConv.ballShellConst 7 1 0 *
            (5 / 4 + 1 / (2 * srcLowerUnit M.S)) * (2 * r ^ (M.α / 2)))) +
        ENNReal.ofReal (case2FarConst M C (1 / (2 * srcLowerUnit M.S))
          (2 * r ^ (M.α / 2)) * (C₁ * r ^ M.α)) := by
      rw [ENNReal.ofReal_mul hN, ENNReal.ofReal_mul hF]
    _ = ENNReal.ofReal
      ((2 * case2NearConst M C * CriticalLRPConv.ballShellConst 7 1 0 *
          (5 / 4 + 1 / (2 * srcLowerUnit M.S)) +
        7 * case2TwoConst M C * (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 * C₁ *
          2 ^ (-1 : ℝ)) * r ^ (M.α / 2)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), hfarformula]
      congr 1
      calc
        case2NearConst M C * (CriticalLRPConv.ballShellConst 7 1 0 *
            (5 / 4 + 1 / (2 * srcLowerUnit M.S)) * (2 * r ^ (M.α / 2))) +
            7 * case2TwoConst M C * (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 *
              (2 * r ^ (M.α / 2)) ^ (-1 : ℝ) * (C₁ * r ^ M.α) =
          case2NearConst M C * (CriticalLRPConv.ballShellConst 7 1 0 *
            (5 / 4 + 1 / (2 * srcLowerUnit M.S)) * (2 * r ^ (M.α / 2))) +
            (7 * case2TwoConst M C * (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 * C₁) *
              ((2 * r ^ (M.α / 2)) ^ (-1 : ℝ) * r ^ M.α) := by ring
        _ = _ := by rw [hpow]; ring

/-- Dimension eight: at the same scaled source radius the near estimate and
the exact first-moment comparison give an explicit constant times `log r`.
The proof uses comparisons of logarithms; it never asserts equality of
`log (2r^(α/2))` with `log r`. -/
theorem weightedTriangleX_le_eight_optimized_sourceBall
    (M : SourceModelData) (hd : M.d = 8) {C C₁ : ℝ} (hC : 1 ≤ C) (hC₁ : 0 < C₁)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (hα : 2 ≤ M.α)
    (r : ℝ) (z : M.V) (hr : 2 ≤ r) (hz : z ∈ M.ball r)
    (hm : M.cutMoment 1 r ≤ ENNReal.ofReal (C₁ * r ^ M.α)) :
    weightedTriangleX M r z ≤ ENNReal.ofReal
      ((3 * case2NearConst M C *
          (1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
            (1 + 1 / (2 * srcLowerUnit M.S))) * (2 + M.α / 2) +
        2 * (8 * case2TwoConst M C * (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 * C₁ *
          2 ^ (-2 : ℝ))) * Real.log r) := by
  have hr0 : 0 < r := by linarith
  have hlogr : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  have hR : 2 * r ≤ 2 * r ^ (M.α / 2) :=
    two_mul_le_two_mul_rpow_div_two (by linarith) hα
  have hbase := weightedTriangleX_le_eight_near_eval_add_far_sourceBall
    M hd hC hHD r (2 * r ^ (M.α / 2)) z hr hR hz
  refine hbase.trans ?_
  have hN : 0 ≤ case2NearConst M C := case2NearConst_nonneg M (by omega) hC
  have hK₂ : 0 ≤ case2TwoConst M C := case2TwoConst_nonneg M (by omega) hC
  have hsrc : 0 < srcLowerUnit M.S := srcLowerUnit_pos M.S M.hd
  have hA : 0 ≤ 1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
      (1 + 1 / (2 * srcLowerUnit M.S)) := by positivity
  have hF : 0 ≤ case2FarConst M C (1 / (2 * srcLowerUnit M.S))
      (2 * r ^ (M.α / 2)) := by
    unfold case2FarConst
    positivity
  have hfarformula : case2FarConst M C (1 / (2 * srcLowerUnit M.S))
      (2 * r ^ (M.α / 2)) =
        8 * case2TwoConst M C * (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 *
          (2 * r ^ (M.α / 2)) ^ (-2 : ℝ) := by
    simp only [case2FarConst, hd, Nat.cast_ofNat]
    norm_num
  have hpow := two_mul_rpow_div_two_rpow_neg_mul_rpow
    (r := r) (α := M.α) (e := 2) hr0
  rw [show M.α - 2 * (M.α / 2) = 0 by ring, Real.rpow_zero] at hpow
  have hlog := one_add_log_two_mul_rpow_div_two_le (r := r) (α := M.α) hr hα
  have hlog3 := one_add_log_le_three_mul_log hr
  have hmono : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr
  have hone_log : (1 : ℝ) ≤ 2 * Real.log r := by
    nlinarith [Real.log_two_gt_d9]
  have hNC : 0 ≤ case2NearConst M C *
      (1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
        (1 + 1 / (2 * srcLowerUnit M.S))) * (2 + M.α / 2) := by positivity
  have hFC : 0 ≤ 8 * case2TwoConst M C *
      (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 * C₁ * 2 ^ (-2 : ℝ) := by positivity
  calc
    ENNReal.ofReal (case2NearConst M C) * ENNReal.ofReal
          ((1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
            (1 + 1 / (2 * srcLowerUnit M.S))) *
            (1 + Real.log (2 * r ^ (M.α / 2)))) +
        ENNReal.ofReal (case2FarConst M C (1 / (2 * srcLowerUnit M.S))
          (2 * r ^ (M.α / 2))) * M.cutMoment 1 r ≤
      ENNReal.ofReal (case2NearConst M C) * ENNReal.ofReal
          ((1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
            (1 + 1 / (2 * srcLowerUnit M.S))) *
            (1 + Real.log (2 * r ^ (M.α / 2)))) +
        ENNReal.ofReal (case2FarConst M C (1 / (2 * srcLowerUnit M.S))
          (2 * r ^ (M.α / 2))) * ENNReal.ofReal (C₁ * r ^ M.α) := by
      exact add_le_add le_rfl (mul_le_mul le_rfl hm bot_le bot_le)
    _ = ENNReal.ofReal (case2NearConst M C *
          ((1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
            (1 + 1 / (2 * srcLowerUnit M.S))) *
            (1 + Real.log (2 * r ^ (M.α / 2))))) +
        ENNReal.ofReal (case2FarConst M C (1 / (2 * srcLowerUnit M.S))
          (2 * r ^ (M.α / 2)) * (C₁ * r ^ M.α)) := by
      rw [ENNReal.ofReal_mul hN, ENNReal.ofReal_mul hF]
    _ = ENNReal.ofReal (case2NearConst M C *
          ((1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
            (1 + 1 / (2 * srcLowerUnit M.S))) *
            (1 + Real.log (2 * r ^ (M.α / 2))))) +
        ENNReal.ofReal (8 * case2TwoConst M C *
          (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 * C₁ * 2 ^ (-2 : ℝ)) := by
      congr 1
      rw [hfarformula]
      congr 1
      calc
        8 * case2TwoConst M C * (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 *
            (2 * r ^ (M.α / 2)) ^ (-2 : ℝ) * (C₁ * r ^ M.α) =
          (8 * case2TwoConst M C * (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 * C₁) *
            ((2 * r ^ (M.α / 2)) ^ (-2 : ℝ) * r ^ M.α) := by ring
        _ = _ := by rw [hpow]; ring
    _ ≤ ENNReal.ofReal (case2NearConst M C *
          (1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
            (1 + 1 / (2 * srcLowerUnit M.S))) * (2 + M.α / 2) *
            (1 + Real.log r)) +
        ENNReal.ofReal (8 * case2TwoConst M C *
          (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 * C₁ * 2 ^ (-2 : ℝ)) := by
      apply add_le_add _ le_rfl
      apply ENNReal.ofReal_le_ofReal
      calc
        case2NearConst M C * ((1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
            (1 + 1 / (2 * srcLowerUnit M.S))) *
            (1 + Real.log (2 * r ^ (M.α / 2)))) =
          (case2NearConst M C * (1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
            (1 + 1 / (2 * srcLowerUnit M.S)))) *
            (1 + Real.log (2 * r ^ (M.α / 2))) := by ring
        _ ≤ (case2NearConst M C * (1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
            (1 + 1 / (2 * srcLowerUnit M.S)))) *
            ((2 + M.α / 2) * (1 + Real.log r)) :=
          mul_le_mul_of_nonneg_left hlog (mul_nonneg hN hA)
        _ = _ := by ring
    _ = ENNReal.ofReal (case2NearConst M C *
          (1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
            (1 + 1 / (2 * srcLowerUnit M.S))) * (2 + M.α / 2) *
            (1 + Real.log r) +
          8 * case2TwoConst M C * (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 * C₁ *
            2 ^ (-2 : ℝ)) := by
      rw [ENNReal.ofReal_add (by positivity) hFC]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        case2NearConst M C * (1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
            (1 + 1 / (2 * srcLowerUnit M.S))) * (2 + M.α / 2) *
            (1 + Real.log r) +
            8 * case2TwoConst M C * (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 * C₁ *
              2 ^ (-2 : ℝ) ≤
          (case2NearConst M C * (1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
            (1 + 1 / (2 * srcLowerUnit M.S))) * (2 + M.α / 2)) *
            (3 * Real.log r) +
            8 * case2TwoConst M C * (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 * C₁ *
              2 ^ (-2 : ℝ) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hlog3 hNC) le_rfl
        _ ≤ (case2NearConst M C * (1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
            (1 + 1 / (2 * srcLowerUnit M.S))) * (2 + M.α / 2)) *
            (3 * Real.log r) +
            (2 * (8 * case2TwoConst M C *
              (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 * C₁ * 2 ^ (-2 : ℝ))) *
              Real.log r := by
          have hfarlog : 8 * case2TwoConst M C *
              (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 * C₁ * 2 ^ (-2 : ℝ) ≤
              (2 * (8 * case2TwoConst M C *
                (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 * C₁ * 2 ^ (-2 : ℝ))) *
                Real.log r := by
            have hp := mul_nonneg hFC
              (show 0 ≤ 2 * Real.log r - 1 by linarith)
            nlinarith
          linarith
        _ = _ := by ring

/-- The exact shifted weighted triangle inherits the optimized power bound by production’s affine reindexing equality. -/
theorem shiftedWeightedTriangleX_le_seven_optimized_sourceBall
    (M : SourceModelData) (hd : M.d = 7) {C C₁ : ℝ} (hC : 1 ≤ C) (hC₁ : 0 < C₁)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (hα : 2 ≤ M.α)
    (r : ℝ) (z : M.V) (hr : 2 ≤ r) (hz : z ∈ M.ball r)
    (hm : M.cutMoment 1 r ≤ ENNReal.ofReal (C₁ * r ^ M.α)) :
    shiftedWeightedTriangleX M r z ≤ ENNReal.ofReal
      ((2 * case2NearConst M C * CriticalLRPConv.ballShellConst 7 1 0 *
          (5 / 4 + 1 / (2 * srcLowerUnit M.S)) +
        7 * case2TwoConst M C * (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 * C₁ *
          2 ^ (-1 : ℝ)) * r ^ (M.α / 2)) := by
  rw [shiftedWeightedTriangleX_eq_weightedTriangleX]
  exact weightedTriangleX_le_seven_optimized_sourceBall M hd hC hC₁ hHD hα r z hr hz hm

/-- The exact shifted weighted triangle inherits the optimized logarithmic bound by production’s affine reindexing equality. -/
theorem shiftedWeightedTriangleX_le_eight_optimized_sourceBall
    (M : SourceModelData) (hd : M.d = 8) {C C₁ : ℝ} (hC : 1 ≤ C) (hC₁ : 0 < C₁)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (hα : 2 ≤ M.α)
    (r : ℝ) (z : M.V) (hr : 2 ≤ r) (hz : z ∈ M.ball r)
    (hm : M.cutMoment 1 r ≤ ENNReal.ofReal (C₁ * r ^ M.α)) :
    shiftedWeightedTriangleX M r z ≤ ENNReal.ofReal
      ((3 * case2NearConst M C *
          (1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
            (1 + 1 / (2 * srcLowerUnit M.S))) * (2 + M.α / 2) +
        2 * (8 * case2TwoConst M C * (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 * C₁ *
          2 ^ (-2 : ℝ))) * Real.log r) := by
  rw [shiftedWeightedTriangleX_eq_weightedTriangleX]
  exact weightedTriangleX_le_eight_optimized_sourceBall M hd hC hC₁ hHD hα r z hr hz hm

/-- The production first-moment asymptotic yields the one-sided ENNReal
power comparison eventually.  Second-moment finiteness is retained: without
it, `toReal` cannot be lifted back to `ENNReal` because `toReal ⊤ = 0`. -/
theorem eventually_cutMoment_one_le_ofReal_of_asymptotic
    (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (h2 : ∀ᶠ r : ℝ in atTop, M.cutMoment 2 r ≠ ⊤) :
    ∀ᶠ r : ℝ in atTop, M.cutMoment 1 r ≤ ENNReal.ofReal
      ((2 * (M.α / (M.betaCrit : ℝ))) * r ^ M.α) := by
  have hβ : (M.betaCrit : ℝ) ≠ 0 := M.betaCrit_coe_ne_zero_of_hP hP
  have hκ : 0 < M.α / (M.betaCrit : ℝ) := div_pos M.hα (M.betaCrit_coe_pos hβ)
  have hlt : ∀ᶠ r : ℝ in atTop,
      (M.cutMassAt r 0).toReal / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α) < 2 :=
    (tendsto_order.1 hP).2 2 (by norm_num)
  filter_upwards [hlt, h2, eventually_gt_atTop (0 : ℝ)] with r hrr h2r hr
  have hκr : 0 < (M.α / (M.betaCrit : ℝ)) * r ^ M.α :=
    mul_pos hκ (Real.rpow_pos_of_pos hr _)
  rw [SourceModelData.cutMassAt_zero_eq_cutMoment, div_lt_iff₀ hκr] at hrr
  have hreal : (M.cutMoment 1 r).toReal ≤
      (2 * (M.α / (M.betaCrit : ℝ))) * r ^ M.α := by
    nlinarith
  have h1 : M.cutMoment 1 r ≠ ⊤ := M.cutMoment_one_ne_top_of_two h2r
  rw [← ENNReal.ofReal_toReal h1]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Eventual dimension-seven corollary, using the repository's normalized
first-moment asymptotic and its explicit second-moment finiteness side data. -/
theorem eventually_weightedTriangleX_le_seven_optimized_sourceBall
    (M : SourceModelData) (hd : M.d = 7) {C : ℝ} (hC : 1 ≤ C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (hα : 2 ≤ M.α)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (h2 : ∀ᶠ r : ℝ in atTop, M.cutMoment 2 r ≠ ⊤) :
    ∀ᶠ r : ℝ in atTop, ∀ z : M.V, z ∈ M.ball r →
      weightedTriangleX M r z ≤ ENNReal.ofReal
        ((2 * case2NearConst M C * CriticalLRPConv.ballShellConst 7 1 0 *
            (5 / 4 + 1 / (2 * srcLowerUnit M.S)) +
          7 * case2TwoConst M C * (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 *
            (2 * (M.α / (M.betaCrit : ℝ))) * 2 ^ (-1 : ℝ)) * r ^ (M.α / 2)) := by
  have hβ : (M.betaCrit : ℝ) ≠ 0 := M.betaCrit_coe_ne_zero_of_hP hP
  have hκ : 0 < M.α / (M.betaCrit : ℝ) := div_pos M.hα (M.betaCrit_coe_pos hβ)
  filter_upwards [eventually_cutMoment_one_le_ofReal_of_asymptotic M hP h2,
    eventually_ge_atTop (2 : ℝ)] with r hmr hr
  intro z hz
  exact weightedTriangleX_le_seven_optimized_sourceBall M hd hC
    (by positivity) hHD hα r z hr hz hmr

/-- Eventual dimension-eight corollary, with the same actual asymptotic and
finiteness inputs as the seven-dimensional theorem. -/
theorem eventually_weightedTriangleX_le_eight_optimized_sourceBall
    (M : SourceModelData) (hd : M.d = 8) {C : ℝ} (hC : 1 ≤ C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (hα : 2 ≤ M.α)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (h2 : ∀ᶠ r : ℝ in atTop, M.cutMoment 2 r ≠ ⊤) :
    ∀ᶠ r : ℝ in atTop, ∀ z : M.V, z ∈ M.ball r →
      weightedTriangleX M r z ≤ ENNReal.ofReal
        ((3 * case2NearConst M C *
            (1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
              (1 + 1 / (2 * srcLowerUnit M.S))) * (2 + M.α / 2) +
          2 * (8 * case2TwoConst M C * (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 *
            (2 * (M.α / (M.betaCrit : ℝ))) * 2 ^ (-2 : ℝ))) * Real.log r) := by
  have hβ : (M.betaCrit : ℝ) ≠ 0 := M.betaCrit_coe_ne_zero_of_hP hP
  have hκ : 0 < M.α / (M.betaCrit : ℝ) := div_pos M.hα (M.betaCrit_coe_pos hβ)
  filter_upwards [eventually_cutMoment_one_le_ofReal_of_asymptotic M hP h2,
    eventually_ge_atTop (2 : ℝ)] with r hmr hr
  intro z hz
  exact weightedTriangleX_le_eight_optimized_sourceBall M hd hC
    (by positivity) hHD hα r z hr hz hmr

end PercLib.CriticalLRP.Orchestration.I512

#print axioms PercLib.CriticalLRP.Orchestration.I512.eventually_cutMoment_one_le_ofReal_of_asymptotic
#print axioms PercLib.CriticalLRP.Orchestration.I512.eventually_weightedTriangleX_le_seven_optimized_sourceBall
#print axioms PercLib.CriticalLRP.Orchestration.I512.eventually_weightedTriangleX_le_eight_optimized_sourceBall
#print axioms PercLib.CriticalLRP.Orchestration.I512.weightedTriangleX_le_eight_optimized_sourceBall
#print axioms PercLib.CriticalLRP.Orchestration.I512.weightedTriangleX_le_seven_optimized_sourceBall
#print axioms PercLib.CriticalLRP.Orchestration.I512.shiftedWeightedTriangleX_le_eight_optimized_sourceBall
#print axioms PercLib.CriticalLRP.Orchestration.I512.shiftedWeightedTriangleX_le_seven_optimized_sourceBall
#print axioms PercLib.CriticalLRP.Orchestration.I512.two_mul_le_two_mul_rpow_div_two
#print axioms PercLib.CriticalLRP.Orchestration.I512.log_two_mul_rpow_div_two
#print axioms PercLib.CriticalLRP.Orchestration.I512.one_add_log_two_mul_rpow_div_two_le
#print axioms PercLib.CriticalLRP.Orchestration.I512.one_add_log_le_three_mul_log
#print axioms PercLib.CriticalLRP.Orchestration.I512.two_mul_rpow_div_two_rpow_neg_mul_rpow
