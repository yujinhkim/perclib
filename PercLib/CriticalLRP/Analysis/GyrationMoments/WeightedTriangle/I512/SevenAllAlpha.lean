module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.I512.SevenArithmetic
public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.Shifted.Basic

/-!
# Dimension seven of Lemma I.5.12 for every positive alpha

The printed uniform radius `R = r^(α/2)` is not compatible with its `R ≥ 2r`
side condition when `α < 2`.  These theorems instead use a radius depending on
`1 + ‖z‖` in the general near/far decomposition.  No extra regime hypothesis,
source-ball restriction, or alpha restriction is introduced.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

@[expose] public section

open scoped ENNReal BigOperators

namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv

/-- Combine a near estimate and a far-factor estimate with the exact cutoff
first moment.  This is only an algebraic repackaging of the existing Case-2
near/far theorem. -/
theorem weightedTriangleX_le_seven_of_estimates
    (M : SourceModelData) (hd : M.d = 7) {C C₁ q R T B F K : ℝ}
    (hC : 1 ≤ C) (hC₁ : 0 < C₁)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (r : ℝ) (z : M.V) (hq : 0 ≤ q) (hR : 0 < R) (hz : ‖z‖ ≤ q * R)
    (hB : 0 ≤ B) (hF : 0 ≤ F)
    (hnear : case2Near M z R ≤ ENNReal.ofReal B)
    (hfar : case2FarConst M C q R ≤ F)
    (hm : M.cutMoment 1 r ≤ ENNReal.ofReal (C₁ * T ^ 2))
    (hK : case2NearConst M C * B + F * (C₁ * T ^ 2) ≤ K * T) :
    weightedTriangleX M r z ≤ ENNReal.ofReal (K * T) := by
  have hN : 0 ≤ case2NearConst M C := case2NearConst_nonneg M (by omega) hC
  have hCT : 0 ≤ C₁ * T ^ 2 := by positivity
  calc
    weightedTriangleX M r z ≤
        ENNReal.ofReal (case2NearConst M C) * case2Near M z R +
          ENNReal.ofReal (case2FarConst M C q R) * M.cutMoment 1 r :=
      weightedTriangleX_le_case2Near_add_far M (by omega) hC hHD r q R z hq hR hz
    _ ≤ ENNReal.ofReal (case2NearConst M C) * ENNReal.ofReal B +
          ENNReal.ofReal F * ENNReal.ofReal (C₁ * T ^ 2) := by
      exact add_le_add
        (mul_le_mul le_rfl hnear bot_le bot_le)
        (mul_le_mul (ENNReal.ofReal_le_ofReal hfar) hm bot_le bot_le)
    _ = ENNReal.ofReal (case2NearConst M C * B + F * (C₁ * T ^ 2)) := by
      rw [ENNReal.ofReal_add (mul_nonneg hN hB) (mul_nonneg hF hCT),
        ENNReal.ofReal_mul hN, ENNReal.ofReal_mul hF]
    _ ≤ ENNReal.ofReal (K * T) := ENNReal.ofReal_le_ofReal hK

/-- The small-`z` branch: the fixed radius `4T` already balances both terms. -/
theorem weightedTriangleX_le_seven_small
    (M : SourceModelData) (hd : M.d = 7) {C C₁ T : ℝ}
    (hC : 1 ≤ C) (hC₁ : 0 < C₁) (hT : 1 ≤ T)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (r : ℝ) (z : M.V) (hz : 1 + ‖z‖ ≤ T)
    (hm : M.cutMoment 1 r ≤ ENNReal.ofReal (C₁ * T ^ 2)) :
    weightedTriangleX M r z ≤ ENNReal.ofReal
      ((case2NearConst M C * (5 * CriticalLRPConv.ballShellConst 7 1 0) +
        7 * case2TwoConst M C * C₁) * T) := by
  have hT0 : 0 < T := by linarith
  have hR : 0 < 4 * T := by positivity
  have hzq : ‖z‖ ≤ (1 : ℝ) * (4 * T) := by linarith [norm_nonneg z]
  have hnear0 := case2Near_le_ofReal_seven M hd z (show 0 ≤ 4 * T by positivity)
  have hnear : case2Near M z (4 * T) ≤ ENNReal.ofReal
      (5 * CriticalLRPConv.ballShellConst 7 1 0 * T) := by
    refine hnear0.trans (ENNReal.ofReal_le_ofReal ?_)
    have hB : 0 ≤ CriticalLRPConv.ballShellConst 7 1 0 :=
      CriticalLRPConv.ballShellConst_nonneg (by norm_num) (by norm_num) (by norm_num)
    calc
      CriticalLRPConv.ballShellConst 7 1 0 * (1 + ‖z‖ + 4 * T) ≤
          CriticalLRPConv.ballShellConst 7 1 0 * (5 * T) :=
        mul_le_mul_of_nonneg_left (by linarith) hB
      _ = 5 * CriticalLRPConv.ballShellConst 7 1 0 * T := by ring
  have hfarformula : case2FarConst M C 1 (4 * T) =
      7 * case2TwoConst M C * T ^ (-1 : ℝ) := by
    simp only [case2FarConst, hd, Nat.cast_ofNat]
    norm_num only [show (6 : ℝ) - 7 = -1 by norm_num, one_add_one_eq_two,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_succ, pow_zero, mul_one]
    rw [Real.rpow_neg_one, Real.rpow_neg_one]
    field_simp
  have hK : case2NearConst M C * (5 * CriticalLRPConv.ballShellConst 7 1 0 * T) +
      (7 * case2TwoConst M C * T ^ (-1 : ℝ)) * (C₁ * T ^ 2) =
      (case2NearConst M C * (5 * CriticalLRPConv.ballShellConst 7 1 0) +
        7 * case2TwoConst M C * C₁) * T := by
    have hTp : T ^ (-1 : ℝ) * T ^ 2 = T := by
      rw [Real.rpow_neg_one]
      field_simp
    calc
      case2NearConst M C * (5 * CriticalLRPConv.ballShellConst 7 1 0 * T) +
          (7 * case2TwoConst M C * T ^ (-1 : ℝ)) * (C₁ * T ^ 2) =
        case2NearConst M C * (5 * CriticalLRPConv.ballShellConst 7 1 0) * T +
          7 * case2TwoConst M C * C₁ * (T ^ (-1 : ℝ) * T ^ 2) := by ring
      _ = _ := by rw [hTp]; ring
  have hB : 0 ≤ 5 * CriticalLRPConv.ballShellConst 7 1 0 * T := by
    have hB₁ : 0 ≤ CriticalLRPConv.ballShellConst 7 1 0 :=
      CriticalLRPConv.ballShellConst_nonneg (by norm_num) (by norm_num) (by norm_num)
    positivity
  have hF : 0 ≤ 7 * case2TwoConst M C * T ^ (-1 : ℝ) := by
    have hK₂ : 0 ≤ case2TwoConst M C := case2TwoConst_nonneg M (by omega) hC
    positivity
  exact weightedTriangleX_le_seven_of_estimates M hd hC hC₁ hHD r z
    (by norm_num) hR hzq hB hF hnear hfarformula.le hm hK.le

/-- The large-`z` branch, using the frozen near estimate and the balanced
radius `R = (1/4) A^(2/3) T^(1/3)`. -/
theorem weightedTriangleX_le_seven_large
    (M : SourceModelData) (hd : M.d = 7) {C C₁ T : ℝ}
    (hC : 1 ≤ C) (hC₁ : 0 < C₁) (hT : 1 ≤ T)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (r : ℝ) (z : M.V) (hz : T < 1 + ‖z‖)
    (hm : M.cutMoment 1 r ≤ ENNReal.ofReal (C₁ * T ^ 2)) :
    weightedTriangleX M r z ≤ ENNReal.ofReal
      ((case2NearConst M C * (5000 * CriticalLRPConv.ballShellConst 7 4 0) +
        1792 * case2TwoConst M C * C₁) * T) := by
  let A : ℝ := 1 + ‖z‖
  let R : ℝ := (1 / 4 : ℝ) * A ^ (2 / 3 : ℝ) * T ^ (1 / 3 : ℝ)
  obtain ⟨hR, hRquarter, hRA, hq, hnearPow, hfarPow⟩ := large_radius_spec hT hz
  have hA : 0 < A := by dsimp [A]; linarith [norm_nonneg z]
  have hq0 : 0 ≤ A / R := by positivity
  have hzq : ‖z‖ ≤ (A / R) * R := by
    rw [div_mul_cancel₀ A hR.ne']
    dsimp [A]
    linarith [norm_nonneg z]
  have hnear0 := case2Near_le_ofReal_seven_frozen M hd z hR.le hRA
  have hnear : case2Near M z R ≤ ENNReal.ofReal
      (5000 * CriticalLRPConv.ballShellConst 7 4 0 * T) := by
    refine hnear0.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      8 * CriticalLRPConv.ballShellConst 7 4 0 * A ^ (-3 : ℝ) * (1 + R) ^ (4 : ℝ) =
          8 * CriticalLRPConv.ballShellConst 7 4 0 *
            (A ^ (-3 : ℝ) * (1 + R) ^ (4 : ℝ)) := by ring
      _ ≤ 8 * CriticalLRPConv.ballShellConst 7 4 0 * (625 * T) := by
        apply mul_le_mul_of_nonneg_left hnearPow
        have hB₄ : 0 ≤ CriticalLRPConv.ballShellConst 7 4 0 :=
          CriticalLRPConv.ballShellConst_nonneg (by norm_num) (by norm_num) (by norm_num)
        positivity
      _ = 5000 * CriticalLRPConv.ballShellConst 7 4 0 * T := by ring
  have hfarformula : case2FarConst M C (A / R) R =
      7 * case2TwoConst M C * ((1 + A / R) ^ 2 * R ^ (-1 : ℝ)) := by
    simp only [case2FarConst, hd, Nat.cast_ofNat]
    norm_num only [show (6 : ℝ) - 7 = -1 by norm_num]
    ring
  have hfar : case2FarConst M C (A / R) R ≤
      1792 * case2TwoConst M C * T ^ (-1 : ℝ) := by
    rw [hfarformula]
    calc
      7 * case2TwoConst M C * ((1 + A / R) ^ 2 * R ^ (-1 : ℝ)) ≤
          7 * case2TwoConst M C * (256 * T ^ (-1 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left hfarPow
        have hK : 0 ≤ case2TwoConst M C := case2TwoConst_nonneg M (by omega) hC
        positivity
      _ = 1792 * case2TwoConst M C * T ^ (-1 : ℝ) := by ring
  have hK : case2NearConst M C * (5000 * CriticalLRPConv.ballShellConst 7 4 0 * T) +
      (1792 * case2TwoConst M C * T ^ (-1 : ℝ)) * (C₁ * T ^ 2) =
      (case2NearConst M C * (5000 * CriticalLRPConv.ballShellConst 7 4 0) +
        1792 * case2TwoConst M C * C₁) * T := by
    have hT0 : 0 < T := by linarith
    have hTp : T ^ (-1 : ℝ) * T ^ 2 = T := by
      rw [Real.rpow_neg_one]
      field_simp
    calc
      case2NearConst M C * (5000 * CriticalLRPConv.ballShellConst 7 4 0 * T) +
          (1792 * case2TwoConst M C * T ^ (-1 : ℝ)) * (C₁ * T ^ 2) =
        case2NearConst M C * (5000 * CriticalLRPConv.ballShellConst 7 4 0) * T +
          1792 * case2TwoConst M C * C₁ * (T ^ (-1 : ℝ) * T ^ 2) := by ring
      _ = _ := by rw [hTp]; ring
  have hB : 0 ≤ 5000 * CriticalLRPConv.ballShellConst 7 4 0 * T := by
    have hB₄ : 0 ≤ CriticalLRPConv.ballShellConst 7 4 0 :=
      CriticalLRPConv.ballShellConst_nonneg (by norm_num) (by norm_num) (by norm_num)
    positivity
  have hF : 0 ≤ 1792 * case2TwoConst M C * T ^ (-1 : ℝ) := by
    have hK₂ : 0 ≤ case2TwoConst M C := case2TwoConst_nonneg M (by omega) hC
    positivity
  exact weightedTriangleX_le_seven_of_estimates M hd hC hC₁ hHD r z hq0 hR hzq
    hB hF hnear hfar hm hK.le

/-- Both exact spatial weights in dimension seven, for every normalized
first-moment exponent and every vertex. -/
theorem weightedTriangles_seven_all_alpha_of_moment_upper
    (M : SourceModelData) (hd : M.d = 7) {C C₁ T : ℝ}
    (hC : 1 ≤ C) (hC₁ : 0 < C₁) (hT : 1 ≤ T)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (r : ℝ) (z : M.V)
    (hm : M.cutMoment 1 r ≤ ENNReal.ofReal (C₁ * T ^ 2)) :
    weightedTriangleX M r z ≤ ENNReal.ofReal
      ((case2NearConst M C *
          (5 * CriticalLRPConv.ballShellConst 7 1 0 +
            5000 * CriticalLRPConv.ballShellConst 7 4 0) +
        1800 * case2TwoConst M C * C₁ + 1) * T) ∧
      shiftedWeightedTriangleX M r z ≤ ENNReal.ofReal
      ((case2NearConst M C *
          (5 * CriticalLRPConv.ballShellConst 7 1 0 +
            5000 * CriticalLRPConv.ballShellConst 7 4 0) +
        1800 * case2TwoConst M C * C₁ + 1) * T) := by
  have hN : 0 ≤ case2NearConst M C := case2NearConst_nonneg M (by omega) hC
  have hK₂ : 0 ≤ case2TwoConst M C := case2TwoConst_nonneg M (by omega) hC
  have hB₁ : 0 ≤ CriticalLRPConv.ballShellConst 7 1 0 :=
    CriticalLRPConv.ballShellConst_nonneg (by norm_num) (by norm_num) (by norm_num)
  have hB₄ : 0 ≤ CriticalLRPConv.ballShellConst 7 4 0 :=
    CriticalLRPConv.ballShellConst_nonneg (by norm_num) (by norm_num) (by norm_num)
  have hT0 : 0 ≤ T := by linarith
  have hw : weightedTriangleX M r z ≤ ENNReal.ofReal
      ((case2NearConst M C *
          (5 * CriticalLRPConv.ballShellConst 7 1 0 +
            5000 * CriticalLRPConv.ballShellConst 7 4 0) +
        1800 * case2TwoConst M C * C₁ + 1) * T) := by
    by_cases hz : 1 + ‖z‖ ≤ T
    · have hsmall := weightedTriangleX_le_seven_small M hd hC hC₁ hT hHD r z hz hm
      refine hsmall.trans (ENNReal.ofReal_le_ofReal ?_)
      apply mul_le_mul_of_nonneg_right _ hT0
      nlinarith [mul_nonneg hN hB₄, mul_nonneg hK₂ hC₁.le]
    · have hz' : T < 1 + ‖z‖ := lt_of_not_ge hz
      have hlarge := weightedTriangleX_le_seven_large M hd hC hC₁ hT hHD r z hz' hm
      refine hlarge.trans (ENNReal.ofReal_le_ofReal ?_)
      apply mul_le_mul_of_nonneg_right _ hT0
      nlinarith [mul_nonneg hN hB₁, mul_nonneg hK₂ hC₁.le]
  refine ⟨hw, ?_⟩
  rw [shiftedWeightedTriangleX_eq_weightedTriangleX]
  exact hw

#print axioms weightedTriangleX_le_seven_of_estimates
#print axioms weightedTriangleX_le_seven_small
#print axioms weightedTriangleX_le_seven_large
#print axioms weightedTriangles_seven_all_alpha_of_moment_upper

end PercLib.CriticalLRP.Orchestration.I512
