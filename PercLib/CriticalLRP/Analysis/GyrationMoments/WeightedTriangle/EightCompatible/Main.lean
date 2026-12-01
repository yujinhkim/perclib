/-
Accepted and independently rebuilt from Ultramath `smx55p1yd`, member `m3`.
Production review base `deb0ac22d0d6f02ea59b04ca385bde26cf2a619c`;
current integration base `d815821c3bab8ba642a7df757c35b6f3bf54bcc9`.
Reviewed scratch sources in `.ultramath/smx55p1yd/m3/`.
-/

module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.RadiusOptimization

/-!
# The compatible borderline radius for Case 2 in dimension eight

Provenance: Hutchcroft, *Critical long-range percolation I*, arXiv:2508.18807v1,
Lemma I.5.12 and its proof. This packet builds on the accepted `NearEight` and
`RadiusOptimization` sources integrated in `.scratch/critical-lrp-orchestration`.

The existing optimized estimate requires `2 ≤ α`. Here the alternative compatible
radius `R = 2r` covers `0 < α ≤ 2`: the near term is logarithmic and the far term
has exact power `r^(α-2)`. Both are bounded by explicit multiples of `log r` for
`r ≥ 2`. The HD two-point estimate and cutoff first-moment comparison remain
conditional inputs. The normalized first-moment limit is used only in the final
corollaries; no canonical HD or Proposition I.4.2 instance is asserted.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false

@[expose] public section

open scoped ENNReal BigOperators Topology

namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv Filter

/-- Exact power balance at the compatible radius `R = 2r`. -/
theorem two_mul_rpow_neg_mul_rpow_eq {r α e : ℝ} (hr : 0 < r) :
    (2 * r) ^ (-e) * r ^ α = 2 ^ (-e) * r ^ (α - e) := by
  rw [Real.mul_rpow (by positivity) hr.le]
  calc
    2 ^ (-e) * r ^ (-e) * r ^ α = 2 ^ (-e) * (r ^ (-e) * r ^ α) := by ring
    _ = 2 ^ (-e) * r ^ (-e + α) := by rw [← Real.rpow_add hr]
    _ = 2 ^ (-e) * r ^ (α - e) := by congr 2; ring

/-- The shifted logarithm at `2r` is at most four times `log r` for `r ≥ 2`. -/
theorem one_add_log_two_mul_le_four_mul_log {r : ℝ} (hr : 2 ≤ r) :
    1 + Real.log (2 * r) ≤ 4 * Real.log r := by
  have hr0 : 0 < r := by linarith
  have hlog : Real.log (2 * r) = Real.log 2 + Real.log r := by
    rw [Real.log_mul (by norm_num) hr0.ne']
  have hmono : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr
  have hone : (1 : ℝ) ≤ 2 * Real.log r := by
    nlinarith [Real.log_two_gt_d9]
  rw [hlog]
  nlinarith

/-- **Case 2, `d = 8`, for `0 < α ≤ 2`.**
At `R = 2r`, the accepted near/far estimate gives an explicit `log r` bound for
every `r ≥ 2`. The first-moment comparison is supplied separately and is not
inferred from the weighted triangle or from a real shadow of `⊤`. -/
theorem weightedTriangleX_le_eight_two_mul_radius_of_alpha_le_two
    (M : SourceModelData) (hd : M.d = 8) {C C₁ : ℝ} (hC : 1 ≤ C) (hC₁ : 0 < C₁)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (hα : M.α ≤ 2) (r : ℝ) (z : M.V) (hr : 2 ≤ r) (hz : z ∈ M.ball r)
    (hm : M.cutMoment 1 r ≤ ENNReal.ofReal (C₁ * r ^ M.α)) :
    weightedTriangleX M r z ≤ ENNReal.ofReal
      ((4 * case2NearConst M C *
          (1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
            (1 + 1 / (2 * srcLowerUnit M.S))) +
        2 * (8 * case2TwoConst M C * (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 * C₁ *
          2 ^ (-2 : ℝ))) * Real.log r) := by
  have hr0 : 0 < r := by linarith
  have hlogr : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  have hbase := weightedTriangleX_le_eight_near_eval_add_far_sourceBall
    M hd hC hHD r (2 * r) z hr le_rfl hz
  have hN : 0 ≤ case2NearConst M C := case2NearConst_nonneg M (by omega) hC
  have hK₂ : 0 ≤ case2TwoConst M C := case2TwoConst_nonneg M (by omega) hC
  have hsrc : 0 < srcLowerUnit M.S := srcLowerUnit_pos M.S M.hd
  have hA : 0 ≤ 1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
      (1 + 1 / (2 * srcLowerUnit M.S)) := by positivity
  have hF : 0 ≤ case2FarConst M C (1 / (2 * srcLowerUnit M.S)) (2 * r) := by
    unfold case2FarConst
    positivity
  have hLn : 0 ≤ 1 + Real.log (2 * r) := by
    have : 0 ≤ Real.log (2 * r) := Real.log_nonneg (by linarith)
    linarith
  have hFC : 0 ≤ 8 * case2TwoConst M C *
      (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 * C₁ * 2 ^ (-2 : ℝ) := by
    positivity
  have hfarformula : case2FarConst M C (1 / (2 * srcLowerUnit M.S)) (2 * r) =
      8 * case2TwoConst M C * (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 *
        (2 * r) ^ (-2 : ℝ) := by
    simp only [case2FarConst, hd, Nat.cast_ofNat]
    norm_num
  have hpow : (2 * r) ^ (-(2 : ℝ)) * r ^ M.α =
      2 ^ (-(2 : ℝ)) * r ^ (M.α - 2) := by
    simpa using two_mul_rpow_neg_mul_rpow_eq (r := r) (α := M.α) (e := 2) hr0
  have hpowle : r ^ (M.α - 2) ≤ (1 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le (x := r) (y := M.α - 2) (z := 0)
      (by linarith) (by linarith)
    simpa only [Real.rpow_zero] using h
  have hlog := one_add_log_two_mul_le_four_mul_log hr
  have hfarreal : case2FarConst M C (1 / (2 * srcLowerUnit M.S)) (2 * r) *
        (C₁ * r ^ M.α) ≤
      8 * case2TwoConst M C * (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 * C₁ *
        2 ^ (-2 : ℝ) := by
    rw [hfarformula]
    calc
      8 * case2TwoConst M C * (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 *
            (2 * r) ^ (-2 : ℝ) * (C₁ * r ^ M.α) =
          (8 * case2TwoConst M C * (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 * C₁) *
            ((2 * r) ^ (-2 : ℝ) * r ^ M.α) := by ring
      _ = (8 * case2TwoConst M C * (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 * C₁ *
            2 ^ (-2 : ℝ)) * r ^ (M.α - 2) := by
        rw [hpow]
        ring
      _ ≤ (8 * case2TwoConst M C * (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 * C₁ *
            2 ^ (-2 : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hpowle hFC
      _ = _ := by ring
  have hreal : case2NearConst M C *
          ((1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
            (1 + 1 / (2 * srcLowerUnit M.S))) * (1 + Real.log (2 * r))) +
        case2FarConst M C (1 / (2 * srcLowerUnit M.S)) (2 * r) *
          (C₁ * r ^ M.α) ≤
      (4 * case2NearConst M C *
          (1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
            (1 + 1 / (2 * srcLowerUnit M.S))) +
        2 * (8 * case2TwoConst M C * (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 * C₁ *
          2 ^ (-2 : ℝ))) * Real.log r := by
    have hnear := mul_le_mul_of_nonneg_left hlog
      (mul_nonneg hN hA)
    have hone : (1 : ℝ) ≤ 2 * Real.log r := by
      have hmono : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr
      nlinarith [Real.log_two_gt_d9]
    have hfarlog := mul_le_mul_of_nonneg_left hone hFC
    calc
      case2NearConst M C *
            ((1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
              (1 + 1 / (2 * srcLowerUnit M.S))) * (1 + Real.log (2 * r))) +
          case2FarConst M C (1 / (2 * srcLowerUnit M.S)) (2 * r) *
            (C₁ * r ^ M.α) ≤
        case2NearConst M C *
            (1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
              (1 + 1 / (2 * srcLowerUnit M.S))) * (4 * Real.log r) +
          8 * case2TwoConst M C * (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 * C₁ *
            2 ^ (-2 : ℝ) := by
        exact add_le_add (by simpa only [mul_assoc] using hnear) hfarreal
      _ ≤ _ := by nlinarith
  calc
    weightedTriangleX M r z ≤
        ENNReal.ofReal (case2NearConst M C) * ENNReal.ofReal
          ((1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
            (1 + 1 / (2 * srcLowerUnit M.S))) * (1 + Real.log (2 * r))) +
        ENNReal.ofReal (case2FarConst M C (1 / (2 * srcLowerUnit M.S)) (2 * r)) *
          M.cutMoment 1 r := hbase
    _ ≤ ENNReal.ofReal (case2NearConst M C) * ENNReal.ofReal
          ((1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
            (1 + 1 / (2 * srcLowerUnit M.S))) * (1 + Real.log (2 * r))) +
        ENNReal.ofReal (case2FarConst M C (1 / (2 * srcLowerUnit M.S)) (2 * r)) *
          ENNReal.ofReal (C₁ * r ^ M.α) := by
      exact add_le_add le_rfl (mul_le_mul le_rfl hm bot_le bot_le)
    _ = ENNReal.ofReal (case2NearConst M C *
          ((1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
            (1 + 1 / (2 * srcLowerUnit M.S))) * (1 + Real.log (2 * r)))) +
        ENNReal.ofReal (case2FarConst M C (1 / (2 * srcLowerUnit M.S)) (2 * r) *
          (C₁ * r ^ M.α)) := by
      rw [ENNReal.ofReal_mul hN, ENNReal.ofReal_mul hF]
    _ = ENNReal.ofReal (case2NearConst M C *
          ((1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
            (1 + 1 / (2 * srcLowerUnit M.S))) * (1 + Real.log (2 * r))) +
        case2FarConst M C (1 / (2 * srcLowerUnit M.S)) (2 * r) *
          (C₁ * r ^ M.α)) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

/-- The exact shifted weighted triangle has the same compatible-radius bound. -/
theorem shiftedWeightedTriangleX_le_eight_two_mul_radius_of_alpha_le_two
    (M : SourceModelData) (hd : M.d = 8) {C C₁ : ℝ} (hC : 1 ≤ C) (hC₁ : 0 < C₁)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (hα : M.α ≤ 2) (r : ℝ) (z : M.V) (hr : 2 ≤ r) (hz : z ∈ M.ball r)
    (hm : M.cutMoment 1 r ≤ ENNReal.ofReal (C₁ * r ^ M.α)) :
    shiftedWeightedTriangleX M r z ≤ ENNReal.ofReal
      ((4 * case2NearConst M C *
          (1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
            (1 + 1 / (2 * srcLowerUnit M.S))) +
        2 * (8 * case2TwoConst M C * (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 * C₁ *
          2 ^ (-2 : ℝ))) * Real.log r) := by
  rw [shiftedWeightedTriangleX_eq_weightedTriangleX]
  exact weightedTriangleX_le_eight_two_mul_radius_of_alpha_le_two
    M hd hC hC₁ hHD hα r z hr hz hm

/-- Eventual normalized first-moment form of the compatible-radius bound.
The normalized limit supplies finiteness through an existing theorem; no second
moment finiteness premise is added. -/
theorem eventually_weightedTriangleX_le_eight_two_mul_radius_of_asymptotic
    (M : SourceModelData) (hd : M.d = 8) {C : ℝ} (hC : 1 ≤ C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (hα : M.α ≤ 2)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) :
    ∀ᶠ r : ℝ in atTop, ∀ z : M.V, z ∈ M.ball r →
      weightedTriangleX M r z ≤ ENNReal.ofReal
        ((4 * case2NearConst M C *
            (1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
              (1 + 1 / (2 * srcLowerUnit M.S))) +
          2 * (8 * case2TwoConst M C * (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 *
            (2 * (M.α / (M.betaCrit : ℝ))) * 2 ^ (-2 : ℝ))) * Real.log r) := by
  have hβ : (M.betaCrit : ℝ) ≠ 0 := M.betaCrit_coe_ne_zero_of_hP hP
  have hκ : 0 < M.α / (M.betaCrit : ℝ) := div_pos M.hα (M.betaCrit_coe_pos hβ)
  have h1 : ∀ r : ℝ, M.cutMoment 1 r ≠ ⊤ := M.cutMoment_one_ne_top_of_asymptotic hP
  have h2 : ∀ᶠ r : ℝ in atTop, M.cutMoment 2 r ≠ ⊤ :=
    Filter.Eventually.of_forall fun r => cutMoment_ne_top_of_one M r (h1 r) 2
  filter_upwards [eventually_cutMoment_one_le_ofReal_of_asymptotic M hP h2,
    eventually_ge_atTop (2 : ℝ)] with r hmr hr
  intro z hz
  exact weightedTriangleX_le_eight_two_mul_radius_of_alpha_le_two
    M hd hC (by positivity) hHD hα r z hr hz hmr

/-- Eventual normalized form for the second literal weighted triangle. -/
theorem eventually_shiftedWeightedTriangleX_le_eight_two_mul_radius_of_asymptotic
    (M : SourceModelData) (hd : M.d = 8) {C : ℝ} (hC : 1 ≤ C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (hα : M.α ≤ 2)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) :
    ∀ᶠ r : ℝ in atTop, ∀ z : M.V, z ∈ M.ball r →
      shiftedWeightedTriangleX M r z ≤ ENNReal.ofReal
        ((4 * case2NearConst M C *
            (1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
              (1 + 1 / (2 * srcLowerUnit M.S))) +
          2 * (8 * case2TwoConst M C * (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 *
            (2 * (M.α / (M.betaCrit : ℝ))) * 2 ^ (-2 : ℝ))) * Real.log r) := by
  filter_upwards [eventually_weightedTriangleX_le_eight_two_mul_radius_of_asymptotic
    M hd hC hHD hα hP] with r hr
  intro z hz
  rw [shiftedWeightedTriangleX_eq_weightedTriangleX]
  exact hr z hz

/-- Both literal sums in the borderline line of Lemma I.5.12, conditionally on
the displayed HD and normalized first-moment inputs, for every `0 < α ≤ 2`. -/
theorem eventually_weightedTriangles_le_eight_two_mul_radius_of_asymptotic
    (M : SourceModelData) (hd : M.d = 8) {C : ℝ} (hC : 1 ≤ C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (hα : M.α ≤ 2)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) :
    ∀ᶠ r : ℝ in atTop, ∀ z : M.V, z ∈ M.ball r →
      (weightedTriangleX M r z ≤ ENNReal.ofReal
        ((4 * case2NearConst M C *
            (1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
              (1 + 1 / (2 * srcLowerUnit M.S))) +
          2 * (8 * case2TwoConst M C * (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 *
            (2 * (M.α / (M.betaCrit : ℝ))) * 2 ^ (-2 : ℝ))) * Real.log r)) ∧
      (shiftedWeightedTriangleX M r z ≤ ENNReal.ofReal
        ((4 * case2NearConst M C *
            (1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
              (1 + 1 / (2 * srcLowerUnit M.S))) +
          2 * (8 * case2TwoConst M C * (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 *
            (2 * (M.α / (M.betaCrit : ℝ))) * 2 ^ (-2 : ℝ))) * Real.log r)) := by
  filter_upwards [eventually_weightedTriangleX_le_eight_two_mul_radius_of_asymptotic
    M hd hC hHD hα hP] with r hr
  intro z hz
  refine ⟨hr z hz, ?_⟩
  rw [shiftedWeightedTriangleX_eq_weightedTriangleX]
  exact hr z hz

/-- Conditional eventual `log r` comparison for both literal triangles in
dimension eight, with no upper restriction on `α`. For `α ≤ 2` the proof uses
`R = 2r`; for `2 ≤ α` it uses the accepted optimized radius. The two radii and
constants are combined only after both branches have been proved. -/
theorem eventually_weightedTriangles_le_eight_log_of_moment_upper
    (M : SourceModelData) (hd : M.d = 8) {C C₁ : ℝ} (hC : 1 ≤ C) (hC₁ : 0 < C₁)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (hm : ∀ᶠ r : ℝ in atTop,
      M.cutMoment 1 r ≤ ENNReal.ofReal (C₁ * r ^ M.α)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ r : ℝ in atTop, ∀ z : M.V, z ∈ M.ball r →
      (weightedTriangleX M r z ≤ ENNReal.ofReal (K * Real.log r)) ∧
      (shiftedWeightedTriangleX M r z ≤ ENNReal.ofReal (K * Real.log r)) := by
  let A : ℝ := 1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
    (1 + 1 / (2 * srcLowerUnit M.S))
  let F : ℝ := 8 * case2TwoConst M C *
    (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 * C₁ * 2 ^ (-2 : ℝ)
  let Knew : ℝ := 4 * case2NearConst M C * A + 2 * F
  let Kold : ℝ := 3 * case2NearConst M C * A * (2 + M.α / 2) + 2 * F
  have hN : 0 ≤ case2NearConst M C := case2NearConst_nonneg M (by omega) hC
  have hK₂ : 0 ≤ case2TwoConst M C := case2TwoConst_nonneg M (by omega) hC
  have hsrc : 0 < srcLowerUnit M.S := srcLowerUnit_pos M.S M.hd
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hKnew : 0 ≤ Knew := by dsimp [Knew]; positivity
  have hKold : 0 ≤ Kold := by
    have hα : 0 ≤ 2 + M.α / 2 := by linarith [M.hα]
    dsimp [Kold]
    positivity
  have hmax : 0 ≤ max Knew Kold := hKnew.trans (le_max_left _ _)
  have hK : 0 < max Knew Kold + 1 := by linarith
  refine ⟨max Knew Kold + 1, hK, ?_⟩
  have hKn : Knew ≤ max Knew Kold + 1 := by
    have h := le_max_left Knew Kold
    linarith
  have hKo : Kold ≤ max Knew Kold + 1 := by
    have h := le_max_right Knew Kold
    linarith
  filter_upwards [hm, eventually_ge_atTop (2 : ℝ)] with r hmr hr
  intro z hz
  have hlog : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  rcases le_total M.α 2 with hα | hα
  · have hW : weightedTriangleX M r z ≤ ENNReal.ofReal (Knew * Real.log r) := by
      dsimp only [Knew, F, A]
      exact weightedTriangleX_le_eight_two_mul_radius_of_alpha_le_two
        M hd hC hC₁ hHD hα r z hr hz hmr
    have hW' := hW.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hKn hlog))
    refine ⟨hW', ?_⟩
    rw [shiftedWeightedTriangleX_eq_weightedTriangleX]
    exact hW'
  · have hW : weightedTriangleX M r z ≤ ENNReal.ofReal (Kold * Real.log r) := by
      dsimp only [Kold, F, A]
      exact weightedTriangleX_le_eight_optimized_sourceBall
        M hd hC hC₁ hHD hα r z hr hz hmr
    have hW' := hW.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hKo hlog))
    refine ⟨hW', ?_⟩
    rw [shiftedWeightedTriangleX_eq_weightedTriangleX]
    exact hW'

/-- The normalized first-moment asymptotic yields the all-`α` eventual `log r`
comparison. The HD and first-moment inputs remain explicit hypotheses. -/
theorem eventually_weightedTriangles_le_eight_log_of_asymptotic
    (M : SourceModelData) (hd : M.d = 8) {C : ℝ} (hC : 1 ≤ C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ r : ℝ in atTop, ∀ z : M.V, z ∈ M.ball r →
      (weightedTriangleX M r z ≤ ENNReal.ofReal (K * Real.log r)) ∧
      (shiftedWeightedTriangleX M r z ≤ ENNReal.ofReal (K * Real.log r)) := by
  have hβ : (M.betaCrit : ℝ) ≠ 0 := M.betaCrit_coe_ne_zero_of_hP hP
  have hκ : 0 < M.α / (M.betaCrit : ℝ) := div_pos M.hα (M.betaCrit_coe_pos hβ)
  have h1 : ∀ r : ℝ, M.cutMoment 1 r ≠ ⊤ := M.cutMoment_one_ne_top_of_asymptotic hP
  have h2 : ∀ᶠ r : ℝ in atTop, M.cutMoment 2 r ≠ ⊤ :=
    Filter.Eventually.of_forall fun r => cutMoment_ne_top_of_one M r (h1 r) 2
  have hm := eventually_cutMoment_one_le_ofReal_of_asymptotic M hP h2
  exact eventually_weightedTriangles_le_eight_log_of_moment_upper
    M hd hC (by positivity) hHD hm

#print axioms two_mul_rpow_neg_mul_rpow_eq
#print axioms one_add_log_two_mul_le_four_mul_log
#print axioms weightedTriangleX_le_eight_two_mul_radius_of_alpha_le_two
#print axioms shiftedWeightedTriangleX_le_eight_two_mul_radius_of_alpha_le_two
#print axioms eventually_weightedTriangleX_le_eight_two_mul_radius_of_asymptotic
#print axioms eventually_shiftedWeightedTriangleX_le_eight_two_mul_radius_of_asymptotic
#print axioms eventually_weightedTriangles_le_eight_two_mul_radius_of_asymptotic
#print axioms eventually_weightedTriangles_le_eight_log_of_moment_upper
#print axioms eventually_weightedTriangles_le_eight_log_of_asymptotic

end PercLib.CriticalLRP.Orchestration.I512
