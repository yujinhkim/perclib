/-
Accepted and independently rebuilt from Ultramath `smx51hdph`, member `m7`.
Production review base `7cb7e74ecf271737aeb21510df6ae318d6428f53`;
reviewed scratch source `.ultramath/smx51hdph/m7/Case3.lean`.
Case 3 of Lemma I.5.12, arXiv:2508.18807v1, p. 65.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.Case3.Basic

/-!
# Case-3 weighted-triangle estimates

Proofs for the explicit `z-x`-window near/far bound.  No assertion here is the
full Case-3 conclusion of Lemma I.5.12: the displayed near lattice sum and its
`R²/(log R)³` evaluation are separate remaining work.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false

@[expose] public section

open scoped ENNReal BigOperators

namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv

/-- Nonnegativity of the first-convolution constant. -/
theorem case3TwoConst_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ case3TwoConst C := by
  have h4 : (2 : ℝ) + 2 < ((6 : ℕ) : ℝ) := by norm_num
  have hc : 0 ≤ convConst 6 2 2 1 1 :=
    SrcNormConv.convConst_nonneg (by norm_num) (by norm_num) (by norm_num) h4
      (by norm_num) (by norm_num)
  exact mul_nonneg
    (mul_nonneg (HD.Case3.case3ShellConst_nonneg hC)
      (HD.Case3.case3ShellConst_nonneg hC)) hc

/-- Nonnegativity of the near multiplier. -/
theorem case3NearConst_nonneg (M : SourceModelData) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ case3NearConst M C := by
  exact mul_nonneg
    (mul_nonneg (Nat.cast_nonneg M.d) (HD.Case3.case3ShellConst_nonneg hC))
    (case3TwoConst_nonneg hC)

/-- Nonnegativity of the far coefficient at positive `R`. -/
theorem case3FarConst_nonneg (M : SourceModelData) {C q R : ℝ} (hC : 0 ≤ C)
    (hR : 0 < R) : 0 ≤ case3FarConst M C q R := by
  have hlog : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith)
  unfold case3FarConst
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg M.d) (case3TwoConst_nonneg hC))
      (sq_nonneg _))
    (Real.rpow_nonneg hlog _)

/-- The squared Euclidean weight reduces `Wt 4 1` to `Wt 2 1`, with the
logarithmic factor unchanged. -/
theorem sqEuclid_mul_le_case3Near {d : ℕ} (x : Fin d → ℤ) (Cf : ℝ) (hCf : 0 ≤ Cf) :
    sqEuclid x * (Cf * Wt 4 1 ‖x‖) ≤ (d : ℝ) * Cf * Wt 2 1 ‖x‖ := by
  have hn : 0 ≤ ‖x‖ := norm_nonneg x
  have hb : 0 < 1 + ‖x‖ := by linarith
  have hs : 0 ≤ sqEuclid x := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hw : 0 ≤ Wt 4 1 ‖x‖ := Wt_nonneg hn
  have hmul := mul_le_mul (sqEuclid_le_card_mul_norm_sq x)
    (le_refl (Cf * Wt 4 1 ‖x‖)) (mul_nonneg hCf hw)
    (mul_nonneg (Nat.cast_nonneg d) (sq_nonneg ‖x‖))
  calc
    sqEuclid x * (Cf * Wt 4 1 ‖x‖)
        ≤ ((d : ℝ) * ‖x‖ ^ 2) * (Cf * Wt 4 1 ‖x‖) := hmul
    _ ≤ ((d : ℝ) * (1 + ‖x‖) ^ 2) * (Cf * Wt 4 1 ‖x‖) := by
      gcongr
      nlinarith
    _ = (d : ℝ) * Cf * ((1 + ‖x‖) ^ (2 : ℕ) *
        ((1 + ‖x‖) ^ (-(4 : ℝ)) * LamR ‖x‖ ^ (-(1 : ℝ)))) := by
      rw [show Wt 4 1 ‖x‖ = (1 + ‖x‖) ^ (-(4 : ℝ)) * LamR ‖x‖ ^ (-(1 : ℝ)) from rfl]
      ring
    _ = (d : ℝ) * Cf * (((1 + ‖x‖) ^ (2 : ℕ) * (1 + ‖x‖) ^ (-(4 : ℝ))) *
        LamR ‖x‖ ^ (-(1 : ℝ))) := by ring
    _ = (d : ℝ) * Cf * Wt 2 1 ‖x‖ := by
      rw [show Wt 2 1 ‖x‖ = (1 + ‖x‖) ^ (-(2 : ℝ)) * LamR ‖x‖ ^ (-(1 : ℝ)) from rfl]
      rw [← Real.rpow_two, ← Real.rpow_add hb]
      congr 3
      ring

/-- In the far region, cancellation of the power leaves precisely the inverse
square logarithm at `1+R`. -/
theorem sqEuclid_mul_case3Wt_le_far {d : ℕ} (x z : Fin d → ℤ) (q R K₂ : ℝ)
    (hK₂ : 0 ≤ K₂) (hq : 0 ≤ q) (hR : 0 < R)
    (hz : ‖z‖ ≤ q * R) (hfar : R < 1 + ‖z - x‖) :
    sqEuclid x * (K₂ * Wt 2 2 ‖z - x‖) ≤
      (d : ℝ) * K₂ * (1 + q) ^ 2 * (Real.log (1 + R)) ^ (-2 : ℝ) := by
  let u := ‖z - x‖
  have hu : 0 ≤ u := norm_nonneg _
  have hb : 0 < 1 + u := by linarith
  change R < 1 + u at hfar
  have hcomp := one_add_norm_le_one_add_q x z q R hq hz hfar
  change 1 + ‖x‖ ≤ (1 + q) * (1 + u) at hcomp
  have hsquare : sqEuclid x ≤ (d : ℝ) * ((1 + q) * (1 + u)) ^ 2 := by
    calc
      sqEuclid x ≤ (d : ℝ) * ‖x‖ ^ 2 := sqEuclid_le_card_mul_norm_sq x
      _ ≤ (d : ℝ) * (1 + ‖x‖) ^ 2 := by
        gcongr
        nlinarith [norm_nonneg x]
      _ ≤ (d : ℝ) * ((1 + q) * (1 + u)) ^ 2 := by
        gcongr
  have hlogpos : 0 < Real.log (1 + R) := Real.log_pos (by linarith)
  have hlogcmp : Real.log (1 + R) ≤ LamR u := by
    unfold LamR u
    exact Real.log_le_log (by linarith) (by linarith)
  have hlogpow : LamR u ^ (-2 : ℝ) ≤ (Real.log (1 + R)) ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hlogpos hlogcmp (by norm_num)
  have hw : 0 ≤ Wt 2 2 u := Wt_nonneg hu
  have hmul := mul_le_mul_of_nonneg_right hsquare (mul_nonneg hK₂ hw)
  calc
    sqEuclid x * (K₂ * Wt 2 2 u)
        ≤ ((d : ℝ) * ((1 + q) * (1 + u)) ^ 2) * (K₂ * Wt 2 2 u) := hmul
    _ ≤ ((d : ℝ) * ((1 + q) * (1 + u)) ^ 2) *
        (K₂ * ((1 + u) ^ (-2 : ℝ) * (Real.log (1 + R)) ^ (-2 : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hK₂
      unfold Wt
      exact mul_le_mul_of_nonneg_left hlogpow (Real.rpow_nonneg (by linarith) _)
    _ = (d : ℝ) * K₂ * (1 + q) ^ 2 *
        (((1 + u) ^ (2 : ℕ) * (1 + u) ^ (-2 : ℝ)) *
          (Real.log (1 + R)) ^ (-2 : ℝ)) := by ring
    _ = (d : ℝ) * K₂ * (1 + q) ^ 2 * (Real.log (1 + R)) ^ (-2 : ℝ) := by
      have hpow : (1 + u) ^ (2 : ℕ) * (1 + u) ^ (-2 : ℝ) = 1 := by
        rw [← Real.rpow_two, ← Real.rpow_add hb]
        norm_num
      rw [hpow, one_mul]

/-- Real first-convolution bound from the source-shaped shell hypothesis. -/
theorem convolution_two_case3Shell_bound {t : (Fin 6 → ℤ) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (htnn : ∀ x, 0 ≤ t x) (ht1 : ∀ x, t x ≤ 1)
    (ht : ∀ x, 2 ≤ ‖x‖ → t x ≤ C * ‖x‖ ^ (-(6 : ℝ) + 2) * (Real.log ‖x‖)⁻¹)
    (u : Fin 6 → ℤ) :
    Summable (fun y => t y * t (u - y)) ∧
      |∑' y, t y * t (u - y)| ≤ case3TwoConst C * Wt 2 2 ‖u‖ := by
  have hbd : ∀ x, |t x| ≤ HD.Case3.case3ShellConst 6 C *
      Wt (((6 : ℕ) : ℝ) - 2) 1 ‖x‖ := by
    intro x
    exact HD.Case3.abs_le_conv_wt_of_case3Shell (d := 6) (by norm_num) hC htnn ht1 ht x
  have h := HD.Case3.convolution_two_of_wt_bound (t := t)
    (Cf := HD.Case3.case3ShellConst 6 C) (d := 6) (by norm_num)
    (HD.Case3.case3ShellConst_nonneg hC) hbd u
  refine ⟨h.1, ?_⟩
  calc
    |∑' y, t y * t (u - y)| ≤ HD.Case3.case3ShellConst 6 C *
        HD.Case3.case3ShellConst 6 C * (convConst 6 2 2 1 1 * Wt 2 2 ‖u‖) := by
      simpa only [show ((6 : ℕ) : ℝ) - 2 = (4 : ℝ) by norm_num,
        show ((6 : ℕ) : ℝ) - 4 = (2 : ℝ) by norm_num] using h.2
    _ = case3TwoConst C * Wt 2 2 ‖u‖ := by
      unfold case3TwoConst
      ring

/-- The same first-convolution bound after exact `ENNReal.ofReal` conversion. -/
theorem tsum_ofReal_case3Conv_le {t : (Fin 6 → ℤ) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (htnn : ∀ x, 0 ≤ t x) (ht1 : ∀ x, t x ≤ 1)
    (ht : ∀ x, 2 ≤ ‖x‖ → t x ≤ C * ‖x‖ ^ (-(6 : ℝ) + 2) * (Real.log ‖x‖)⁻¹)
    (u : Fin 6 → ℤ) :
    (∑' y, ENNReal.ofReal (t y) * ENNReal.ofReal (t (u - y))) ≤
      ENNReal.ofReal (case3TwoConst C * Wt 2 2 ‖u‖) := by
  have hreal := convolution_two_case3Shell_bound hC htnn ht1 ht u
  calc
    (∑' y, ENNReal.ofReal (t y) * ENNReal.ofReal (t (u - y))) =
        ∑' y, ENNReal.ofReal (t y * t (u - y)) := by
      apply tsum_congr
      intro y
      rw [ENNReal.ofReal_mul (htnn y)]
    _ = ENNReal.ofReal (∑' y, t y * t (u - y)) := by
      symm
      exact ENNReal.ofReal_tsum_of_nonneg
        (fun y => mul_nonneg (htnn y) (htnn (u - y))) hreal.1
    _ ≤ ENNReal.ofReal (case3TwoConst C * Wt 2 2 ‖u‖) :=
      ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hreal.2)

/-- Every cutoff two-point value is bounded by the Case-3 shell profile. -/
theorem cutTwoPoint_le_case3Wt (M : SourceModelData) (hd6 : M.d = 6) {C : ℝ}
    (hC : 0 ≤ C)
    (hHD : ∀ z : M.V, 2 ≤ ‖z‖ →
      twoPointFunction M.kernel M.kernel_nonneg M.betaCrit 0 z ≤
        ENNReal.ofReal (C * ‖z‖ ^ (-(6 : ℝ) + 2) * (Real.log ‖z‖)⁻¹))
    (r : ℝ) (x : M.V) :
    M.cutTwoPoint r 0 x ≤ HD.Case3.case3ShellConst 6 C * Wt 4 1 ‖x‖ := by
  obtain ⟨d, hd1, α, hα, S, K, K0, K1, K2, K3, K4⟩ := M
  subst hd6
  let M6 : SourceModelData := ⟨6, hd1, α, hα, S, K, K0, K1, K2, K3, K4⟩
  change M6.cutTwoPoint r 0 x ≤ HD.Case3.case3ShellConst 6 C * Wt 4 1 ‖x‖
  have hHD6 : ∀ z : M6.V, 2 ≤ ‖z‖ →
      twoPointFunction M6.kernel M6.kernel_nonneg M6.betaCrit 0 z ≤
        ENNReal.ofReal (C * ‖z‖ ^ (-(6 : ℝ) + 2) * (Real.log ‖z‖)⁻¹) := hHD
  have ht : ∀ z : M6.V, 2 ≤ ‖z‖ → HD.litT M6.kernel M6.kernel_nonneg M6.betaCrit z ≤
      C * ‖z‖ ^ (-(6 : ℝ) + 2) * (Real.log ‖z‖)⁻¹ :=
    fun z hz => HD.litT_le_of_HD_shell hC hHD6 hz
  have hmajor := HD.Case3.abs_le_conv_wt_of_case3Shell
    (t := HD.litT M6.kernel M6.kernel_nonneg M6.betaCrit)
    (d := 6) (by norm_num) hC (HD.litT_nonneg _ _ _) (HD.litT_le_one _ _ _) ht x
  rw [abs_of_nonneg (HD.litT_nonneg _ _ _ _)] at hmajor
  have hmajor' : M6.twoPoint M6.betaCrit 0 x ≤
      HD.Case3.case3ShellConst 6 C * Wt 4 1 ‖x‖ := by
    rw [M6.twoPoint_eq_litT]
    simpa only [show ((6 : ℕ) : ℝ) - 2 = (4 : ℝ) by norm_num] using hmajor
  exact (M6.cutTwoPoint_le_twoPoint r 0 x).trans hmajor'

/-- The uncut twofold two-point convolution at a configured dimension-six model. -/
theorem uncutConvE_le_case3 (M : SourceModelData) (hd6 : M.d = 6) {C : ℝ}
    (hC : 0 ≤ C)
    (hHD : ∀ z : M.V, 2 ≤ ‖z‖ →
      twoPointFunction M.kernel M.kernel_nonneg M.betaCrit 0 z ≤
        ENNReal.ofReal (C * ‖z‖ ^ (-(6 : ℝ) + 2) * (Real.log ‖z‖)⁻¹))
    (u : M.V) :
    (∑' y, M.twoPointE M.betaCrit 0 y * M.twoPointE M.betaCrit 0 (u - y)) ≤
      ENNReal.ofReal (case3TwoConst C * Wt 2 2 ‖u‖) := by
  obtain ⟨d, hd1, α, hα, S, K, K0, K1, K2, K3, K4⟩ := M
  subst hd6
  let M6 : SourceModelData := ⟨6, hd1, α, hα, S, K, K0, K1, K2, K3, K4⟩
  change (∑' y, M6.twoPointE M6.betaCrit 0 y * M6.twoPointE M6.betaCrit 0 (u - y)) ≤
    ENNReal.ofReal (case3TwoConst C * Wt 2 2 ‖u‖)
  let t := HD.litT M6.kernel M6.kernel_nonneg M6.betaCrit
  have hHD6 : ∀ z : M6.V, 2 ≤ ‖z‖ →
      twoPointFunction M6.kernel M6.kernel_nonneg M6.betaCrit 0 z ≤
        ENNReal.ofReal (C * ‖z‖ ^ (-(6 : ℝ) + 2) * (Real.log ‖z‖)⁻¹) := hHD
  have ht : ∀ z : M6.V, 2 ≤ ‖z‖ → t z ≤
      C * ‖z‖ ^ (-(6 : ℝ) + 2) * (Real.log ‖z‖)⁻¹ :=
    fun z hz => HD.litT_le_of_HD_shell hC hHD6 hz
  calc
    (∑' y, M6.twoPointE M6.betaCrit 0 y * M6.twoPointE M6.betaCrit 0 (u - y)) =
        ∑' y, ENNReal.ofReal (t y) * ENNReal.ofReal (t (u - y)) := by
      apply tsum_congr
      intro y
      rw [twoPointE_zero_eq_ofReal_litT, twoPointE_zero_eq_ofReal_litT]
    _ ≤ ENNReal.ofReal (case3TwoConst C * Wt 2 2 ‖u‖) :=
      tsum_ofReal_case3Conv_le hC (HD.litT_nonneg _ _ _) (HD.litT_le_one _ _ _) ht u

/-- Cutoff domination and exact translation reindexing give the Case-3 inner bound. -/
theorem cutoffInnerE_le_case3 (M : SourceModelData) (hd6 : M.d = 6) {C : ℝ}
    (hC : 0 ≤ C)
    (hHD : ∀ z : M.V, 2 ≤ ‖z‖ →
      twoPointFunction M.kernel M.kernel_nonneg M.betaCrit 0 z ≤
        ENNReal.ofReal (C * ‖z‖ ^ (-(6 : ℝ) + 2) * (Real.log ‖z‖)⁻¹))
    (r : ℝ) (x z : M.V) :
    (∑' y, M.cutTwoPointE r x y * M.cutTwoPointE r y z) ≤
      ENNReal.ofReal (case3TwoConst C * Wt 2 2 ‖z - x‖) := by
  calc
    (∑' y, M.cutTwoPointE r x y * M.cutTwoPointE r y z) ≤
        ∑' y, M.twoPointE M.betaCrit x y * M.twoPointE M.betaCrit y z := by
      refine ENNReal.tsum_le_tsum fun y => ?_
      exact mul_le_mul (M.cutTwoPointE_le_twoPointE r x y)
        (M.cutTwoPointE_le_twoPointE r y z) bot_le bot_le
    _ = ∑' y, M.twoPointE M.betaCrit 0 (y - x) *
        M.twoPointE M.betaCrit 0 ((z - x) - (y - x)) := by
      apply tsum_congr
      intro y
      have harg : z - y = (z - x) - (y - x) := by abel
      rw [twoPointE_eq_origin M x y, twoPointE_eq_origin M y z, harg]
    _ = ∑' a, M.twoPointE M.betaCrit 0 a *
        M.twoPointE M.betaCrit 0 ((z - x) - a) := by
      simpa only [Equiv.subRight_apply] using
        (Equiv.tsum_eq (Equiv.subRight x)
          (fun a => M.twoPointE M.betaCrit 0 a *
            M.twoPointE M.betaCrit 0 ((z - x) - a)))
    _ ≤ ENNReal.ofReal (case3TwoConst C * Wt 2 2 ‖z - x‖) :=
      uncutConvE_le_case3 M hd6 hC hHD (z - x)

/-- Pull out the outer factor and apply the HD-derived Case-3 inner convolution bound. -/
theorem weightedTriangleX_le_afterInner_case3 (M : SourceModelData) (hd6 : M.d = 6)
    {C : ℝ} (hC : 0 ≤ C)
    (hHD : ∀ z : M.V, 2 ≤ ‖z‖ →
      twoPointFunction M.kernel M.kernel_nonneg M.betaCrit 0 z ≤
        ENNReal.ofReal (C * ‖z‖ ^ (-(6 : ℝ) + 2) * (Real.log ‖z‖)⁻¹))
    (r : ℝ) (z : M.V) :
    weightedTriangleX M r z ≤
      ∑' x : M.V, (ENNReal.ofReal (sqEuclid x) * M.cutTwoPointE r 0 x) *
        ENNReal.ofReal (case3TwoConst C * Wt 2 2 ‖z - x‖) := by
  calc
    weightedTriangleX M r z =
        ∑' x : M.V, (ENNReal.ofReal (sqEuclid x) * M.cutTwoPointE r 0 x) *
          (∑' y, M.cutTwoPointE r x y * M.cutTwoPointE r y z) := by
      apply tsum_congr
      intro x
      calc
        (∑' y, ENNReal.ofReal (sqEuclid x) * M.cutTwoPointE r 0 x *
            M.cutTwoPointE r x y * M.cutTwoPointE r y z) =
            ∑' y, (ENNReal.ofReal (sqEuclid x) * M.cutTwoPointE r 0 x) *
              (M.cutTwoPointE r x y * M.cutTwoPointE r y z) := by
          apply tsum_congr
          intro y
          ring
        _ = (ENNReal.ofReal (sqEuclid x) * M.cutTwoPointE r 0 x) *
            (∑' y, M.cutTwoPointE r x y * M.cutTwoPointE r y z) :=
          ENNReal.tsum_mul_left
    _ ≤ ∑' x : M.V, (ENNReal.ofReal (sqEuclid x) * M.cutTwoPointE r 0 x) *
        ENNReal.ofReal (case3TwoConst C * Wt 2 2 ‖z - x‖) := by
      refine ENNReal.tsum_le_tsum fun x => ?_
      exact mul_le_mul le_rfl (cutoffInnerE_le_case3 M hd6 hC hHD r x z) bot_le bot_le

/-- The pointwise near majorant with the exact `Wt 2 1` and `Wt 2 2` factors. -/
theorem afterInner_le_case3Near (M : SourceModelData) (hd6 : M.d = 6) {C : ℝ}
    (hC : 0 ≤ C)
    (hHD : ∀ z : M.V, 2 ≤ ‖z‖ →
      twoPointFunction M.kernel M.kernel_nonneg M.betaCrit 0 z ≤
        ENNReal.ofReal (C * ‖z‖ ^ (-(6 : ℝ) + 2) * (Real.log ‖z‖)⁻¹))
    (r : ℝ) (z x : M.V) :
    (ENNReal.ofReal (sqEuclid x) * M.cutTwoPointE r 0 x) *
        ENNReal.ofReal (case3TwoConst C * Wt 2 2 ‖z - x‖) ≤
      ENNReal.ofReal (case3NearConst M C) *
        ENNReal.ofReal (Wt 2 1 ‖x‖ * Wt 2 2 ‖z - x‖) := by
  let τ := M.cutTwoPoint r 0 x
  let Cf := HD.Case3.case3ShellConst 6 C
  let K₂ := case3TwoConst C
  let wx := Wt 2 1 ‖x‖
  let wu := Wt 2 2 ‖z - x‖
  have hs : 0 ≤ sqEuclid x := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hτ : 0 ≤ τ := M.cutTwoPoint_nonneg r 0 x
  have hCf : 0 ≤ Cf := HD.Case3.case3ShellConst_nonneg hC
  have hK₂ : 0 ≤ K₂ := case3TwoConst_nonneg hC
  have hwu : 0 ≤ wu := Wt_nonneg (norm_nonneg _)
  have hww : 0 ≤ wx * wu := mul_nonneg (Wt_nonneg (norm_nonneg _)) hwu
  have hbound : τ ≤ Cf * Wt 4 1 ‖x‖ := cutTwoPoint_le_case3Wt M hd6 hC hHD r x
  have hnear : sqEuclid x * τ ≤ (M.d : ℝ) * Cf * wx := by
    calc
      sqEuclid x * τ ≤ sqEuclid x * (Cf * Wt 4 1 ‖x‖) :=
        mul_le_mul_of_nonneg_left hbound hs
      _ ≤ (M.d : ℝ) * Cf * wx := sqEuclid_mul_le_case3Near x Cf hCf
  have hreal : sqEuclid x * τ * (K₂ * wu) ≤ case3NearConst M C * (wx * wu) := by
    calc
      sqEuclid x * τ * (K₂ * wu) ≤ ((M.d : ℝ) * Cf * wx) * (K₂ * wu) :=
        mul_le_mul_of_nonneg_right hnear (mul_nonneg hK₂ hwu)
      _ = case3NearConst M C * (wx * wu) := by
        simp only [case3NearConst, K₂, Cf]
        ring
  have hn : 0 ≤ case3NearConst M C := case3NearConst_nonneg M hC
  rw [M.cutTwoPointE_eq_ofReal]
  calc
    (ENNReal.ofReal (sqEuclid x) * ENNReal.ofReal τ) * ENNReal.ofReal (K₂ * wu) =
        ENNReal.ofReal (sqEuclid x * τ * (K₂ * wu)) := by
      rw [ENNReal.ofReal_mul (mul_nonneg hs hτ), ENNReal.ofReal_mul hs]
    _ ≤ ENNReal.ofReal (case3NearConst M C * (wx * wu)) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (case3NearConst M C) * ENNReal.ofReal (wx * wu) :=
      ENNReal.ofReal_mul hn

/-- The far majorant, retaining the cutoff two-point factor whose sum is the
exact cutoff first moment. -/
theorem afterInner_le_case3Far (M : SourceModelData) {C : ℝ} (hC : 0 ≤ C)
    (r q R : ℝ) (z x : M.V) (hq : 0 ≤ q) (hR : 0 < R)
    (hz : ‖z‖ ≤ q * R) (hfar : R < 1 + ‖z - x‖) :
    (ENNReal.ofReal (sqEuclid x) * M.cutTwoPointE r 0 x) *
        ENNReal.ofReal (case3TwoConst C * Wt 2 2 ‖z - x‖) ≤
      ENNReal.ofReal (case3FarConst M C q R) * M.cutTwoPointE r 0 x := by
  let τ := M.cutTwoPoint r 0 x
  let K₂ := case3TwoConst C
  let wu := Wt 2 2 ‖z - x‖
  have hs : 0 ≤ sqEuclid x := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hτ : 0 ≤ τ := M.cutTwoPoint_nonneg r 0 x
  have hK₂ : 0 ≤ K₂ := case3TwoConst_nonneg hC
  have hwu : 0 ≤ wu := Wt_nonneg (norm_nonneg _)
  have hfarReal : sqEuclid x * (K₂ * wu) ≤
      (M.d : ℝ) * K₂ * (1 + q) ^ 2 * (Real.log (1 + R)) ^ (-2 : ℝ) :=
    sqEuclid_mul_case3Wt_le_far x z q R K₂ hK₂ hq hR hz hfar
  have hreal : sqEuclid x * τ * (K₂ * wu) ≤ case3FarConst M C q R * τ := by
    calc
      sqEuclid x * τ * (K₂ * wu) = τ * (sqEuclid x * (K₂ * wu)) := by ring
      _ ≤ τ * ((M.d : ℝ) * K₂ * (1 + q) ^ 2 *
          (Real.log (1 + R)) ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left hfarReal hτ
      _ = case3FarConst M C q R * τ := by
        simp only [case3FarConst, K₂]
        ring
  have hfc : 0 ≤ case3FarConst M C q R := case3FarConst_nonneg M hC hR
  rw [M.cutTwoPointE_eq_ofReal]
  calc
    (ENNReal.ofReal (sqEuclid x) * ENNReal.ofReal τ) * ENNReal.ofReal (K₂ * wu) =
        ENNReal.ofReal (sqEuclid x * τ * (K₂ * wu)) := by
      rw [ENNReal.ofReal_mul (mul_nonneg hs hτ), ENNReal.ofReal_mul hs]
    _ ≤ ENNReal.ofReal (case3FarConst M C q R * τ) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (case3FarConst M C q R) * ENNReal.ofReal τ :=
      ENNReal.ofReal_mul hfc

/-- **Case-3 `z-x`-window near/far estimate.**  The first term retains the
explicit near lattice sum; the second has factor `(log (1+R))⁻²` times the
exact cutoff first moment, with no finiteness premise. -/
theorem weightedTriangleX_le_case3Near_add_far (M : SourceModelData) (hd6 : M.d = 6)
    {C : ℝ} (hC : 0 ≤ C)
    (hHD : ∀ z : M.V, 2 ≤ ‖z‖ →
      twoPointFunction M.kernel M.kernel_nonneg M.betaCrit 0 z ≤
        ENNReal.ofReal (C * ‖z‖ ^ (-(6 : ℝ) + 2) * (Real.log ‖z‖)⁻¹))
    (r q R : ℝ) (z : M.V) (hq : 0 ≤ q) (hR : 0 < R) (hz : ‖z‖ ≤ q * R) :
    weightedTriangleX M r z ≤
      ENNReal.ofReal (case3NearConst M C) * case3Near M z R +
        ENNReal.ofReal (case3FarConst M C q R) * M.cutMoment 1 r := by
  calc
    weightedTriangleX M r z ≤
        ∑' x : M.V, (ENNReal.ofReal (sqEuclid x) * M.cutTwoPointE r 0 x) *
          ENNReal.ofReal (case3TwoConst C * Wt 2 2 ‖z - x‖) :=
      weightedTriangleX_le_afterInner_case3 M hd6 hC hHD r z
    _ ≤ ∑' x : M.V, if 1 + ‖z - x‖ ≤ R then
        ENNReal.ofReal (case3NearConst M C) *
          ENNReal.ofReal (Wt 2 1 ‖x‖ * Wt 2 2 ‖z - x‖)
        else ENNReal.ofReal (case3FarConst M C q R) * M.cutTwoPointE r 0 x := by
      refine ENNReal.tsum_le_tsum fun x => ?_
      by_cases hx : 1 + ‖z - x‖ ≤ R
      · simpa only [hx, ite_true] using afterInner_le_case3Near M hd6 hC hHD r z x
      · have hxfar : R < 1 + ‖z - x‖ := lt_of_not_ge hx
        simpa only [hx, hxfar, ite_false] using
          afterInner_le_case3Far M hC r q R z x hq hR hz hxfar
    _ = ∑' x : M.V, ((if 1 + ‖z - x‖ ≤ R then
          ENNReal.ofReal (case3NearConst M C) *
            ENNReal.ofReal (Wt 2 1 ‖x‖ * Wt 2 2 ‖z - x‖) else 0) +
        (if R < 1 + ‖z - x‖ then
          ENNReal.ofReal (case3FarConst M C q R) * M.cutTwoPointE r 0 x else 0)) := by
      apply tsum_congr
      intro x
      by_cases hx : 1 + ‖z - x‖ ≤ R
      · have hxfar : ¬ R < 1 + ‖z - x‖ := not_lt_of_ge hx
        simp [hx, hxfar]
      · have hxfar : R < 1 + ‖z - x‖ := lt_of_not_ge hx
        simp [hx, hxfar]
    _ = (∑' x : M.V, if 1 + ‖z - x‖ ≤ R then
          ENNReal.ofReal (case3NearConst M C) *
            ENNReal.ofReal (Wt 2 1 ‖x‖ * Wt 2 2 ‖z - x‖) else 0) +
        (∑' x : M.V, if R < 1 + ‖z - x‖ then
          ENNReal.ofReal (case3FarConst M C q R) * M.cutTwoPointE r 0 x else 0) :=
      ENNReal.tsum_add
    _ = ENNReal.ofReal (case3NearConst M C) * case3Near M z R +
        ENNReal.ofReal (case3FarConst M C q R) *
          (∑' x : M.V, if R < 1 + ‖z - x‖ then M.cutTwoPointE r 0 x else 0) := by
      congr 1
      · rw [case3Near, ← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro x
        by_cases hx : 1 + ‖z - x‖ ≤ R <;> simp [hx]
      · rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro x
        by_cases hx : R < 1 + ‖z - x‖ <;> simp [hx]
    _ ≤ ENNReal.ofReal (case3NearConst M C) * case3Near M z R +
        ENNReal.ofReal (case3FarConst M C q R) * (∑' x : M.V, M.cutTwoPointE r 0 x) := by
      apply add_le_add_right
      apply mul_le_mul le_rfl _ bot_le bot_le
      refine ENNReal.tsum_le_tsum fun x => ?_
      by_cases hx : R < 1 + ‖z - x‖ <;> simp [hx]
    _ = ENNReal.ofReal (case3NearConst M C) * case3Near M z R +
        ENNReal.ofReal (case3FarConst M C q R) * M.cutMoment 1 r := by
      rw [M.tsum_cutTwoPointE_eq_cutMoment]

/-- Source-radius side conditions `r≥2`, `z∈B_r` and `R≥2r`, with the far
coefficient and the exact cutoff first moment unchanged. -/
theorem weightedTriangleX_le_case3Near_add_far_sourceBall (M : SourceModelData)
    (hd6 : M.d = 6) {C : ℝ} (hC : 0 ≤ C)
    (hHD : ∀ z : M.V, 2 ≤ ‖z‖ →
      twoPointFunction M.kernel M.kernel_nonneg M.betaCrit 0 z ≤
        ENNReal.ofReal (C * ‖z‖ ^ (-(6 : ℝ) + 2) * (Real.log ‖z‖)⁻¹))
    (r R : ℝ) (z : M.V) (hr : 2 ≤ r) (hR : 2 * r ≤ R) (hz : z ∈ M.ball r) :
    weightedTriangleX M r z ≤
      ENNReal.ofReal (case3NearConst M C) * case3Near M z R +
        ENNReal.ofReal (case3FarConst M C (1 / (2 * srcLowerUnit M.S)) R) *
          M.cutMoment 1 r := by
  have hc : 0 < srcLowerUnit M.S := srcLowerUnit_pos M.S M.hd
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by linarith
  have hzS : M.S.ρ (toVec z) ≤ r := hz
  have hlow := srcLowerUnit_mul_linfNorm_le M.S M.hd z
  rw [← coe_norm_eq_linfNorm] at hlow
  have hn : srcLowerUnit M.S * ‖z‖ ≤ r := hlow.trans hzS
  have hq : 0 ≤ 1 / (2 * srcLowerUnit M.S) := by positivity
  have hzq : ‖z‖ ≤ (1 / (2 * srcLowerUnit M.S)) * R := by
    have hdiv : ‖z‖ ≤ R / (2 * srcLowerUnit M.S) := by
      apply (le_div_iff₀ (show 0 < 2 * srcLowerUnit M.S by positivity)).2
      nlinarith
    calc
      ‖z‖ ≤ R / (2 * srcLowerUnit M.S) := hdiv
      _ = (1 / (2 * srcLowerUnit M.S)) * R := by field_simp
  exact weightedTriangleX_le_case3Near_add_far M hd6 hC hHD r
    (1 / (2 * srcLowerUnit M.S)) R z hq hR0 hzq

/-- **The same near/far estimate from the paper's literal source-norm HD(3)
premise.**  The existing source-norm transfer supplies the shell hypothesis;
its explicit threshold constant is retained everywhere. -/
theorem weightedTriangleX_le_case3Near_add_far_sourceBall_of_HD3
    (M : SourceModelData) (hd6 : M.d = 6) {C : ℝ} (hC : 0 < C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (Real.log (M.S.ρ (toVec (x - y))))⁻¹ *
        (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (r R : ℝ) (z : M.V) (hr : 2 ≤ r) (hR : 2 * r ≤ R) (hz : z ∈ M.ball r) :
    weightedTriangleX M r z ≤
      ENNReal.ofReal (case3NearConst M (case3SrcConst M.d C M.S)) * case3Near M z R +
        ENNReal.ofReal (case3FarConst M (case3SrcConst M.d C M.S)
          (1 / (2 * srcLowerUnit M.S)) R) * M.cutMoment 1 r := by
  have hHDsup : ∀ z : M.V, 2 ≤ ‖z‖ →
      twoPointFunction M.kernel M.kernel_nonneg M.betaCrit 0 z ≤
        ENNReal.ofReal (case3SrcConst M.d C M.S * ‖z‖ ^ (-(M.d : ℝ) + 2) *
          (Real.log ‖z‖)⁻¹) := by
    intro w hw
    exact HD3_to_supNorm (M := M) (β := M.betaCrit) (by omega) hC hHD hw
  have hHD6 : ∀ z : M.V, 2 ≤ ‖z‖ →
      twoPointFunction M.kernel M.kernel_nonneg M.betaCrit 0 z ≤
        ENNReal.ofReal (case3SrcConst M.d C M.S * ‖z‖ ^ (-(6 : ℝ) + 2) *
          (Real.log ‖z‖)⁻¹) := by
    intro w hw
    convert hHDsup w hw using 1
    norm_num [hd6]
  exact weightedTriangleX_le_case3Near_add_far_sourceBall M hd6
    (case3SrcConst_pos M.d C M.S).le hHD6 r R z hr hR hz

end PercLib.CriticalLRP.Orchestration.I512

#print axioms PercLib.CriticalLRP.Orchestration.I512.case3TwoConst_nonneg
#print axioms PercLib.CriticalLRP.Orchestration.I512.sqEuclid_mul_le_case3Near
#print axioms PercLib.CriticalLRP.Orchestration.I512.sqEuclid_mul_case3Wt_le_far

#print axioms PercLib.CriticalLRP.Orchestration.I512.convolution_two_case3Shell_bound
#print axioms PercLib.CriticalLRP.Orchestration.I512.uncutConvE_le_case3
#print axioms PercLib.CriticalLRP.Orchestration.I512.cutoffInnerE_le_case3
#print axioms PercLib.CriticalLRP.Orchestration.I512.weightedTriangleX_le_afterInner_case3
#print axioms PercLib.CriticalLRP.Orchestration.I512.weightedTriangleX_le_case3Near_add_far
#print axioms PercLib.CriticalLRP.Orchestration.I512.weightedTriangleX_le_case3Near_add_far_sourceBall
#print axioms PercLib.CriticalLRP.Orchestration.I512.weightedTriangleX_le_case3Near_add_far_sourceBall_of_HD3
