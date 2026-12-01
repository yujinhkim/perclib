/-
Accepted and independently rebuilt from Ultramath `smx52mqyn`, member `m5`.
Production review base `e2d8db9dc6fd4e35cfa4ab1ca013ca41ffd21944`;
reviewed scratch sources in
`.ultramath/smx52mqyn/m5/PercLib/CriticalLRP/Analysis/GyrationMoments/WeightedTriangle/Case3/`,
including `Comparison.lean`.

Case 3 of Lemma I.5.12: comparison of the literal source near window with the
production `z - x` near window.  Source: arXiv:2508.18807v1, p. 65.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.Case3.Near

/-!
# Case-3 source-window comparison

The literal near window `‖x‖ ≤ R` is dominated by the production `z - x`
window at the enlarged radius `1 + ‖z‖ + R`.  In the complementary source-far
region, points which are not in the production far region form an explicit
annulus.  That annulus is bounded by the original production near kernel at
radius `R`; it is not discarded or identified with the literal near window.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false

@[expose] public section

open scoped ENNReal BigOperators

namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv

/-- The literal paper near window is contained in the production near window
at radius `1 + ‖z‖ + R`.  The two underlying summands are identical. -/
theorem case3SourceWindow_le_case3Near_enlarged (M : SourceModelData)
    (z : M.V) (R : ℝ) :
    (∑' x : M.V, if ‖x‖ ≤ R then ENNReal.ofReal
      (Wt 2 1 ‖x‖ * Wt 2 2 ‖z - x‖) else 0) ≤
      case3Near M z (1 + ‖z‖ + R) := by
  rw [case3Near]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : ‖x‖ ≤ R
  · have htri : ‖z - x‖ ≤ ‖z‖ + ‖x‖ := norm_sub_le z x
    have hnear : 1 + ‖z - x‖ ≤ 1 + ‖z‖ + R := by linarith
    simp only [hx, hnear, ite_true]
    exact le_rfl
  · have hnear : 0 ≤ if 1 + ‖z - x‖ ≤ 1 + ‖z‖ + R then ENNReal.ofReal
        (Wt 2 1 ‖x‖ * Wt 2 2 ‖z - x‖) else 0 := bot_le
    simpa only [hx, ite_false] using hnear

/-- **Exact source-window comparison with an explicit annulus.**  The first
sum uses the paper's literal condition `‖x‖ ≤ R`.  The `case3Near` term is an
upper bound for the additional annulus `R < ‖x‖` and `1 + ‖z-x‖ ≤ R`; it need
not equal that annulus sum.  Only the third, simultaneously source-far and
production-far region is charged to the cutoff first moment. -/
theorem weightedTriangleX_le_case3_sourceWindow_add_annulus_add_far
    (M : SourceModelData) (hd6 : M.d = 6) {C : ℝ} (hC : 0 ≤ C)
    (hHD : ∀ z : M.V, 2 ≤ ‖z‖ →
      twoPointFunction M.kernel M.kernel_nonneg M.betaCrit 0 z ≤
        ENNReal.ofReal (C * ‖z‖ ^ (-(6 : ℝ) + 2) * (Real.log ‖z‖)⁻¹))
    (r q R : ℝ) (z : M.V) (hq : 0 ≤ q) (hR : 0 < R) (hz : ‖z‖ ≤ q * R) :
    weightedTriangleX M r z ≤
      ENNReal.ofReal (case3NearConst M C) *
          (∑' x : M.V, if ‖x‖ ≤ R then ENNReal.ofReal
            (Wt 2 1 ‖x‖ * Wt 2 2 ‖z - x‖) else 0) +
        ENNReal.ofReal (case3NearConst M C) * case3Near M z R +
        ENNReal.ofReal (case3FarConst M C q R) * M.cutMoment 1 r := by
  let A : M.V → ℝ≥0∞ := fun x =>
    (ENNReal.ofReal (sqEuclid x) * M.cutTwoPointE r 0 x) *
      ENNReal.ofReal (case3TwoConst C * Wt 2 2 ‖z - x‖)
  let N : M.V → ℝ≥0∞ := fun x => ENNReal.ofReal
    (Wt 2 1 ‖x‖ * Wt 2 2 ‖z - x‖)
  let cn : ℝ≥0∞ := ENNReal.ofReal (case3NearConst M C)
  let cf : ℝ≥0∞ := ENNReal.ofReal (case3FarConst M C q R)
  calc
    weightedTriangleX M r z ≤ ∑' x : M.V, A x :=
      weightedTriangleX_le_afterInner_case3 M hd6 hC hHD r z
    _ ≤ ∑' x : M.V,
        ((if ‖x‖ ≤ R then cn * N x else 0) +
          (if R < ‖x‖ ∧ 1 + ‖z - x‖ ≤ R then cn * N x else 0) +
          (if R < ‖x‖ ∧ R < 1 + ‖z - x‖ then cf * M.cutTwoPointE r 0 x else 0)) := by
      refine ENNReal.tsum_le_tsum fun x => ?_
      by_cases hx : ‖x‖ ≤ R
      · have hn : A x ≤ cn * N x := afterInner_le_case3Near M hd6 hC hHD r z x
        have hnot : ¬ R < ‖x‖ := not_lt_of_ge hx
        simpa only [hx, hnot, false_and, ite_true, ite_false, add_zero, zero_add] using hn
      · have hxlt : R < ‖x‖ := lt_of_not_ge hx
        by_cases hzx : 1 + ‖z - x‖ ≤ R
        · have hn : A x ≤ cn * N x := afterInner_le_case3Near M hd6 hC hHD r z x
          have hnot : ¬ R < 1 + ‖z - x‖ := not_lt_of_ge hzx
          simpa only [hx, hxlt, hzx, hnot, and_true, and_false, ite_true, ite_false,
            add_zero, zero_add] using hn
        · have hxfar : R < 1 + ‖z - x‖ := lt_of_not_ge hzx
          have hf : A x ≤ cf * M.cutTwoPointE r 0 x :=
            afterInner_le_case3Far M hC r q R z x hq hR hz hxfar
          simpa only [hx, hxlt, hzx, hxfar, and_true, and_false, ite_true, ite_false,
            zero_add, add_zero] using hf
    _ = (∑' x : M.V, if ‖x‖ ≤ R then cn * N x else 0) +
          (∑' x : M.V, if R < ‖x‖ ∧ 1 + ‖z - x‖ ≤ R then cn * N x else 0) +
          (∑' x : M.V, if R < ‖x‖ ∧ R < 1 + ‖z - x‖ then
            cf * M.cutTwoPointE r 0 x else 0) := by
      rw [ENNReal.tsum_add, ENNReal.tsum_add]
    _ = cn * (∑' x : M.V, if ‖x‖ ≤ R then N x else 0) +
          cn * (∑' x : M.V, if R < ‖x‖ ∧ 1 + ‖z - x‖ ≤ R then N x else 0) +
          cf * (∑' x : M.V, if R < ‖x‖ ∧ R < 1 + ‖z - x‖ then
            M.cutTwoPointE r 0 x else 0) := by
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      simp only [mul_ite, mul_zero]
    _ ≤ cn * (∑' x : M.V, if ‖x‖ ≤ R then N x else 0) +
          cn * case3Near M z R + cf * M.cutMoment 1 r := by
      apply add_le_add
      · apply add_le_add_right
        apply mul_le_mul le_rfl _ bot_le bot_le
        rw [case3Near]
        refine ENNReal.tsum_le_tsum fun x => ?_
        by_cases hx : R < ‖x‖ ∧ 1 + ‖z - x‖ ≤ R
        · simp [hx, N]
        · simp [hx]
      · apply mul_le_mul le_rfl _ bot_le bot_le
        calc
          (∑' x : M.V, if R < ‖x‖ ∧ R < 1 + ‖z - x‖ then
              M.cutTwoPointE r 0 x else 0) ≤ ∑' x : M.V, M.cutTwoPointE r 0 x := by
            refine ENNReal.tsum_le_tsum fun x => ?_
            by_cases hx : R < ‖x‖ ∧ R < 1 + ‖z - x‖ <;> simp [hx]
          _ = M.cutMoment 1 r := M.tsum_cutTwoPointE_eq_cutMoment r
    _ = ENNReal.ofReal (case3NearConst M C) *
          (∑' x : M.V, if ‖x‖ ≤ R then ENNReal.ofReal
            (Wt 2 1 ‖x‖ * Wt 2 2 ‖z - x‖) else 0) +
        ENNReal.ofReal (case3NearConst M C) * case3Near M z R +
        ENNReal.ofReal (case3FarConst M C q R) * M.cutMoment 1 r := rfl

/-- Evaluated source-window comparison.  The first displayed near bound is at
`R' = 1 + ‖z‖ + R` and comes from the literal source window.  The second is at
`R` and is precisely the retained annulus contribution. -/
theorem weightedTriangleX_le_case3_sourceWindow_bound_add_far
    (M : SourceModelData) (hd6 : M.d = 6) {C : ℝ} (hC : 0 ≤ C)
    (hHD : ∀ z : M.V, 2 ≤ ‖z‖ →
      twoPointFunction M.kernel M.kernel_nonneg M.betaCrit 0 z ≤
        ENNReal.ofReal (C * ‖z‖ ^ (-(6 : ℝ) + 2) * (Real.log ‖z‖)⁻¹))
    (r q R : ℝ) (z : M.V) (hq : 0 ≤ q) (hR : 1 ≤ R) (hz : ‖z‖ ≤ q * R) :
    weightedTriangleX M r z ≤
      ENNReal.ofReal (case3NearConst M C) * ENNReal.ofReal
        (2 * (1 + CriticalLRPConv.ballShellConst 6 2 2 *
          CriticalLRPConv.ballShellConst 6 2 4) * (q + 2) *
          (1 + ‖z‖ + R) ^ 2 * LamR (1 + ‖z‖ + R) ^ (-3 : ℝ)) +
        ENNReal.ofReal (case3NearConst M C) * ENNReal.ofReal
        (2 * (1 + CriticalLRPConv.ballShellConst 6 2 2 *
          CriticalLRPConv.ballShellConst 6 2 4) * (q + 2) * R ^ 2 *
          LamR R ^ (-3 : ℝ)) +
        ENNReal.ofReal (case3FarConst M C q R) * M.cutMoment 1 r := by
  let R' := 1 + ‖z‖ + R
  have hRR' : R ≤ R' := by dsimp [R']; linarith [norm_nonneg z]
  have hR' : 1 ≤ R' := hR.trans hRR'
  have hz' : ‖z‖ ≤ q * R' := hz.trans (mul_le_mul_of_nonneg_left hRR' hq)
  have hsource := case3SourceWindow_le_case3Near_enlarged M z R
  have hevalR := case3Near_le_ofReal_of_norm_le M hd6 z hq hR hz
  have hevalR' := case3Near_le_ofReal_of_norm_le M hd6 z hq hR' hz'
  calc
    weightedTriangleX M r z ≤
        ENNReal.ofReal (case3NearConst M C) *
            (∑' x : M.V, if ‖x‖ ≤ R then ENNReal.ofReal
              (Wt 2 1 ‖x‖ * Wt 2 2 ‖z - x‖) else 0) +
          ENNReal.ofReal (case3NearConst M C) * case3Near M z R +
          ENNReal.ofReal (case3FarConst M C q R) * M.cutMoment 1 r :=
      weightedTriangleX_le_case3_sourceWindow_add_annulus_add_far
        M hd6 hC hHD r q R z hq (by linarith) hz
    _ ≤ ENNReal.ofReal (case3NearConst M C) * case3Near M z R' +
          ENNReal.ofReal (case3NearConst M C) * case3Near M z R +
          ENNReal.ofReal (case3FarConst M C q R) * M.cutMoment 1 r := by
      exact add_le_add
        (add_le_add (mul_le_mul le_rfl hsource bot_le bot_le) le_rfl) le_rfl
    _ ≤ ENNReal.ofReal (case3NearConst M C) * ENNReal.ofReal
          (2 * (1 + CriticalLRPConv.ballShellConst 6 2 2 *
            CriticalLRPConv.ballShellConst 6 2 4) * (q + 2) * R' ^ 2 *
            LamR R' ^ (-3 : ℝ)) +
          ENNReal.ofReal (case3NearConst M C) * ENNReal.ofReal
          (2 * (1 + CriticalLRPConv.ballShellConst 6 2 2 *
            CriticalLRPConv.ballShellConst 6 2 4) * (q + 2) * R ^ 2 *
            LamR R ^ (-3 : ℝ)) +
          ENNReal.ofReal (case3FarConst M C q R) * M.cutMoment 1 r := by
      exact add_le_add
        (add_le_add
          (mul_le_mul le_rfl hevalR' bot_le bot_le)
          (mul_le_mul le_rfl hevalR bot_le bot_le)) le_rfl
    _ = _ := rfl

/-- Source-radius form of the evaluated comparison, with `r ≥ 2`, `R ≥ 2r`
and `z ∈ B_r` supplying exactly the relative-scale estimate `‖z‖ ≤ qR`. -/
theorem weightedTriangleX_le_case3_sourceWindow_bound_add_far_sourceBall
    (M : SourceModelData) (hd6 : M.d = 6) {C : ℝ} (hC : 0 ≤ C)
    (hHD : ∀ z : M.V, 2 ≤ ‖z‖ →
      twoPointFunction M.kernel M.kernel_nonneg M.betaCrit 0 z ≤
        ENNReal.ofReal (C * ‖z‖ ^ (-(6 : ℝ) + 2) * (Real.log ‖z‖)⁻¹))
    (r R : ℝ) (z : M.V) (hr : 2 ≤ r) (hR : 2 * r ≤ R) (hz : z ∈ M.ball r) :
    weightedTriangleX M r z ≤
      ENNReal.ofReal (case3NearConst M C) * ENNReal.ofReal
        (2 * (1 + CriticalLRPConv.ballShellConst 6 2 2 *
          CriticalLRPConv.ballShellConst 6 2 4) *
          (1 / (2 * srcLowerUnit M.S) + 2) * (1 + ‖z‖ + R) ^ 2 *
          LamR (1 + ‖z‖ + R) ^ (-3 : ℝ)) +
        ENNReal.ofReal (case3NearConst M C) * ENNReal.ofReal
        (2 * (1 + CriticalLRPConv.ballShellConst 6 2 2 *
          CriticalLRPConv.ballShellConst 6 2 4) *
          (1 / (2 * srcLowerUnit M.S) + 2) * R ^ 2 * LamR R ^ (-3 : ℝ)) +
        ENNReal.ofReal (case3FarConst M C (1 / (2 * srcLowerUnit M.S)) R) *
          M.cutMoment 1 r := by
  have hc : 0 < srcLowerUnit M.S := srcLowerUnit_pos M.S M.hd
  have hR1 : 1 ≤ R := by linarith
  have hzS : M.S.ρ (toVec z) ≤ r := hz
  have hlow := srcLowerUnit_mul_linfNorm_le M.S M.hd z
  rw [← coe_norm_eq_linfNorm] at hlow
  have hn : srcLowerUnit M.S * ‖z‖ ≤ r := hlow.trans hzS
  have hzq : ‖z‖ ≤ (1 / (2 * srcLowerUnit M.S)) * R := by
    have hdiv : ‖z‖ ≤ R / (2 * srcLowerUnit M.S) := by
      apply (le_div_iff₀ (show 0 < 2 * srcLowerUnit M.S by positivity)).2
      nlinarith
    calc
      ‖z‖ ≤ R / (2 * srcLowerUnit M.S) := hdiv
      _ = (1 / (2 * srcLowerUnit M.S)) * R := by field_simp
  exact weightedTriangleX_le_case3_sourceWindow_bound_add_far M hd6 hC hHD
    r (1 / (2 * srcLowerUnit M.S)) R z (by positivity) hR1 hzq

/-- Literal source-norm HD(3) adapter.  The existing `HD3_to_supNorm`
comparison supplies the shell hypothesis and its exact conversion constant;
no HD estimate is asserted from nothing. -/
theorem weightedTriangleX_le_case3_sourceWindow_bound_add_far_sourceBall_of_HD3
    (M : SourceModelData) (hd6 : M.d = 6) {C : ℝ} (hC : 0 < C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (Real.log (M.S.ρ (toVec (x - y))))⁻¹ *
        (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (r R : ℝ) (z : M.V) (hr : 2 ≤ r) (hR : 2 * r ≤ R) (hz : z ∈ M.ball r) :
    weightedTriangleX M r z ≤
      ENNReal.ofReal (case3NearConst M (case3SrcConst M.d C M.S)) * ENNReal.ofReal
        (2 * (1 + CriticalLRPConv.ballShellConst 6 2 2 *
          CriticalLRPConv.ballShellConst 6 2 4) *
          (1 / (2 * srcLowerUnit M.S) + 2) * (1 + ‖z‖ + R) ^ 2 *
          LamR (1 + ‖z‖ + R) ^ (-3 : ℝ)) +
        ENNReal.ofReal (case3NearConst M (case3SrcConst M.d C M.S)) * ENNReal.ofReal
        (2 * (1 + CriticalLRPConv.ballShellConst 6 2 2 *
          CriticalLRPConv.ballShellConst 6 2 4) *
          (1 / (2 * srcLowerUnit M.S) + 2) * R ^ 2 * LamR R ^ (-3 : ℝ)) +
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
  exact weightedTriangleX_le_case3_sourceWindow_bound_add_far_sourceBall M hd6
    (case3SrcConst_pos M.d C M.S).le hHD6 r R z hr hR hz

end PercLib.CriticalLRP.Orchestration.I512

#print axioms PercLib.CriticalLRP.Orchestration.I512.case3SourceWindow_le_case3Near_enlarged
#print axioms PercLib.CriticalLRP.Orchestration.I512.weightedTriangleX_le_case3_sourceWindow_add_annulus_add_far
#print axioms PercLib.CriticalLRP.Orchestration.I512.weightedTriangleX_le_case3_sourceWindow_bound_add_far
#print axioms PercLib.CriticalLRP.Orchestration.I512.weightedTriangleX_le_case3_sourceWindow_bound_add_far_sourceBall
#print axioms PercLib.CriticalLRP.Orchestration.I512.weightedTriangleX_le_case3_sourceWindow_bound_add_far_sourceBall_of_HD3
