/-
Accepted and independently rebuilt from Ultramath `smx54j170`, member `m8`.
Production review base `deb0ac22d0d6f02ea59b04ca385bde26cf2a619c`;
reviewed scratch sources under `.ultramath/smx54j170/m8/packet/`,
with unchanged production-relative paths.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.Case3.Comparison
public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.Shifted.Basic
public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.Case3.Unification.Defs
public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.Case3.Radius.Main

/-!
# Unified Case-3 source-window and optimized-radius estimate

This module combines the literal `‖x‖ ≤ R` source-window comparison (including
its separate annulus) with the radius optimization.  The enlarged comparison
radius `1 + ‖z‖ + R` is first bounded by an explicit multiple of `R`; it is not
identified with `R` or with the optimized radius.  The exact cutoff first
moment is retained until an explicit upper comparison is supplied.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false

@[expose] public section

open scoped ENNReal BigOperators Topology

open Filter

namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv

/-- The combined near constant is nonnegative whenever its HD constant is. -/
theorem case3SourceWindowNearConst_nonneg (M : SourceModelData) {C : ℝ}
    (hC : 0 ≤ C) : 0 ≤ case3SourceWindowNearConst M C := by
  have hc : 0 < srcLowerUnit M.S := srcLowerUnit_pos M.S M.hd
  exact mul_nonneg (by positivity) (case3OptimizedNearConst_nonneg M hC)

/-- Scalar comparison for the enlarged near radius.  The factor `(q+2)^2`
is the entire additional cost of replacing `T` by the original radius `R`. -/
theorem case3NearScale_enlarged_le {q R T : ℝ}
    (hq : 0 ≤ q) (hR : 1 ≤ R) (hRT : R ≤ T) (hT : T ≤ (q + 2) * R) :
    2 * (1 + CriticalLRPConv.ballShellConst 6 2 2 *
      CriticalLRPConv.ballShellConst 6 2 4) * (q + 2) * T ^ 2 *
        LamR T ^ (-3 : ℝ) ≤
      (q + 2) ^ 2 *
        (2 * (1 + CriticalLRPConv.ballShellConst 6 2 2 *
          CriticalLRPConv.ballShellConst 6 2 4) * (q + 2) * R ^ 2 *
            LamR R ^ (-3 : ℝ)) := by
  have hR0 : 0 ≤ R := by linarith
  have hT0 : 0 ≤ T := hR0.trans hRT
  have hq2 : 0 ≤ q + 2 := by linarith
  have hU0 : 0 ≤ (q + 2) * R := mul_nonneg hq2 hR0
  have hb1 := CriticalLRPConv.ballShellConst_nonneg
    (d := 6) (a := 2) (c := 2) (by norm_num) (by norm_num) (by norm_num)
  have hb2 := CriticalLRPConv.ballShellConst_nonneg
    (d := 6) (a := 2) (c := 4) (by norm_num) (by norm_num) (by norm_num)
  have hA : 0 ≤ 2 * (1 + CriticalLRPConv.ballShellConst 6 2 2 *
      CriticalLRPConv.ballShellConst 6 2 4) * (q + 2) := by positivity
  have hsq : T ^ 2 ≤ ((q + 2) * R) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hT) (add_nonneg hT0 hU0)]
  have hlog : LamR T ^ (-3 : ℝ) ≤ LamR R ^ (-3 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (LamR_pos hR0) (LamR_mono hR0 hRT) (by norm_num)
  have hprod : T ^ 2 * LamR T ^ (-3 : ℝ) ≤
      ((q + 2) * R) ^ 2 * LamR R ^ (-3 : ℝ) :=
    mul_le_mul hsq hlog (Real.rpow_nonneg (LamR_nonneg hT0) _)
      (sq_nonneg ((q + 2) * R))
  calc
    2 * (1 + CriticalLRPConv.ballShellConst 6 2 2 *
      CriticalLRPConv.ballShellConst 6 2 4) * (q + 2) * T ^ 2 *
        LamR T ^ (-3 : ℝ) =
        (2 * (1 + CriticalLRPConv.ballShellConst 6 2 2 *
          CriticalLRPConv.ballShellConst 6 2 4) * (q + 2)) *
            (T ^ 2 * LamR T ^ (-3 : ℝ)) := by ring
    _ ≤ (2 * (1 + CriticalLRPConv.ballShellConst 6 2 2 *
        CriticalLRPConv.ballShellConst 6 2 4) * (q + 2)) *
          (((q + 2) * R) ^ 2 * LamR R ^ (-3 : ℝ)) :=
      mul_le_mul_of_nonneg_left hprod hA
    _ = (q + 2) ^ 2 *
        (2 * (1 + CriticalLRPConv.ballShellConst 6 2 2 *
          CriticalLRPConv.ballShellConst 6 2 4) * (q + 2) * R ^ 2 *
            LamR R ^ (-3 : ℝ)) := by ring

/-- Source-ball relative scale, retained separately for the enlarged-radius
comparison.  This is the same norm conversion used by the finite comparison. -/
theorem norm_le_sourceBall_relative (M : SourceModelData) {r R : ℝ}
    (hR : 2 * r ≤ R) {z : M.V} (hz : z ∈ M.ball r) :
    ‖z‖ ≤ (1 / (2 * srcLowerUnit M.S)) * R := by
  have hc : 0 < srcLowerUnit M.S := srcLowerUnit_pos M.S M.hd
  have hzS : M.S.ρ (toVec z) ≤ r := hz
  have hlow := srcLowerUnit_mul_linfNorm_le M.S M.hd z
  rw [← coe_norm_eq_linfNorm] at hlow
  have hn : srcLowerUnit M.S * ‖z‖ ≤ r := hlow.trans hzS
  have hdiv : ‖z‖ ≤ R / (2 * srcLowerUnit M.S) := by
    apply (le_div_iff₀ (show 0 < 2 * srcLowerUnit M.S by positivity)).2
    nlinarith
  calc
    ‖z‖ ≤ R / (2 * srcLowerUnit M.S) := hdiv
    _ = (1 / (2 * srcLowerUnit M.S)) * R := by field_simp

/-- **Unified finite-radius source-window bound.**  Both near contributions
from the exact source-window/annulus comparison are charged at the original
radius `R`, with the explicit enlarged-radius factor. -/
theorem weightedTriangleX_le_case3SourceWindow_scale_add_far_sourceBall_of_HD3
    (M : SourceModelData) (hd6 : M.d = 6) {C : ℝ} (hC : 0 < C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (Real.log (M.S.ρ (toVec (x - y))))⁻¹ *
        (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (r R : ℝ) (z : M.V) (hr : 2 ≤ r) (hR : 2 * r ≤ R) (hz : z ∈ M.ball r) :
    weightedTriangleX M r z ≤
      ENNReal.ofReal (case3SourceWindowNearConst M (case3SrcConst M.d C M.S) *
        (R ^ 2 * LamR R ^ (-3 : ℝ))) +
      ENNReal.ofReal (case3FarConst M (case3SrcConst M.d C M.S)
        (1 / (2 * srcLowerUnit M.S)) R) * M.cutMoment 1 r := by
  let q := 1 / (2 * srcLowerUnit M.S)
  let A := 2 * (1 + CriticalLRPConv.ballShellConst 6 2 2 *
    CriticalLRPConv.ballShellConst 6 2 4) * (q + 2)
  let T := 1 + ‖z‖ + R
  let N := case3NearConst M (case3SrcConst M.d C M.S)
  let E := fun U : ℝ => U ^ 2 * LamR U ^ (-3 : ℝ)
  have hc : 0 < srcLowerUnit M.S := srcLowerUnit_pos M.S M.hd
  have hR1 : 1 ≤ R := by linarith
  have hzq : ‖z‖ ≤ q * R := norm_le_sourceBall_relative M hR hz
  have hRT : R ≤ T := by dsimp [T]; linarith [norm_nonneg z]
  have hT : T ≤ (q + 2) * R := by
    dsimp [T]
    nlinarith
  have hq : 0 ≤ q := by positivity
  have henlarge : A * T ^ 2 * LamR T ^ (-3 : ℝ) ≤
      (q + 2) ^ 2 * (A * R ^ 2 * LamR R ^ (-3 : ℝ)) := by
    simpa only [A] using case3NearScale_enlarged_le hq hR1 hRT hT
  have hN : 0 ≤ N := case3NearConst_nonneg M (case3SrcConst_pos M.d C M.S).le
  have hreal : N * (A * T ^ 2 * LamR T ^ (-3 : ℝ)) +
      N * (A * R ^ 2 * LamR R ^ (-3 : ℝ)) ≤
      case3SourceWindowNearConst M (case3SrcConst M.d C M.S) * E R := by
    have hmul := mul_le_mul_of_nonneg_left henlarge hN
    have hid : case3SourceWindowNearConst M (case3SrcConst M.d C M.S) * E R =
        N * ((q + 2) ^ 2 * (A * R ^ 2 * LamR R ^ (-3 : ℝ))) +
          N * (A * R ^ 2 * LamR R ^ (-3 : ℝ)) := by
      dsimp [case3SourceWindowNearConst, case3OptimizedNearConst, N, A, E, q]
      ring
    rw [hid]
    exact add_le_add hmul le_rfl
  have hbase := weightedTriangleX_le_case3_sourceWindow_bound_add_far_sourceBall_of_HD3
    M hd6 hC hHD r R z hr hR hz
  have hA : 0 ≤ A := by
    have hb1 := CriticalLRPConv.ballShellConst_nonneg
      (d := 6) (a := 2) (c := 2) (by norm_num) (by norm_num) (by norm_num)
    have hb2 := CriticalLRPConv.ballShellConst_nonneg
      (d := 6) (a := 2) (c := 4) (by norm_num) (by norm_num) (by norm_num)
    dsimp [A]
    positivity
  have hterm (U : ℝ) (hU : 0 ≤ U) : 0 ≤ N * (A * U ^ 2 * LamR U ^ (-3 : ℝ)) :=
    mul_nonneg hN (mul_nonneg (mul_nonneg hA (sq_nonneg U))
      (Real.rpow_nonneg (LamR_nonneg hU) _))
  have hT0 : 0 ≤ T := (by linarith : 0 ≤ R).trans hRT
  have htermR : 0 ≤ N * (A * R ^ 2 * LamR R ^ (-3 : ℝ)) :=
    hterm R (by linarith)
  calc
    weightedTriangleX M r z ≤
        ENNReal.ofReal N * ENNReal.ofReal (A * T ^ 2 * LamR T ^ (-3 : ℝ)) +
          ENNReal.ofReal N * ENNReal.ofReal (A * R ^ 2 * LamR R ^ (-3 : ℝ)) +
        ENNReal.ofReal (case3FarConst M (case3SrcConst M.d C M.S) q R) *
          M.cutMoment 1 r := by
      simpa only [N, A, T, q, mul_assoc] using hbase
    _ = ENNReal.ofReal (N * (A * T ^ 2 * LamR T ^ (-3 : ℝ)) +
          N * (A * R ^ 2 * LamR R ^ (-3 : ℝ))) +
        ENNReal.ofReal (case3FarConst M (case3SrcConst M.d C M.S) q R) *
          M.cutMoment 1 r := by
      rw [← ENNReal.ofReal_mul hN, ← ENNReal.ofReal_mul hN,
        ENNReal.ofReal_add (hterm T hT0) htermR]
    _ ≤ ENNReal.ofReal (case3SourceWindowNearConst M (case3SrcConst M.d C M.S) * E R) +
        ENNReal.ofReal (case3FarConst M (case3SrcConst M.d C M.S) q R) *
          M.cutMoment 1 r :=
      add_le_add (ENNReal.ofReal_le_ofReal hreal) le_rfl
    _ = _ := by rfl

#print axioms PercLib.CriticalLRP.Orchestration.I512.case3SourceWindowNearConst_nonneg
#print axioms PercLib.CriticalLRP.Orchestration.I512.case3NearScale_enlarged_le
#print axioms PercLib.CriticalLRP.Orchestration.I512.norm_le_sourceBall_relative
#print axioms PercLib.CriticalLRP.Orchestration.I512.weightedTriangleX_le_case3SourceWindow_scale_add_far_sourceBall_of_HD3


/-- Near evaluation at the literal optimized radius after retaining both the
source-window and annulus contributions. -/
theorem case3SourceWindowNearConst_case3OptimizedRadius_le
    (M : SourceModelData) {C : ℝ} (hC : 0 ≤ C) {r : ℝ}
    (hr : Real.exp 4 ≤ r) :
    case3SourceWindowNearConst M C *
        (case3OptimizedRadius r ^ 2 * LamR (case3OptimizedRadius r) ^ (-3 : ℝ)) ≤
      case3SourceWindowNearConst M C * (r ^ 2 * (Real.log r) ^ (-2 : ℝ)) := by
  have hc : 0 < srcLowerUnit M.S := srcLowerUnit_pos M.S M.hd
  have hmul := mul_le_mul_of_nonneg_left
    (case3OptimizedNearConst_radius_le M hC hr)
    (show 0 ≤ 1 + (1 / (2 * srcLowerUnit M.S) + 2) ^ 2 by positivity)
  dsimp only [case3SourceWindowNearConst]
  convert hmul using 1 <;> ring

/-- Near evaluation at the uniformly compatible radius.  The factor nine is
kept visible and applies to the complete two-window near constant. -/
theorem case3SourceWindowNearConst_case3CompatibleRadius_le
    (M : SourceModelData) {C : ℝ} (hC : 0 ≤ C) {r : ℝ} (hr : 2 ≤ r) :
    case3SourceWindowNearConst M C *
        (case3CompatibleRadius r ^ 2 * LamR (case3CompatibleRadius r) ^ (-3 : ℝ)) ≤
      (9 * case3SourceWindowNearConst M C) *
        (r ^ 2 * (Real.log r) ^ (-2 : ℝ)) := by
  have hc : 0 < srcLowerUnit M.S := srcLowerUnit_pos M.S M.hd
  have hmul := mul_le_mul_of_nonneg_left
    (case3CompatibleNearConst_radius_le M hC hr)
    (show 0 ≤ 1 + (1 / (2 * srcLowerUnit M.S) + 2) ^ 2 by positivity)
  dsimp only [case3SourceWindowNearConst]
  convert hmul using 1 <;> ring

/-- **Unified source-window estimate at the literal optimized radius.**  This
uses the source-window/annulus comparison, not merely the old `z-x`-window
bound.  The range `exp 4 ≤ r` is exactly where the literal radius satisfies
the production compatibility premise `2*r ≤ R`. -/
theorem weightedTriangleX_le_case3SourceWindowOptimized_large_of_HD3
    (M : SourceModelData) (hd6 : M.d = 6) {C : ℝ} (hC : 0 < C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (Real.log (M.S.ρ (toVec (x - y))))⁻¹ *
        (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    {r : ℝ} (hr : Real.exp 4 ≤ r) (z : M.V) (hz : z ∈ M.ball r) :
    weightedTriangleX M r z ≤
      ENNReal.ofReal (case3SourceWindowNearConst M (case3SrcConst M.d C M.S) *
        (r ^ 2 * (Real.log r) ^ (-2 : ℝ))) +
      ENNReal.ofReal (case3OptimizedFarConst M (case3SrcConst M.d C M.S) *
        (Real.log r) ^ (-2 : ℝ)) * M.cutMoment 1 r := by
  have hR : 2 * r ≤ case3OptimizedRadius r :=
    two_mul_le_case3OptimizedRadius_of_exp_four_le hr
  have hbase := weightedTriangleX_le_case3SourceWindow_scale_add_far_sourceBall_of_HD3
    M hd6 hC hHD r (case3OptimizedRadius r) z (two_le_of_exp_four_le hr) hR hz
  refine hbase.trans (add_le_add ?_ ?_)
  · exact ENNReal.ofReal_le_ofReal
      (case3SourceWindowNearConst_case3OptimizedRadius_le M
        (case3SrcConst_pos M.d C M.S).le hr)
  · exact mul_le_mul
      (ENNReal.ofReal_le_ofReal (case3FarConst_case3OptimizedRadius_le M
        (case3SrcConst_pos M.d C M.S).le hr)) le_rfl bot_le bot_le

/-- **Unified source-window estimate on the whole range `2 ≤ r`.**  The radius
is explicitly `case3CompatibleRadius = 3*r*sqrt(log r)`, not the literal
optimized radius; its complete near cost, including factor nine, is retained. -/
theorem weightedTriangleX_le_case3SourceWindowCompatible_of_HD3
    (M : SourceModelData) (hd6 : M.d = 6) {C : ℝ} (hC : 0 < C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (Real.log (M.S.ρ (toVec (x - y))))⁻¹ *
        (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    {r : ℝ} (hr : 2 ≤ r) (z : M.V) (hz : z ∈ M.ball r) :
    weightedTriangleX M r z ≤
      ENNReal.ofReal ((9 * case3SourceWindowNearConst M (case3SrcConst M.d C M.S)) *
        (r ^ 2 * (Real.log r) ^ (-2 : ℝ))) +
      ENNReal.ofReal (case3OptimizedFarConst M (case3SrcConst M.d C M.S) *
        (Real.log r) ^ (-2 : ℝ)) * M.cutMoment 1 r := by
  have hR : 2 * r ≤ case3CompatibleRadius r := two_mul_le_case3CompatibleRadius hr
  have hbase := weightedTriangleX_le_case3SourceWindow_scale_add_far_sourceBall_of_HD3
    M hd6 hC hHD r (case3CompatibleRadius r) z hr hR hz
  refine hbase.trans (add_le_add ?_ ?_)
  · exact ENNReal.ofReal_le_ofReal
      (case3SourceWindowNearConst_case3CompatibleRadius_le M
        (case3SrcConst_pos M.d C M.S).le hr)
  · exact mul_le_mul
      (ENNReal.ofReal_le_ofReal (case3FarConst_case3CompatibleRadius_le M
        (case3SrcConst_pos M.d C M.S).le hr)) le_rfl bot_le bot_le

/-- First-moment comparison for the literal optimized radius.  The polynomial
bound on the actual cutoff first moment is an explicit hypothesis. -/
theorem weightedTriangleX_le_case3SourceWindowOptimized_large_of_moment_upper
    (M : SourceModelData) (hd6 : M.d = 6) (hα2 : M.α = 2)
    {C : ℝ} (hC : 0 < C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (Real.log (M.S.ρ (toVec (x - y))))⁻¹ *
        (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    {a : ℝ} (ha : 0 ≤ a) {r : ℝ} (hr : Real.exp 4 ≤ r)
    (hχ : M.cutMoment 1 r ≤ ENNReal.ofReal (a * r ^ M.α))
    (z : M.V) (hz : z ∈ M.ball r) :
    weightedTriangleX M r z ≤ ENNReal.ofReal
      ((case3SourceWindowNearConst M (case3SrcConst M.d C M.S) +
        a * case3OptimizedFarConst M (case3SrcConst M.d C M.S)) *
          (r ^ M.α * (Real.log r) ^ (-2 : ℝ))) := by
  let S := case3SourceWindowNearConst M (case3SrcConst M.d C M.S)
  let F := case3OptimizedFarConst M (case3SrcConst M.d C M.S)
  let L := (Real.log r) ^ (-2 : ℝ)
  have hr0 : 0 < r := by linarith [two_le_of_exp_four_le hr]
  have hS : 0 ≤ S := case3SourceWindowNearConst_nonneg M (case3SrcConst_pos M.d C M.S).le
  have hF : 0 ≤ F := case3OptimizedFarConst_nonneg M (case3SrcConst_pos M.d C M.S).le
  have hL : 0 ≤ L := Real.rpow_nonneg
    (Real.log_nonneg (by linarith [two_le_of_exp_four_le hr])) _
  have hX : 0 ≤ r ^ M.α := Real.rpow_nonneg hr0.le _
  have hbase := weightedTriangleX_le_case3SourceWindowOptimized_large_of_HD3
    M hd6 hC hHD hr z hz
  calc
    weightedTriangleX M r z ≤ ENNReal.ofReal (S * (r ^ 2 * L)) +
        ENNReal.ofReal (F * L) * M.cutMoment 1 r := hbase
    _ ≤ ENNReal.ofReal (S * (r ^ 2 * L)) +
        ENNReal.ofReal (F * L) * ENNReal.ofReal (a * r ^ M.α) :=
      add_le_add le_rfl (mul_le_mul le_rfl hχ bot_le bot_le)
    _ = ENNReal.ofReal (S * (r ^ 2 * L)) +
        ENNReal.ofReal ((F * L) * (a * r ^ M.α)) := by
      rw [ENNReal.ofReal_mul (mul_nonneg hF hL)]
    _ = ENNReal.ofReal (S * (r ^ 2 * L) + (F * L) * (a * r ^ M.α)) :=
      (ENNReal.ofReal_add (mul_nonneg hS (mul_nonneg (sq_nonneg r) hL))
        (mul_nonneg (mul_nonneg hF hL) (mul_nonneg ha hX))).symm
    _ = ENNReal.ofReal ((S + a * F) * (r ^ M.α * L)) := by
      congr 1
      dsimp only [S, F, L]
      rw [hα2, Real.rpow_two]
      ring

/-- First-moment comparison on the whole range `2 ≤ r`, with the compatible
radius and its exact factor nine.  With `M.α = 2`, this is an explicit-
constant bound by `r^M.α / (log r)^2`, the printed Case-3 envelope. -/
theorem weightedTriangleX_le_case3SourceWindowCompatible_of_moment_upper
    (M : SourceModelData) (hd6 : M.d = 6) (hα2 : M.α = 2)
    {C : ℝ} (hC : 0 < C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (Real.log (M.S.ρ (toVec (x - y))))⁻¹ *
        (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    {a : ℝ} (ha : 0 ≤ a) {r : ℝ} (hr : 2 ≤ r)
    (hχ : M.cutMoment 1 r ≤ ENNReal.ofReal (a * r ^ M.α))
    (z : M.V) (hz : z ∈ M.ball r) :
    weightedTriangleX M r z ≤ ENNReal.ofReal
      ((9 * case3SourceWindowNearConst M (case3SrcConst M.d C M.S) +
        a * case3OptimizedFarConst M (case3SrcConst M.d C M.S)) *
          (r ^ M.α * (Real.log r) ^ (-2 : ℝ))) := by
  let S := case3SourceWindowNearConst M (case3SrcConst M.d C M.S)
  let F := case3OptimizedFarConst M (case3SrcConst M.d C M.S)
  let L := (Real.log r) ^ (-2 : ℝ)
  have hr0 : 0 < r := by linarith
  have hS : 0 ≤ S := case3SourceWindowNearConst_nonneg M (case3SrcConst_pos M.d C M.S).le
  have hF : 0 ≤ F := case3OptimizedFarConst_nonneg M (case3SrcConst_pos M.d C M.S).le
  have hL : 0 ≤ L := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hX : 0 ≤ r ^ M.α := Real.rpow_nonneg hr0.le _
  have hbase := weightedTriangleX_le_case3SourceWindowCompatible_of_HD3
    M hd6 hC hHD hr z hz
  calc
    weightedTriangleX M r z ≤ ENNReal.ofReal ((9 * S) * (r ^ 2 * L)) +
        ENNReal.ofReal (F * L) * M.cutMoment 1 r := hbase
    _ ≤ ENNReal.ofReal ((9 * S) * (r ^ 2 * L)) +
        ENNReal.ofReal (F * L) * ENNReal.ofReal (a * r ^ M.α) :=
      add_le_add le_rfl (mul_le_mul le_rfl hχ bot_le bot_le)
    _ = ENNReal.ofReal ((9 * S) * (r ^ 2 * L)) +
        ENNReal.ofReal ((F * L) * (a * r ^ M.α)) := by
      rw [ENNReal.ofReal_mul (mul_nonneg hF hL)]
    _ = ENNReal.ofReal ((9 * S) * (r ^ 2 * L) + (F * L) * (a * r ^ M.α)) :=
      (ENNReal.ofReal_add (mul_nonneg (mul_nonneg (by norm_num) hS)
        (mul_nonneg (sq_nonneg r) hL))
        (mul_nonneg (mul_nonneg hF hL) (mul_nonneg ha hX))).symm
    _ = ENNReal.ofReal ((9 * S + a * F) * (r ^ M.α * L)) := by
      congr 1
      dsimp only [S, F, L]
      rw [hα2, Real.rpow_two]
      ring

/-- Eventual unified source-window envelope from the standard normalized
first-moment asymptotic.  No finiteness of the cutoff moment is assumed before
the supplied limit; the eventual polynomial comparison is derived from it. -/
theorem eventually_weightedTriangleX_le_case3SourceWindowCompatible_of_firstMoment_asymptotic
    (M : SourceModelData) (h : M.Case3HD) (hβ : (0 : ℝ) < M.betaCrit)
    (hP : Tendsto (fun r : ℝ => (M.cutMoment 1 r).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop, ∀ z : M.V, z ∈ M.ball r →
      weightedTriangleX M r z ≤ ENNReal.ofReal
        ((9 * case3SourceWindowNearConst M (case3SrcConst M.d C M.S) +
          (2 * (M.α / (M.betaCrit : ℝ))) *
            case3OptimizedFarConst M (case3SrcConst M.d C M.S)) *
              (r ^ M.α * (Real.log r) ^ (-2 : ℝ))) := by
  obtain ⟨C, hC, hHD⟩ := h.2.2
  have hκ : 0 < M.α / (M.betaCrit : ℝ) := div_pos M.hα hβ
  have hχ := eventually_cutMoment_le_ofReal_two_mul_of_tendsto M hκ hP
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), hχ] with r hr hχr
  intro z hz
  exact weightedTriangleX_le_case3SourceWindowCompatible_of_moment_upper
    M h.1 h.2.1 hC hHD (a := 2 * (M.α / (M.betaCrit : ℝ))) (by positivity) hr hχr z hz

#print axioms PercLib.CriticalLRP.Orchestration.I512.case3SourceWindowNearConst_case3OptimizedRadius_le
#print axioms PercLib.CriticalLRP.Orchestration.I512.case3SourceWindowNearConst_case3CompatibleRadius_le
#print axioms PercLib.CriticalLRP.Orchestration.I512.weightedTriangleX_le_case3SourceWindowOptimized_large_of_HD3
#print axioms PercLib.CriticalLRP.Orchestration.I512.weightedTriangleX_le_case3SourceWindowCompatible_of_HD3
#print axioms PercLib.CriticalLRP.Orchestration.I512.weightedTriangleX_le_case3SourceWindowOptimized_large_of_moment_upper
#print axioms PercLib.CriticalLRP.Orchestration.I512.weightedTriangleX_le_case3SourceWindowCompatible_of_moment_upper
#print axioms PercLib.CriticalLRP.Orchestration.I512.eventually_weightedTriangleX_le_case3SourceWindowCompatible_of_firstMoment_asymptotic

end PercLib.CriticalLRP.Orchestration.I512

namespace PercLib.CriticalLRP.Orchestration.I512

/-- Both literal Case-3 triangles. Translation invariance identifies the
weighted shifted triangle with `weightedTriangleX`, so no second radius or
extra moment hypothesis is needed. -/
theorem eventually_shiftedWeightedTriangleX_le_case3SourceWindowCompatible_of_firstMoment_asymptotic
    (M : SourceModelData) (h : M.Case3HD) (hβ : (0 : ℝ) < M.betaCrit)
    (hP : Tendsto (fun r : ℝ => (M.cutMoment 1 r).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop, ∀ z : M.V, z ∈ M.ball r →
      shiftedWeightedTriangleX M r z ≤ ENNReal.ofReal
        ((9 * case3SourceWindowNearConst M (case3SrcConst M.d C M.S) +
          (2 * (M.α / (M.betaCrit : ℝ))) *
            case3OptimizedFarConst M (case3SrcConst M.d C M.S)) *
              (r ^ M.α * (Real.log r) ^ (-2 : ℝ))) := by
  obtain ⟨C, hC, hbound⟩ :=
    eventually_weightedTriangleX_le_case3SourceWindowCompatible_of_firstMoment_asymptotic
      M h hβ hP
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with r hr
  intro z hz
  rw [shiftedWeightedTriangleX_eq_weightedTriangleX]
  exact hr z hz

#print axioms PercLib.CriticalLRP.Orchestration.I512.eventually_shiftedWeightedTriangleX_le_case3SourceWindowCompatible_of_firstMoment_asymptotic

end PercLib.CriticalLRP.Orchestration.I512
