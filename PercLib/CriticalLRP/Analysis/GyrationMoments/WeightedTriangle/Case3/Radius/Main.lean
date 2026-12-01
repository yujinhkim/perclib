/-
Accepted and independently rebuilt from Ultramath `smx52mqyn`, member `m2`.
Production review base `2aa944bc412e387592af74a505c0c93eb3896598`;
reviewed scratch source `.ultramath/smx52mqyn/m2/packet/.../Case3/Radius/Main.lean`.

-/

module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.Case3.Radius.Defs
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.TriangleFromHD.Defs

/-!
# Case-3 weighted-triangle radius optimization

This module optimizes the *existing* `z-x`-window bound.  It does not compare
that window with the paper's `‖x‖ ≤ R` window and therefore is not a proof of
the full Case-3 assertion of Lemma I.5.12.

The literal radius `R = r * sqrt (log r)` satisfies the premise `2*r ≤ R`
exactly when `4 ≤ log r` (for `2 ≤ r`).  Exact-radius bounds consequently use
`exp 4 ≤ r`.  A separate, explicitly named radius `3*R` is proved compatible
on the full range `2 ≤ r`, at the cost of a visible factor `9` in the near term.
No first-moment finiteness is assumed in either moment-free bound.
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

/-- The lower endpoint `2` is below the explicit large-radius threshold. -/
theorem two_le_of_exp_four_le {r : ℝ} (hr : Real.exp 4 ≤ r) : 2 ≤ r := by
  have h := Real.add_one_le_exp (4 : ℝ)
  linarith

/-- On `2 ≤ r`, radius compatibility is exactly the logarithmic inequality
`4 ≤ log r`. -/
theorem two_mul_le_case3OptimizedRadius_iff {r : ℝ} (hr : 2 ≤ r) :
    2 * r ≤ case3OptimizedRadius r ↔ 4 ≤ Real.log r := by
  have hr0 : 0 < r := by linarith
  have hlog0 : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  constructor
  · intro h
    have h' : r * 2 ≤ r * Real.sqrt (Real.log r) := by
      simpa only [case3OptimizedRadius, mul_comm] using h
    have hs : 2 ≤ Real.sqrt (Real.log r) := le_of_mul_le_mul_left h' hr0
    have hsq := Real.sq_sqrt hlog0
    nlinarith [Real.sqrt_nonneg (Real.log r)]
  · intro h
    have hs : (2 : ℝ) ≤ Real.sqrt (Real.log r) := by
      have hs' := Real.sqrt_le_sqrt h
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hs'
      exact hs'
    unfold case3OptimizedRadius
    calc
      2 * r ≤ Real.sqrt (Real.log r) * r := mul_le_mul_of_nonneg_right hs hr0.le
      _ = r * Real.sqrt (Real.log r) := by ring

/-- The literal source radius is admissible above `exp 4`. -/
theorem two_mul_le_case3OptimizedRadius_of_exp_four_le {r : ℝ}
    (hr : Real.exp 4 ≤ r) : 2 * r ≤ case3OptimizedRadius r := by
  apply (two_mul_le_case3OptimizedRadius_iff (two_le_of_exp_four_le hr)).2
  have hr0 : 0 < r := by linarith [two_le_of_exp_four_le hr]
  exact (Real.le_log_iff_exp_le hr0).2 hr

/-- The source radius satisfies both side conditions in the finite bound. -/
theorem case3OptimizedRadius_sourceBall_admissible {r : ℝ}
    (hr : Real.exp 4 ≤ r) : 2 ≤ r ∧ 2 * r ≤ case3OptimizedRadius r :=
  ⟨two_le_of_exp_four_le hr, two_mul_le_case3OptimizedRadius_of_exp_four_le hr⟩

/-- In particular, the literal `R = r*sqrt(log r)` cannot be used at the
paper's lower endpoint `r = 2` without a separate small-radius argument. -/
theorem not_two_mul_le_case3OptimizedRadius_at_two :
    ¬ 2 * (2 : ℝ) ≤ case3OptimizedRadius 2 := by
  rw [two_mul_le_case3OptimizedRadius_iff (by norm_num)]
  have h := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    (show (2 : ℝ) ≠ 1 by norm_num)
  linarith

/-- Shifted and unshifted logarithms at the optimized radius are comparable
with explicit constants.  Only comparisons are asserted, not an equality of
`log (2+R)` or `log (1+R)` with `log r`. -/
theorem case3OptimizedRadius_log_comparisons {r : ℝ} (hr : Real.exp 4 ≤ r) :
    Real.log r ≤ LamR (case3OptimizedRadius r) ∧
      LamR (case3OptimizedRadius r) ≤ 3 * Real.log r ∧
      Real.log r ≤ Real.log (1 + case3OptimizedRadius r) ∧
      Real.log (1 + case3OptimizedRadius r) ≤ 3 * Real.log r := by
  have hr2 : 2 ≤ r := two_le_of_exp_four_le hr
  have hr0 : 0 < r := by linarith
  have hR : 2 * r ≤ case3OptimizedRadius r :=
    two_mul_le_case3OptimizedRadius_of_exp_four_le hr
  have hrR : r ≤ case3OptimizedRadius r := by linarith
  have hR0 : 0 < case3OptimizedRadius r := by linarith
  have hlog_le_sq : Real.log r ≤ r ^ 2 := by
    have hlog := Real.log_le_sub_one_of_pos hr0
    nlinarith [sq_nonneg (r - 1)]
  have hsqrt_le : Real.sqrt (Real.log r) ≤ r := by
    calc
      Real.sqrt (Real.log r) ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt hlog_le_sq
      _ = r := Real.sqrt_sq hr0.le
  have hRsq : case3OptimizedRadius r ≤ r ^ 2 := by
    unfold case3OptimizedRadius
    calc
      r * Real.sqrt (Real.log r) ≤ r * r := mul_le_mul_of_nonneg_left hsqrt_le hr0.le
      _ = r ^ 2 := by ring
  have hrle_sq : r ≤ r ^ 2 := by nlinarith
  have htwo_sq_cube : 2 * r ^ 2 ≤ r ^ 3 := by
    have hmul := mul_le_mul_of_nonneg_right hr2 (sq_nonneg r)
    calc
      2 * r ^ 2 ≤ r * r ^ 2 := hmul
      _ = r ^ 3 := by ring
  have hsum : 2 + case3OptimizedRadius r ≤ r ^ 3 := by
    have h1 : 2 + case3OptimizedRadius r ≤ 2 * r ^ 2 := by linarith
    exact h1.trans htwo_sq_cube
  have hlow2 : Real.log r ≤ Real.log (2 + case3OptimizedRadius r) := by
    apply Real.log_le_log hr0
    linarith
  have hhigh2 : Real.log (2 + case3OptimizedRadius r) ≤ 3 * Real.log r := by
    have h := Real.log_le_log (show 0 < 2 + case3OptimizedRadius r by positivity) hsum
    rw [Real.log_pow] at h
    norm_num at h ⊢
    exact h
  have hlow1 : Real.log r ≤ Real.log (1 + case3OptimizedRadius r) := by
    apply Real.log_le_log hr0
    linarith
  have hhigh1 : Real.log (1 + case3OptimizedRadius r) ≤ 3 * Real.log r := by
    have h := Real.log_le_log (show 0 < 1 + case3OptimizedRadius r by positivity)
      (show 1 + case3OptimizedRadius r ≤ r ^ 3 by linarith)
    rw [Real.log_pow] at h
    norm_num at h ⊢
    exact h
  exact ⟨hlow2, hhigh2, hlow1, hhigh1⟩

/-- Nonnegativity of the collected near constant. -/
theorem case3OptimizedNearConst_nonneg (M : SourceModelData) {C : ℝ}
    (hC : 0 ≤ C) : 0 ≤ case3OptimizedNearConst M C := by
  have hb1 := CriticalLRPConv.ballShellConst_nonneg
    (d := 6) (a := 2) (c := 2) (by norm_num) (by norm_num) (by norm_num)
  have hb2 := CriticalLRPConv.ballShellConst_nonneg
    (d := 6) (a := 2) (c := 4) (by norm_num) (by norm_num) (by norm_num)
  have hc : 0 < srcLowerUnit M.S := srcLowerUnit_pos M.S M.hd
  exact mul_nonneg (case3NearConst_nonneg M hC) (by positivity)

/-- Nonnegativity of the logarithm-free far constant. -/
theorem case3OptimizedFarConst_nonneg (M : SourceModelData) {C : ℝ}
    (hC : 0 ≤ C) : 0 ≤ case3OptimizedFarConst M C := by
  have hc : 0 < srcLowerUnit M.S := srcLowerUnit_pos M.S M.hd
  exact mul_nonneg
    (mul_nonneg (Nat.cast_nonneg M.d) (case3TwoConst_nonneg hC)) (sq_nonneg _)

/-- Evaluation of the near factor at the literal optimized radius. -/
theorem case3OptimizedNearConst_radius_le (M : SourceModelData) {C : ℝ}
    (hC : 0 ≤ C) {r : ℝ} (hr : Real.exp 4 ≤ r) :
    case3OptimizedNearConst M C *
        (case3OptimizedRadius r ^ 2 * LamR (case3OptimizedRadius r) ^ (-3 : ℝ)) ≤
      case3OptimizedNearConst M C * (r ^ 2 * (Real.log r) ^ (-2 : ℝ)) := by
  have hr0 : 0 < r := by linarith [two_le_of_exp_four_le hr]
  have hlog4 : 4 ≤ Real.log r := (Real.le_log_iff_exp_le hr0).2 hr
  have hlog0 : 0 < Real.log r := by linarith
  have hlog := (case3OptimizedRadius_log_comparisons hr).1
  have hlogpow : LamR (case3OptimizedRadius r) ^ (-3 : ℝ) ≤
      (Real.log r) ^ (-3 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hlog0 hlog (by norm_num)
  have hRsq : case3OptimizedRadius r ^ 2 = r ^ 2 * Real.log r := by
    unfold case3OptimizedRadius
    calc
      (r * Real.sqrt (Real.log r)) ^ 2 =
          r ^ 2 * (Real.sqrt (Real.log r)) ^ 2 := by ring
      _ = r ^ 2 * Real.log r := by rw [Real.sq_sqrt hlog0.le]
  rw [hRsq]
  apply mul_le_mul_of_nonneg_left _ (case3OptimizedNearConst_nonneg M hC)
  calc
    r ^ 2 * Real.log r * LamR (case3OptimizedRadius r) ^ (-3 : ℝ) ≤
        r ^ 2 * Real.log r * (Real.log r) ^ (-3 : ℝ) := by
      apply mul_le_mul_of_nonneg_left hlogpow
      positivity
    _ = r ^ 2 * (Real.log r) ^ (-2 : ℝ) := by
      have hpow : Real.log r * (Real.log r) ^ (-3 : ℝ) =
          (Real.log r) ^ (-2 : ℝ) := by
        calc
          Real.log r * (Real.log r) ^ (-3 : ℝ) =
              (Real.log r) ^ (1 : ℝ) * (Real.log r) ^ (-3 : ℝ) := by
            rw [Real.rpow_one]
          _ = (Real.log r) ^ ((1 : ℝ) + (-3 : ℝ)) :=
            (Real.rpow_add hlog0 _ _).symm
          _ = (Real.log r) ^ (-2 : ℝ) := by norm_num
      calc
        r ^ 2 * Real.log r * (Real.log r) ^ (-3 : ℝ) =
            r ^ 2 * (Real.log r * (Real.log r) ^ (-3 : ℝ)) := by ring
        _ = r ^ 2 * (Real.log r) ^ (-2 : ℝ) := by rw [hpow]

/-- Evaluation of the far coefficient, preserving its distinction between
`log (1+R)` and the shifted near logarithm `LamR R = log (2+R)`. -/
theorem case3FarConst_case3OptimizedRadius_le (M : SourceModelData) {C : ℝ}
    (hC : 0 ≤ C) {r : ℝ} (hr : Real.exp 4 ≤ r) :
    case3FarConst M C (1 / (2 * srcLowerUnit M.S)) (case3OptimizedRadius r) ≤
      case3OptimizedFarConst M C * (Real.log r) ^ (-2 : ℝ) := by
  have hr0 : 0 < r := by linarith [two_le_of_exp_four_le hr]
  have hlog4 : 4 ≤ Real.log r := (Real.le_log_iff_exp_le hr0).2 hr
  have hlog0 : 0 < Real.log r := by linarith
  have hlog := (case3OptimizedRadius_log_comparisons hr).2.2.1
  have hlogpow : (Real.log (1 + case3OptimizedRadius r)) ^ (-2 : ℝ) ≤
      (Real.log r) ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hlog0 hlog (by norm_num)
  exact mul_le_mul_of_nonneg_left hlogpow (case3OptimizedFarConst_nonneg M hC)

end PercLib.CriticalLRP.Orchestration.I512

namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv

/-- **Optimized finite Case-3 bound on the explicit large-radius range.**
This is still the proved `z-x`-window bound.  The exact cutoff first moment is
retained, with no finiteness or asymptotic hypothesis. -/
theorem weightedTriangleX_le_case3Optimized_large_of_HD3
    (M : SourceModelData) (hd6 : M.d = 6) {C : ℝ} (hC : 0 < C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (Real.log (M.S.ρ (toVec (x - y))))⁻¹ *
        (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    {r : ℝ} (hr : Real.exp 4 ≤ r) (z : M.V) (hz : z ∈ M.ball r) :
    weightedTriangleX M r z ≤
      ENNReal.ofReal (case3OptimizedNearConst M (case3SrcConst M.d C M.S) *
        (r ^ 2 * (Real.log r) ^ (-2 : ℝ))) +
      ENNReal.ofReal (case3OptimizedFarConst M (case3SrcConst M.d C M.S) *
        (Real.log r) ^ (-2 : ℝ)) * M.cutMoment 1 r := by
  have hr2 : 2 ≤ r := two_le_of_exp_four_le hr
  have hR : 2 * r ≤ case3OptimizedRadius r :=
    two_mul_le_case3OptimizedRadius_of_exp_four_le hr
  have hbase := weightedTriangleX_le_case3_near_scale_add_far_sourceBall_of_HD3
    M hd6 hC hHD r (case3OptimizedRadius r) z hr2 hR hz
  refine hbase.trans (add_le_add ?_ ?_)
  · have hn : 0 ≤ case3NearConst M (case3SrcConst M.d C M.S) :=
      case3NearConst_nonneg M (case3SrcConst_pos M.d C M.S).le
    calc
      ENNReal.ofReal (case3NearConst M (case3SrcConst M.d C M.S)) * ENNReal.ofReal
          (2 * (1 + CriticalLRPConv.ballShellConst 6 2 2 *
            CriticalLRPConv.ballShellConst 6 2 4) *
              (1 / (2 * srcLowerUnit M.S) + 2) * case3OptimizedRadius r ^ 2 *
                LamR (case3OptimizedRadius r) ^ (-3 : ℝ)) =
          ENNReal.ofReal (case3NearConst M (case3SrcConst M.d C M.S) *
            (2 * (1 + CriticalLRPConv.ballShellConst 6 2 2 *
              CriticalLRPConv.ballShellConst 6 2 4) *
                (1 / (2 * srcLowerUnit M.S) + 2) * case3OptimizedRadius r ^ 2 *
                  LamR (case3OptimizedRadius r) ^ (-3 : ℝ))) :=
        (ENNReal.ofReal_mul hn).symm
      _ ≤ ENNReal.ofReal (case3OptimizedNearConst M (case3SrcConst M.d C M.S) *
          (r ^ 2 * (Real.log r) ^ (-2 : ℝ))) := by
        apply ENNReal.ofReal_le_ofReal
        simpa only [case3OptimizedNearConst, mul_assoc] using
          case3OptimizedNearConst_radius_le M (case3SrcConst_pos M.d C M.S).le hr
  · exact mul_le_mul
      (ENNReal.ofReal_le_ofReal (case3FarConst_case3OptimizedRadius_le M (case3SrcConst_pos M.d C M.S).le hr))
      le_rfl bot_le bot_le

/-- The literal Case-3 source hypothesis supplies the dimension and HD(3)
inputs directly.  Its `α = 2` component is not needed by the moment-free
radius algebra. -/
theorem exists_weightedTriangleX_le_case3Optimized_large_of_case3HD
    (M : SourceModelData) (h : M.Case3HD) {r : ℝ} (hr : Real.exp 4 ≤ r)
    (z : M.V) (hz : z ∈ M.ball r) :
    ∃ C : ℝ, 0 < C ∧ weightedTriangleX M r z ≤
      ENNReal.ofReal (case3OptimizedNearConst M (case3SrcConst M.d C M.S) *
        (r ^ 2 * (Real.log r) ^ (-2 : ℝ))) +
      ENNReal.ofReal (case3OptimizedFarConst M (case3SrcConst M.d C M.S) *
        (Real.log r) ^ (-2 : ℝ)) * M.cutMoment 1 r := by
  obtain ⟨C, hC, hHD⟩ := h.2.2
  exact ⟨C, hC, weightedTriangleX_le_case3Optimized_large_of_HD3
    M h.1 hC hHD hr z hz⟩

/-- **First-moment comparison corollary.**  The upper comparison is an explicit
hypothesis about the actual `cutMoment 1 r`, with exponent `M.α`; it is not
inferred from vanishing infinite-cluster probability.  Under the Case-3
identity `α = 2`, both optimized terms have exactly the printed envelope
`r^α * (log r)^(-2)`, with an explicit real constant. -/
theorem weightedTriangleX_le_case3Optimized_large_of_moment_upper
    (M : SourceModelData) (hd6 : M.d = 6) (hα2 : M.α = 2)
    {C : ℝ} (hC : 0 < C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (Real.log (M.S.ρ (toVec (x - y))))⁻¹ *
        (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    {a : ℝ} (ha : 0 ≤ a) {r : ℝ} (hr : Real.exp 4 ≤ r)
    (hχ : M.cutMoment 1 r ≤ ENNReal.ofReal (a * r ^ M.α))
    (z : M.V) (hz : z ∈ M.ball r) :
    weightedTriangleX M r z ≤ ENNReal.ofReal
      ((case3OptimizedNearConst M (case3SrcConst M.d C M.S) +
        a * case3OptimizedFarConst M (case3SrcConst M.d C M.S)) *
          (r ^ M.α * (Real.log r) ^ (-2 : ℝ))) := by
  let N := case3OptimizedNearConst M (case3SrcConst M.d C M.S)
  let F := case3OptimizedFarConst M (case3SrcConst M.d C M.S)
  let L := (Real.log r) ^ (-2 : ℝ)
  have hr2 : 2 ≤ r := two_le_of_exp_four_le hr
  have hr0 : 0 < r := by linarith
  have hN : 0 ≤ N := case3OptimizedNearConst_nonneg M (case3SrcConst_pos M.d C M.S).le
  have hF : 0 ≤ F := case3OptimizedFarConst_nonneg M (case3SrcConst_pos M.d C M.S).le
  have hL : 0 ≤ L := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hX : 0 ≤ r ^ M.α := Real.rpow_nonneg hr0.le _
  have hbase := weightedTriangleX_le_case3Optimized_large_of_HD3
    M hd6 hC hHD hr z hz
  calc
    weightedTriangleX M r z ≤ ENNReal.ofReal (N * (r ^ 2 * L)) +
        ENNReal.ofReal (F * L) * M.cutMoment 1 r := hbase
    _ ≤ ENNReal.ofReal (N * (r ^ 2 * L)) +
        ENNReal.ofReal (F * L) * ENNReal.ofReal (a * r ^ M.α) :=
      add_le_add le_rfl (mul_le_mul le_rfl hχ bot_le bot_le)
    _ = ENNReal.ofReal (N * (r ^ 2 * L)) +
        ENNReal.ofReal ((F * L) * (a * r ^ M.α)) := by
      rw [ENNReal.ofReal_mul (mul_nonneg hF hL)]
    _ = ENNReal.ofReal (N * (r ^ 2 * L) + (F * L) * (a * r ^ M.α)) :=
      (ENNReal.ofReal_add
        (mul_nonneg hN (mul_nonneg (sq_nonneg r) hL))
        (mul_nonneg (mul_nonneg hF hL) (mul_nonneg ha hX))).symm
    _ = ENNReal.ofReal ((N + a * F) * (r ^ M.α * L)) := by
      congr 1
      dsimp only [N, F, L]
      rw [hα2, Real.rpow_two]
      ring

/-- Eventual form of the first-moment comparison corollary.  This states the
actual asymptotic envelope on the range where the literal radius is valid;
it makes no assertion about the unresolved source-window comparison. -/
theorem eventually_weightedTriangleX_le_case3Optimized_of_moment_upper
    (M : SourceModelData) (hd6 : M.d = 6) (hα2 : M.α = 2)
    {C : ℝ} (hC : 0 < C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (Real.log (M.S.ρ (toVec (x - y))))⁻¹ *
        (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    {a : ℝ} (ha : 0 ≤ a)
    (hχ : ∀ᶠ r : ℝ in atTop, M.cutMoment 1 r ≤ ENNReal.ofReal (a * r ^ M.α)) :
    ∀ᶠ r : ℝ in atTop, ∀ z : M.V, z ∈ M.ball r →
      weightedTriangleX M r z ≤ ENNReal.ofReal
        ((case3OptimizedNearConst M (case3SrcConst M.d C M.S) +
          a * case3OptimizedFarConst M (case3SrcConst M.d C M.S)) *
            (r ^ M.α * (Real.log r) ^ (-2 : ℝ))) := by
  filter_upwards [eventually_ge_atTop (Real.exp 4), hχ] with r hr hχr
  intro z hz
  exact weightedTriangleX_le_case3Optimized_large_of_moment_upper
    M hd6 hα2 hC hHD ha hr hχr z hz

/-- The same eventual envelope directly from the literal Case-3 predicate and
an eventual cutoff first-moment comparison. -/
theorem eventually_weightedTriangleX_le_case3Optimized_of_case3HD
    (M : SourceModelData) (h : M.Case3HD) {a : ℝ} (ha : 0 ≤ a)
    (hχ : ∀ᶠ r : ℝ in atTop, M.cutMoment 1 r ≤ ENNReal.ofReal (a * r ^ M.α)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop, ∀ z : M.V, z ∈ M.ball r →
      weightedTriangleX M r z ≤ ENNReal.ofReal
        ((case3OptimizedNearConst M (case3SrcConst M.d C M.S) +
          a * case3OptimizedFarConst M (case3SrcConst M.d C M.S)) *
            (r ^ M.α * (Real.log r) ^ (-2 : ℝ))) := by
  obtain ⟨C, hC, hHD⟩ := h.2.2
  exact ⟨C, hC, eventually_weightedTriangleX_le_case3Optimized_of_moment_upper
    M h.1 h.2.1 hC hHD ha hχ⟩

end PercLib.CriticalLRP.Orchestration.I512

namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv

/-- A genuine normalized first-moment limit supplies an eventual upper
comparison with twice its limiting scale.  The lower half of the same limit
also excludes `cutMoment = ⊤` eventually: otherwise its `toReal` ratio would
be zero and could not tend to one. -/
theorem eventually_cutMoment_le_ofReal_two_mul_of_tendsto
    (M : SourceModelData) {κ : ℝ} (hκ : 0 < κ)
    (hP : Tendsto (fun r : ℝ => (M.cutMoment 1 r).toReal / (κ * r ^ M.α))
      atTop (𝓝 1)) :
    ∀ᶠ r : ℝ in atTop, M.cutMoment 1 r ≤ ENNReal.ofReal ((2 * κ) * r ^ M.α) := by
  have hupper : ∀ᶠ r : ℝ in atTop,
      (M.cutMoment 1 r).toReal / (κ * r ^ M.α) < 2 :=
    (tendsto_order.1 hP).2 2 (by norm_num)
  have hlower : ∀ᶠ r : ℝ in atTop,
      (1 / 2 : ℝ) < (M.cutMoment 1 r).toReal / (κ * r ^ M.α) :=
    (tendsto_order.1 hP).1 (1 / 2) (by norm_num)
  filter_upwards [hupper, hlower, eventually_gt_atTop (0 : ℝ)] with r hu hl hr0
  have hden : 0 < κ * r ^ M.α := mul_pos hκ (Real.rpow_pos_of_pos hr0 _)
  have hfin : M.cutMoment 1 r ≠ ⊤ := by
    intro ht
    rw [ht, ENNReal.toReal_top] at hl
    norm_num at hl
  have hm : (M.cutMoment 1 r).toReal < 2 * (κ * r ^ M.α) :=
    (div_lt_iff₀ hden).1 hu
  calc
    M.cutMoment 1 r = ENNReal.ofReal (M.cutMoment 1 r).toReal :=
      (ENNReal.ofReal_toReal hfin).symm
    _ ≤ ENNReal.ofReal ((2 * κ) * r ^ M.α) := by
      apply ENNReal.ofReal_le_ofReal
      simpa only [mul_assoc] using hm.le

/-- **Optimized Case-3 envelope from the standard first-moment asymptotic.**
Here `κ = α / β_c`, exactly the normalization of Proposition I.4.2.  The proof
uses the limit itself, not an axiomatized polynomial bound.  The unresolved
source-window comparison remains outside this theorem. -/
theorem eventually_weightedTriangleX_le_case3Optimized_of_firstMoment_asymptotic
    (M : SourceModelData) (h : M.Case3HD) (hβ : (0 : ℝ) < M.betaCrit)
    (hP : Tendsto (fun r : ℝ => (M.cutMoment 1 r).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop, ∀ z : M.V, z ∈ M.ball r →
      weightedTriangleX M r z ≤ ENNReal.ofReal
        ((case3OptimizedNearConst M (case3SrcConst M.d C M.S) +
          (2 * (M.α / (M.betaCrit : ℝ))) *
            case3OptimizedFarConst M (case3SrcConst M.d C M.S)) *
              (r ^ M.α * (Real.log r) ^ (-2 : ℝ))) := by
  obtain ⟨C, hC, hHD⟩ := h.2.2
  have hκ : 0 < M.α / (M.betaCrit : ℝ) := div_pos M.hα hβ
  refine ⟨C, hC, eventually_weightedTriangleX_le_case3Optimized_of_moment_upper
    M h.1 h.2.1 hC hHD (a := 2 * (M.α / (M.betaCrit : ℝ))) (by positivity) ?_⟩
  exact eventually_cutMoment_le_ofReal_two_mul_of_tendsto M hκ hP

end PercLib.CriticalLRP.Orchestration.I512

namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv

/-- The fixed factor three makes the radius compatible on the paper's whole
range `2 ≤ r`. -/
theorem two_mul_le_case3CompatibleRadius {r : ℝ} (hr : 2 ≤ r) :
    2 * r ≤ case3CompatibleRadius r := by
  have hr0 : 0 < r := by linarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  have hlog : (1 / 2 : ℝ) < Real.log r := by
    have hmono := Real.log_le_log (show (0 : ℝ) < 2 by norm_num) hr
    linarith
  have hs : (2 / 3 : ℝ) ≤ Real.sqrt (Real.log r) := by
    have hs' := Real.sqrt_le_sqrt (show (4 / 9 : ℝ) ≤ Real.log r by linarith)
    rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)] at hs'
    exact hs'
  have h3 : (2 : ℝ) ≤ 3 * Real.sqrt (Real.log r) := by linarith
  unfold case3CompatibleRadius case3OptimizedRadius
  calc
    2 * r ≤ (3 * Real.sqrt (Real.log r)) * r :=
      mul_le_mul_of_nonneg_right h3 hr0.le
    _ = 3 * (r * Real.sqrt (Real.log r)) := by ring

/-- Lower shifted-log comparisons for the uniformly compatible radius. -/
theorem case3CompatibleRadius_log_lower {r : ℝ} (hr : 2 ≤ r) :
    Real.log r ≤ LamR (case3CompatibleRadius r) ∧
      Real.log r ≤ Real.log (1 + case3CompatibleRadius r) := by
  have hr0 : 0 < r := by linarith
  have hR : 2 * r ≤ case3CompatibleRadius r := two_mul_le_case3CompatibleRadius hr
  constructor
  · apply Real.log_le_log hr0
    linarith
  · apply Real.log_le_log hr0
    linarith

/-- Near evaluation for the uniformly compatible radius, with its explicit
factor `9`. -/
theorem case3CompatibleNearConst_radius_le (M : SourceModelData) {C : ℝ}
    (hC : 0 ≤ C) {r : ℝ} (hr : 2 ≤ r) :
    case3OptimizedNearConst M C *
        (case3CompatibleRadius r ^ 2 * LamR (case3CompatibleRadius r) ^ (-3 : ℝ)) ≤
      (9 * case3OptimizedNearConst M C) * (r ^ 2 * (Real.log r) ^ (-2 : ℝ)) := by
  have hr0 : 0 < r := by linarith
  have hlog0 : 0 < Real.log r := Real.log_pos (by linarith)
  have hlog := (case3CompatibleRadius_log_lower hr).1
  have hlogpow : LamR (case3CompatibleRadius r) ^ (-3 : ℝ) ≤
      (Real.log r) ^ (-3 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hlog0 hlog (by norm_num)
  have hRsq : case3CompatibleRadius r ^ 2 = 9 * (r ^ 2 * Real.log r) := by
    unfold case3CompatibleRadius case3OptimizedRadius
    calc
      (3 * (r * Real.sqrt (Real.log r))) ^ 2 =
          9 * (r ^ 2 * (Real.sqrt (Real.log r)) ^ 2) := by ring
      _ = 9 * (r ^ 2 * Real.log r) := by rw [Real.sq_sqrt hlog0.le]
  have hpow : Real.log r * (Real.log r) ^ (-3 : ℝ) =
      (Real.log r) ^ (-2 : ℝ) := by
    calc
      Real.log r * (Real.log r) ^ (-3 : ℝ) =
          (Real.log r) ^ (1 : ℝ) * (Real.log r) ^ (-3 : ℝ) := by
        rw [Real.rpow_one]
      _ = (Real.log r) ^ ((1 : ℝ) + (-3 : ℝ)) :=
        (Real.rpow_add hlog0 _ _).symm
      _ = (Real.log r) ^ (-2 : ℝ) := by norm_num
  rw [hRsq]
  calc
    case3OptimizedNearConst M C *
        (9 * (r ^ 2 * Real.log r) * LamR (case3CompatibleRadius r) ^ (-3 : ℝ)) ≤
      case3OptimizedNearConst M C *
        (9 * (r ^ 2 * Real.log r) * (Real.log r) ^ (-3 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (case3OptimizedNearConst_nonneg M hC)
      apply mul_le_mul_of_nonneg_left hlogpow
      positivity
    _ = (9 * case3OptimizedNearConst M C) * (r ^ 2 * (Real.log r) ^ (-2 : ℝ)) := by
      calc
        case3OptimizedNearConst M C *
            (9 * (r ^ 2 * Real.log r) * (Real.log r) ^ (-3 : ℝ)) =
            case3OptimizedNearConst M C *
              (9 * (r ^ 2 * (Real.log r * (Real.log r) ^ (-3 : ℝ)))) := by ring
        _ = (9 * case3OptimizedNearConst M C) *
            (r ^ 2 * (Real.log r) ^ (-2 : ℝ)) := by rw [hpow]; ring

/-- Far evaluation for the uniformly compatible radius. -/
theorem case3FarConst_case3CompatibleRadius_le (M : SourceModelData) {C : ℝ}
    (hC : 0 ≤ C) {r : ℝ} (hr : 2 ≤ r) :
    case3FarConst M C (1 / (2 * srcLowerUnit M.S)) (case3CompatibleRadius r) ≤
      case3OptimizedFarConst M C * (Real.log r) ^ (-2 : ℝ) := by
  have hlog0 : 0 < Real.log r := Real.log_pos (by linarith)
  have hlog := (case3CompatibleRadius_log_lower hr).2
  have hlogpow : (Real.log (1 + case3CompatibleRadius r)) ^ (-2 : ℝ) ≤
      (Real.log r) ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hlog0 hlog (by norm_num)
  exact mul_le_mul_of_nonneg_left hlogpow (case3OptimizedFarConst_nonneg M hC)

end PercLib.CriticalLRP.Orchestration.I512

namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv

/-- **Uniformly radius-compatible Case-3 bound for every `2 ≤ r`.**
The radius here is explicitly `3*r*sqrt(log r)`, not the exact optimized radius;
the resulting factor `9` is retained in the near term.  The cutoff first moment
and the original `z-x` window remain unchanged. -/
theorem weightedTriangleX_le_case3Compatible_of_HD3
    (M : SourceModelData) (hd6 : M.d = 6) {C : ℝ} (hC : 0 < C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (Real.log (M.S.ρ (toVec (x - y))))⁻¹ *
        (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    {r : ℝ} (hr : 2 ≤ r) (z : M.V) (hz : z ∈ M.ball r) :
    weightedTriangleX M r z ≤
      ENNReal.ofReal ((9 * case3OptimizedNearConst M (case3SrcConst M.d C M.S)) *
        (r ^ 2 * (Real.log r) ^ (-2 : ℝ))) +
      ENNReal.ofReal (case3OptimizedFarConst M (case3SrcConst M.d C M.S) *
        (Real.log r) ^ (-2 : ℝ)) * M.cutMoment 1 r := by
  have hR : 2 * r ≤ case3CompatibleRadius r := two_mul_le_case3CompatibleRadius hr
  have hbase := weightedTriangleX_le_case3_near_scale_add_far_sourceBall_of_HD3
    M hd6 hC hHD r (case3CompatibleRadius r) z hr hR hz
  refine hbase.trans (add_le_add ?_ ?_)
  · have hn : 0 ≤ case3NearConst M (case3SrcConst M.d C M.S) :=
      case3NearConst_nonneg M (case3SrcConst_pos M.d C M.S).le
    calc
      ENNReal.ofReal (case3NearConst M (case3SrcConst M.d C M.S)) * ENNReal.ofReal
          (2 * (1 + CriticalLRPConv.ballShellConst 6 2 2 *
            CriticalLRPConv.ballShellConst 6 2 4) *
              (1 / (2 * srcLowerUnit M.S) + 2) * case3CompatibleRadius r ^ 2 *
                LamR (case3CompatibleRadius r) ^ (-3 : ℝ)) =
          ENNReal.ofReal (case3NearConst M (case3SrcConst M.d C M.S) *
            (2 * (1 + CriticalLRPConv.ballShellConst 6 2 2 *
              CriticalLRPConv.ballShellConst 6 2 4) *
                (1 / (2 * srcLowerUnit M.S) + 2) * case3CompatibleRadius r ^ 2 *
                  LamR (case3CompatibleRadius r) ^ (-3 : ℝ))) :=
        (ENNReal.ofReal_mul hn).symm
      _ ≤ ENNReal.ofReal ((9 * case3OptimizedNearConst M (case3SrcConst M.d C M.S)) *
          (r ^ 2 * (Real.log r) ^ (-2 : ℝ))) := by
        apply ENNReal.ofReal_le_ofReal
        simpa only [case3OptimizedNearConst, mul_assoc] using
          case3CompatibleNearConst_radius_le M (case3SrcConst_pos M.d C M.S).le hr
  · exact mul_le_mul
      (ENNReal.ofReal_le_ofReal
        (case3FarConst_case3CompatibleRadius_le M (case3SrcConst_pos M.d C M.S).le hr))
      le_rfl bot_le bot_le

/-- First-moment comparison on the whole range `2 ≤ r`, using the uniformly
compatible radius and retaining the exact near factor `9`. -/
theorem weightedTriangleX_le_case3Compatible_of_moment_upper
    (M : SourceModelData) (hd6 : M.d = 6) (hα2 : M.α = 2)
    {C : ℝ} (hC : 0 < C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (Real.log (M.S.ρ (toVec (x - y))))⁻¹ *
        (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    {a : ℝ} (ha : 0 ≤ a) {r : ℝ} (hr : 2 ≤ r)
    (hχ : M.cutMoment 1 r ≤ ENNReal.ofReal (a * r ^ M.α))
    (z : M.V) (hz : z ∈ M.ball r) :
    weightedTriangleX M r z ≤ ENNReal.ofReal
      ((9 * case3OptimizedNearConst M (case3SrcConst M.d C M.S) +
        a * case3OptimizedFarConst M (case3SrcConst M.d C M.S)) *
          (r ^ M.α * (Real.log r) ^ (-2 : ℝ))) := by
  let N := case3OptimizedNearConst M (case3SrcConst M.d C M.S)
  let F := case3OptimizedFarConst M (case3SrcConst M.d C M.S)
  let L := (Real.log r) ^ (-2 : ℝ)
  have hr0 : 0 < r := by linarith
  have hN : 0 ≤ N := case3OptimizedNearConst_nonneg M (case3SrcConst_pos M.d C M.S).le
  have hF : 0 ≤ F := case3OptimizedFarConst_nonneg M (case3SrcConst_pos M.d C M.S).le
  have hL : 0 ≤ L := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hX : 0 ≤ r ^ M.α := Real.rpow_nonneg hr0.le _
  have hbase := weightedTriangleX_le_case3Compatible_of_HD3 M hd6 hC hHD hr z hz
  calc
    weightedTriangleX M r z ≤ ENNReal.ofReal ((9 * N) * (r ^ 2 * L)) +
        ENNReal.ofReal (F * L) * M.cutMoment 1 r := hbase
    _ ≤ ENNReal.ofReal ((9 * N) * (r ^ 2 * L)) +
        ENNReal.ofReal (F * L) * ENNReal.ofReal (a * r ^ M.α) :=
      add_le_add le_rfl (mul_le_mul le_rfl hχ bot_le bot_le)
    _ = ENNReal.ofReal ((9 * N) * (r ^ 2 * L)) +
        ENNReal.ofReal ((F * L) * (a * r ^ M.α)) := by
      rw [ENNReal.ofReal_mul (mul_nonneg hF hL)]
    _ = ENNReal.ofReal ((9 * N) * (r ^ 2 * L) + (F * L) * (a * r ^ M.α)) :=
      (ENNReal.ofReal_add
        (mul_nonneg (mul_nonneg (by norm_num) hN) (mul_nonneg (sq_nonneg r) hL))
        (mul_nonneg (mul_nonneg hF hL) (mul_nonneg ha hX))).symm
    _ = ENNReal.ofReal ((9 * N + a * F) * (r ^ M.α * L)) := by
      congr 1
      dsimp only [N, F, L]
      rw [hα2, Real.rpow_two]
      ring

/-- **Uniformly compatible asymptotic envelope.**  This combines the standard
normalized first-moment limit with the fixed-constant radius valid for every
`2 ≤ r`.  The conclusion is eventual only because the supplied moment limit is
an asymptotic input, and it still does not assert the source-window repair. -/
theorem eventually_weightedTriangleX_le_case3Compatible_of_firstMoment_asymptotic
    (M : SourceModelData) (h : M.Case3HD) (hβ : (0 : ℝ) < M.betaCrit)
    (hP : Tendsto (fun r : ℝ => (M.cutMoment 1 r).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop, ∀ z : M.V, z ∈ M.ball r →
      weightedTriangleX M r z ≤ ENNReal.ofReal
        ((9 * case3OptimizedNearConst M (case3SrcConst M.d C M.S) +
          (2 * (M.α / (M.betaCrit : ℝ))) *
            case3OptimizedFarConst M (case3SrcConst M.d C M.S)) *
              (r ^ M.α * (Real.log r) ^ (-2 : ℝ))) := by
  obtain ⟨C, hC, hHD⟩ := h.2.2
  have hκ : 0 < M.α / (M.betaCrit : ℝ) := div_pos M.hα hβ
  have hχ := eventually_cutMoment_le_ofReal_two_mul_of_tendsto M hκ hP
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), hχ] with r hr hχr
  intro z hz
  exact weightedTriangleX_le_case3Compatible_of_moment_upper
    M h.1 h.2.1 hC hHD (a := 2 * (M.α / (M.betaCrit : ℝ))) (by positivity) hr hχr z hz

end PercLib.CriticalLRP.Orchestration.I512
