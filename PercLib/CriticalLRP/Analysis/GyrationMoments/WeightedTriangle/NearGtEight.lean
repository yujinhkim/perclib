/-
Accepted and independently rebuilt from Ultramath `smx46t47y`, member `m6`.
Production review base `9dd6fbfa87e027bb8195943fa5460c8398657e48`;
reviewed scratch source `.ultramath/smx46t47y/m6/NearGtEight.lean`.

Case 2 of Lemma I.5.12: the d > 8 near-kernel regime.

Source: Tom Hutchcroft, Critical long-range percolation I,
arXiv:2508.18807v1, p. 65 (paper-tex.txt lines 1953--1967).
The cutoff near sum is bounded for every finite R by the untruncated
convolution sum.  No R -> infinity argument for the far term is made.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.Basic

/-!
# The `d > 8` near-kernel regime

The literal near sum is summable and bounded by an explicit convolution constant;
the weighted-triangle corollary retains its far term and cutoff first moment.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false

@[expose] public section

open scoped ENNReal BigOperators

namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv

/-- For `d > 8`, the two `(d-4)`-kernel factors form a summable real-valued
family on the literal integer lattice, uniformly in the translate `z`. -/
theorem summable_case2NearProduct_of_gt_eight {d : ℕ} (hd : 8 < d)
    (z : Fin d → ℤ) :
    Summable (fun x : Fin d → ℤ =>
      Wt ((d : ℝ) - 4) 0 ‖x‖ * Wt ((d : ℝ) - 4) 0 ‖z - x‖) := by
  have hd1 : 1 ≤ d := by omega
  have hdR : (4 : ℝ) + 4 < (d : ℝ) := by exact_mod_cast hd
  simpa only [CriticalLRPConv.convMajorant, sub_eq_add_neg] using
    (CriticalLRPConv.summable_convMajorant (d := d) (a := 4) (b := 4)
      (ah := 0) (bh := 0) hd1 (by norm_num) (by norm_num) hdR
      (by norm_num) (by norm_num) z)

/-- The convolution target at `a=b=4` is at most one when `d > 8`. -/
theorem case2ConvTarget_four_four_le_one {d : ℕ} (hd : 8 < d)
    (z : Fin d → ℤ) :
    CriticalLRPConv.convTarget (d := d) 4 4 0 0 z ≤ 1 := by
  have hdR : (8 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [CriticalLRPConv.convTarget, CriticalLRPConv.convTargetR]
  simp only [add_zero, CriticalLRPConv.Wt_zero_log]
  apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg z])
  linarith

/-- Untruncated evaluation of the near sum in the `d > 8` regime.  The
constant is the production convolution-region constant, not a new analytic
hypothesis. -/
theorem tsum_case2NearProduct_le_convConst_of_gt_eight {d : ℕ} (hd : 8 < d)
    (z : Fin d → ℤ) :
    (∑' x : Fin d → ℤ,
      Wt ((d : ℝ) - 4) 0 ‖x‖ * Wt ((d : ℝ) - 4) 0 ‖z - x‖) ≤
        CriticalLRPConv.convConst d 4 4 0 0 := by
  have hd1 : 1 ≤ d := by omega
  have hdR : (4 : ℝ) + 4 < (d : ℝ) := by exact_mod_cast hd
  have hconst : 0 ≤ CriticalLRPConv.convConst d 4 4 0 0 :=
    SrcNormConv.convConst_nonneg hd1 (by norm_num) (by norm_num) hdR
      (by norm_num) (by norm_num)
  calc
    (∑' x : Fin d → ℤ,
      Wt ((d : ℝ) - 4) 0 ‖x‖ * Wt ((d : ℝ) - 4) 0 ‖z - x‖) ≤
        CriticalLRPConv.convConst d 4 4 0 0 *
          CriticalLRPConv.convTarget 4 4 0 0 z := by
      simpa only [CriticalLRPConv.convMajorant, sub_eq_add_neg] using
        (CriticalLRPConv.tsum_convMajorant_le (d := d) (a := 4) (b := 4)
          (ah := 0) (bh := 0) hd1 (by norm_num) (by norm_num) hdR
          (by norm_num) (by norm_num) z)
    _ ≤ CriticalLRPConv.convConst d 4 4 0 0 * 1 :=
      mul_le_mul_of_nonneg_left (case2ConvTarget_four_four_le_one hd z) hconst
    _ = CriticalLRPConv.convConst d 4 4 0 0 := mul_one _

/-- The literal `case2Near` sum is uniformly bounded in `R` and `z` in the
source's `d > 8` regime.  The proof first establishes real summability, then
uses it to commute `ENNReal.ofReal` with the infinite sum. -/
theorem case2Near_le_ofReal_convConst_of_gt_eight (M : SourceModelData)
    (hd : 8 < M.d) (z : M.V) (R : ℝ) :
    case2Near M z R ≤ ENNReal.ofReal (CriticalLRPConv.convConst M.d 4 4 0 0) := by
  have hnonneg : ∀ x : M.V, 0 ≤
      Wt ((M.d : ℝ) - 4) 0 ‖x‖ * Wt ((M.d : ℝ) - 4) 0 ‖z - x‖ := by
    intro x
    exact mul_nonneg (Wt_nonneg (norm_nonneg _)) (Wt_nonneg (norm_nonneg _))
  calc
    case2Near M z R ≤ ∑' x : M.V, ENNReal.ofReal
        (Wt ((M.d : ℝ) - 4) 0 ‖x‖ * Wt ((M.d : ℝ) - 4) 0 ‖z - x‖) := by
      rw [case2Near]
      apply ENNReal.tsum_le_tsum
      intro x
      by_cases hx : 1 + ‖z - x‖ ≤ R <;> simp [hx]
    _ = ENNReal.ofReal (∑' x : M.V,
        Wt ((M.d : ℝ) - 4) 0 ‖x‖ * Wt ((M.d : ℝ) - 4) 0 ‖z - x‖) :=
      (ENNReal.ofReal_tsum_of_nonneg hnonneg
        (summable_case2NearProduct_of_gt_eight hd z)).symm
    _ ≤ ENNReal.ofReal (CriticalLRPConv.convConst M.d 4 4 0 0) :=
      ENNReal.ofReal_le_ofReal (tsum_case2NearProduct_le_convConst_of_gt_eight hd z)

/-- Source-radius near/far estimate with the `d > 8` near term evaluated.
The exact cutoff first moment and its finite-`R` far coefficient are retained. -/
theorem weightedTriangleX_le_gt_eight_near_eval_add_far_sourceBall
    (M : SourceModelData) (hd : 8 < M.d) {C : ℝ} (hC : 1 ≤ C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (r R : ℝ) (z : M.V) (hr : 2 ≤ r) (hR : 2 * r ≤ R) (hz : z ∈ M.ball r) :
    weightedTriangleX M r z ≤
      ENNReal.ofReal (case2NearConst M C) *
          ENNReal.ofReal (CriticalLRPConv.convConst M.d 4 4 0 0) +
        ENNReal.ofReal (case2FarConst M C (1 / (2 * srcLowerUnit M.S)) R) *
          M.cutMoment 1 r := by
  refine (weightedTriangleX_le_case2Near_add_far_sourceBall M (by omega) hC hHD
    r R z hr hR hz).trans ?_
  exact add_le_add
    (mul_le_mul le_rfl (case2Near_le_ofReal_convConst_of_gt_eight M hd z R)
      bot_le bot_le) le_rfl

/-- Non-vacuity in dimension nine: the untruncated positive kernel sum is at
least one, witnessed by `x=0`; the preceding theorems therefore bound a
nonzero infinite lattice sum, not an empty or identically zero family. -/
example : (1 : ℝ≥0∞) ≤ ∑' x : Fin 9 → ℤ, ENNReal.ofReal
    (Wt ((9 : ℝ) - 4) 0 ‖x‖ * Wt ((9 : ℝ) - 4) 0 ‖(0 : Fin 9 → ℤ) - x‖) := by
  calc
    (1 : ℝ≥0∞) = ENNReal.ofReal
        (Wt ((9 : ℝ) - 4) 0 ‖(0 : Fin 9 → ℤ)‖ *
          Wt ((9 : ℝ) - 4) 0 ‖(0 : Fin 9 → ℤ) - 0‖) := by
      simp [CriticalLRPConv.Wt_zero_log]
    _ ≤ _ := ENNReal.le_tsum
      (f := fun x : Fin 9 → ℤ => ENNReal.ofReal
        (Wt ((9 : ℝ) - 4) 0 ‖x‖ * Wt ((9 : ℝ) - 4) 0 ‖(0 : Fin 9 → ℤ) - x‖)) 0

end PercLib.CriticalLRP.Orchestration.I512

#print axioms PercLib.CriticalLRP.Orchestration.I512.summable_case2NearProduct_of_gt_eight
#print axioms PercLib.CriticalLRP.Orchestration.I512.case2ConvTarget_four_four_le_one
#print axioms PercLib.CriticalLRP.Orchestration.I512.tsum_case2NearProduct_le_convConst_of_gt_eight
#print axioms PercLib.CriticalLRP.Orchestration.I512.case2Near_le_ofReal_convConst_of_gt_eight
#print axioms PercLib.CriticalLRP.Orchestration.I512.weightedTriangleX_le_gt_eight_near_eval_add_far_sourceBall
