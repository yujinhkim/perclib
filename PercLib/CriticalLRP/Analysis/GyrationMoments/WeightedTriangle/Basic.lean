/-
Accepted and independently rebuilt from Ultramath `smx44ymlk`, member `m5`.
Production review base `5f28c8b9536c7667490f7b1b0a953771ae4186fd`;
reviewed scratch source `.ultramath/smx44ymlk/m5/Basic.lean`.

Consolidated Case-2 development for Lemma I.5.12, retaining the literal
squared Euclidean weighted cutoff triangle. Source: arXiv:2508.18807v1, p.65.
-/
module

public import PercLib.CriticalLRP.Analysis.OpenTriangle.Case2Literal.Model
public import PercLib.CriticalLRP.Analysis.Cutoff.RowSum

/-!
# Case-2 near/far estimate for the spatially weighted triangle

The inner uncut convolution bound is derived from the explicit HD premise. The
remaining near-kernel estimates, radius optimization, Case 3 and shifted-weight
sum are not inferred from this component.
-/

set_option autoImplicit false
set_option linter.style.longLine false

@[expose] public section

open scoped ENNReal BigOperators

namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv

/-- The literal squared Euclidean norm on the integer lattice, as a sum of squared coordinates. -/
def sqEuclid {d : ℕ} (x : Fin d → ℤ) : ℝ := ∑ i, (x i : ℝ) ^ 2

/-- The `‖x‖²`-weighted cutoff triangle, with the three legs summed in the source's order. -/
noncomputable def weightedTriangleX (M : SourceModelData) (r : ℝ) (z : M.V) : ℝ≥0∞ :=
  ∑' x, ∑' y, ENNReal.ofReal (sqEuclid x) * M.cutTwoPointE r 0 x *
    M.cutTwoPointE r x y * M.cutTwoPointE r y z

/-- The near kernel sum left by the Case 2 proof of Lemma I.5.12.  The near region is
`1 + ‖z-x‖ ≤ R`; both factors have exponent `-(d-4)`. -/
noncomputable def case2Near (M : SourceModelData) (z : M.V) (R : ℝ) : ℝ≥0∞ :=
  ∑' x : M.V, if 1 + ‖z - x‖ ≤ R then
    ENNReal.ofReal (Wt ((M.d : ℝ) - 4) 0 ‖x‖ * Wt ((M.d : ℝ) - 4) 0 ‖z - x‖)
    else 0

/-- The explicit constant returned by one Case 2 convolution, after conversion from the
normalized source norm to the lattice supremum norm. -/
noncomputable def case2TwoConst (M : SourceModelData) (C : ℝ) : ℝ :=
  let Cbar := C * srcLowerUnit M.S ^ (-((M.d : ℝ) - 2))
  (Cbar * 2 ^ ((M.d : ℝ) - 2)) * (Cbar * 2 ^ ((M.d : ℝ) - 2)) * convConst M.d 2 2 0 0

/-- The constant dominating one cutoff two-point value by `Wt (d-2) 0`. -/
noncomputable def case2ProfileConst (M : SourceModelData) (C : ℝ) : ℝ :=
  (C * srcLowerUnit M.S ^ (-((M.d : ℝ) - 2))) * 2 ^ ((M.d : ℝ) - 2)

/-- Constant multiplying the explicit near kernel sum. -/
noncomputable def case2NearConst (M : SourceModelData) (C : ℝ) : ℝ :=
  (M.d : ℝ) * case2ProfileConst M C * case2TwoConst M C

/-- Constant multiplying the cutoff first moment in the far term. -/
noncomputable def case2FarConst (M : SourceModelData) (C q R : ℝ) : ℝ :=
  (M.d : ℝ) * case2TwoConst M C * (1 + q) ^ 2 * R ^ ((6 : ℝ) - M.d)

end PercLib.CriticalLRP.Orchestration.I512


/- Consolidated from the independently checked `Core.lean` continuation. -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false

@[expose] public section

open scoped ENNReal BigOperators

namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv

/-- Squared Euclidean length is at most `d` times the squared lattice supremum norm. -/
theorem sqEuclid_le_card_mul_norm_sq {d : ℕ} (x : Fin d → ℤ) :
    sqEuclid x ≤ (d : ℝ) * ‖x‖ ^ 2 := by
  have hi : ∀ i : Fin d, (x i : ℝ) ^ 2 ≤ ‖x‖ ^ 2 := by
    intro i
    have hle : ‖(toVec x) i‖ ≤ ‖toVec x‖ := norm_le_pi_norm (toVec x) i
    have hnorm : ‖toVec x‖ = ‖x‖ := by
      rw [norm_toVec_eq_linfNorm, coe_norm_eq_linfNorm]
    rw [hnorm] at hle
    have hcast : ‖(toVec x) i‖ = |(x i : ℝ)| := by simp [toVec, Real.norm_eq_abs]
    rw [hcast] at hle
    nlinarith [norm_nonneg x, abs_nonneg (x i : ℝ), sq_abs (x i : ℝ)]
  calc
    sqEuclid x = ∑ i : Fin d, (x i : ℝ) ^ 2 := rfl
    _ ≤ ∑ _i : Fin d, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => hi i
    _ = (d : ℝ) * ‖x‖ ^ 2 := by simp

/-- Coarse comparison in the far region.  Only the triangle inequality and
`‖z‖ ≤ qR`, `R < 1 + ‖z-x‖` are used. -/
theorem one_add_norm_le_one_add_q {d : ℕ} (x z : Fin d → ℤ) (q R : ℝ)
    (hq : 0 ≤ q) (hz : ‖z‖ ≤ q * R) (hfar : R < 1 + ‖z - x‖) :
    1 + ‖x‖ ≤ (1 + q) * (1 + ‖z - x‖) := by
  have htri : ‖x‖ ≤ ‖z‖ + ‖z - x‖ := by
    have h := norm_sub_le z (z - x)
    simpa only [sub_sub_cancel] using h
  have hn : 0 ≤ ‖z - x‖ := norm_nonneg _
  have hmul : q * R ≤ q * (1 + ‖z - x‖) := mul_le_mul_of_nonneg_left hfar.le hq
  calc
    1 + ‖x‖ ≤ 1 + ‖z‖ + ‖z - x‖ := by linarith
    _ ≤ 1 + q * R + ‖z - x‖ := by linarith
    _ ≤ 1 + q * (1 + ‖z - x‖) + ‖z - x‖ := by linarith
    _ = (1 + q) * (1 + ‖z - x‖) := by ring

/-- The real inequality sitting behind the near summand. -/
theorem sqEuclid_mul_le_near {d : ℕ} (x : Fin d → ℤ) (Cbar : ℝ)
    (hC : 0 ≤ Cbar) :
    sqEuclid x * (Cbar * Wt ((d : ℝ) - 2) 0 ‖x‖) ≤
      (d : ℝ) * Cbar * Wt ((d : ℝ) - 4) 0 ‖x‖ := by
  have hn : 0 ≤ ‖x‖ := norm_nonneg x
  have hb : 0 < 1 + ‖x‖ := by linarith
  have hs : 0 ≤ sqEuclid x := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hw : 0 ≤ Wt ((d : ℝ) - 2) 0 ‖x‖ := Wt_nonneg hn
  have hmul := mul_le_mul (sqEuclid_le_card_mul_norm_sq x)
    (le_refl (Cbar * Wt ((d : ℝ) - 2) 0 ‖x‖)) (mul_nonneg hC hw)
    (mul_nonneg (Nat.cast_nonneg d) (sq_nonneg ‖x‖))
  calc
    sqEuclid x * (Cbar * Wt ((d : ℝ) - 2) 0 ‖x‖)
        ≤ ((d : ℝ) * ‖x‖ ^ 2) * (Cbar * Wt ((d : ℝ) - 2) 0 ‖x‖) := hmul
    _ ≤ ((d : ℝ) * (1 + ‖x‖) ^ 2) * (Cbar * Wt ((d : ℝ) - 2) 0 ‖x‖) := by
      gcongr
      nlinarith
    _ = ((d : ℝ) * Cbar) *
        ((1 + ‖x‖) ^ (2 : ℕ) * (1 + ‖x‖) ^ (-((d : ℝ) - 2))) := by
      rw [Wt_zero_log]
      ring
    _ = (d : ℝ) * Cbar * Wt ((d : ℝ) - 4) 0 ‖x‖ := by
      rw [← Real.rpow_two, ← Real.rpow_add hb, Wt_zero_log]
      congr 2
      ring

/-- In the far region, the squared weight and the convolution kernel cost at most
`(1+q)^2 R^(6-d)`, before the cutoff two-point row sum is taken. -/
theorem sqEuclid_mul_wt_le_far {d : ℕ} (x z : Fin d → ℤ) (q R K₂ : ℝ)
    (hd : 6 ≤ d) (hK₂ : 0 ≤ K₂) (hq : 0 ≤ q) (hR : 0 < R)
    (hz : ‖z‖ ≤ q * R) (hfar : R < 1 + ‖z - x‖) :
    sqEuclid x * (K₂ * Wt ((d : ℝ) - 4) 0 ‖z - x‖) ≤
      (d : ℝ) * K₂ * (1 + q) ^ 2 * R ^ ((6 : ℝ) - d) := by
  have hu : 0 ≤ ‖z - x‖ := norm_nonneg _
  have hbu : 0 < 1 + ‖z - x‖ := by linarith
  have hcomp := one_add_norm_le_one_add_q x z q R hq hz hfar
  have hsquare : sqEuclid x ≤
      (d : ℝ) * ((1 + q) * (1 + ‖z - x‖)) ^ 2 := by
    calc
      sqEuclid x ≤ (d : ℝ) * ‖x‖ ^ 2 := sqEuclid_le_card_mul_norm_sq x
      _ ≤ (d : ℝ) * (1 + ‖x‖) ^ 2 := by
        gcongr
        nlinarith [norm_nonneg x]
      _ ≤ (d : ℝ) * ((1 + q) * (1 + ‖z - x‖)) ^ 2 := by gcongr
  have hw : 0 ≤ Wt ((d : ℝ) - 4) 0 ‖z - x‖ := Wt_nonneg hu
  have hmul := mul_le_mul_of_nonneg_right hsquare (mul_nonneg hK₂ hw)
  calc
    sqEuclid x * (K₂ * Wt ((d : ℝ) - 4) 0 ‖z - x‖)
        ≤ ((d : ℝ) * ((1 + q) * (1 + ‖z - x‖)) ^ 2) *
          (K₂ * Wt ((d : ℝ) - 4) 0 ‖z - x‖) := hmul
    _ = ((d : ℝ) * K₂ * (1 + q) ^ 2) *
        ((1 + ‖z - x‖) ^ (2 : ℕ) * (1 + ‖z - x‖) ^ (-((d : ℝ) - 4))) := by
      rw [Wt_zero_log]
      ring
    _ = ((d : ℝ) * K₂ * (1 + q) ^ 2) * (1 + ‖z - x‖) ^ ((6 : ℝ) - d) := by
      have hp : (1 + ‖z - x‖) ^ (2 : ℕ) * (1 + ‖z - x‖) ^ (-((d : ℝ) - 4)) =
          (1 + ‖z - x‖) ^ ((6 : ℝ) - d) := by
        rw [← Real.rpow_two, ← Real.rpow_add hbu]
        congr 1
        ring
      rw [hp]
    _ ≤ (d : ℝ) * K₂ * (1 + q) ^ 2 * R ^ ((6 : ℝ) - d) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_nonpos hR hfar.le
      have hdR : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith

end PercLib.CriticalLRP.Orchestration.I512

#print axioms PercLib.CriticalLRP.Orchestration.I512.sqEuclid_le_card_mul_norm_sq
#print axioms PercLib.CriticalLRP.Orchestration.I512.one_add_norm_le_one_add_q
#print axioms PercLib.CriticalLRP.Orchestration.I512.sqEuclid_mul_le_near
#print axioms PercLib.CriticalLRP.Orchestration.I512.sqEuclid_mul_wt_le_far


/- Consolidated from the independently checked `Bridge.lean` continuation. -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false

@[expose] public section

open scoped ENNReal BigOperators

namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv

/-- Translation invariance for the configured uncut `ℝ≥0∞` two-point function. -/
theorem twoPointE_eq_origin (M : SourceModelData) (x y : M.V) :
    M.twoPointE M.betaCrit x y = M.twoPointE M.betaCrit 0 (y - x) := by
  exact twoPointFunction_eq_origin M.kernel_shift M.kernel_nonneg M.betaCrit x y

/-- The origin profile is exactly the literal Case 2 profile used by the convolution assembly. -/
theorem twoPointE_zero_eq_ofReal_litT (M : SourceModelData) (x : M.V) :
    M.twoPointE M.betaCrit 0 x =
      ENNReal.ofReal (HD.litT M.kernel M.kernel_nonneg M.betaCrit x) := by
  exact (HD.ofReal_litT M.kernel M.kernel_nonneg M.betaCrit x).symm

/-- The constant at which the source-norm HD hypothesis becomes a supremum-norm hypothesis. -/
theorem one_le_case2Bar (M : SourceModelData) (hd : 6 < M.d) {C : ℝ} (hC : 1 ≤ C) :
    1 ≤ C * srcLowerUnit M.S ^ (-((M.d : ℝ) - 2)) := by
  have hp := M.one_le_srcLowerUnit_rpow (show 2 < M.d by omega)
  nlinarith

/-- Nonnegativity of the explicit one-convolution constant. -/
theorem case2TwoConst_nonneg (M : SourceModelData) (hd : 6 < M.d) {C : ℝ}
    (hC : 1 ≤ C) : 0 ≤ case2TwoConst M C := by
  have hbar : 0 ≤ C * srcLowerUnit M.S ^ (-((M.d : ℝ) - 2)) := by
    have := one_le_case2Bar M hd hC
    linarith
  have hd4 : (2 : ℝ) + 2 < (M.d : ℝ) := by exact_mod_cast (show 4 < M.d by omega)
  have hc : 0 ≤ convConst M.d 2 2 0 0 :=
    SrcNormConv.convConst_nonneg (show 1 ≤ M.d by omega) (by norm_num) (by norm_num)
      hd4 (by norm_num) (by norm_num)
  unfold case2TwoConst
  positivity

/-- The one-profile constant is nonnegative. -/
theorem case2ProfileConst_nonneg (M : SourceModelData) (hd : 6 < M.d) {C : ℝ}
    (hC : 1 ≤ C) : 0 ≤ case2ProfileConst M C := by
  have hbar := one_le_case2Bar M hd hC
  unfold case2ProfileConst
  positivity

/-- The near multiplier is nonnegative. -/
theorem case2NearConst_nonneg (M : SourceModelData) (hd : 6 < M.d) {C : ℝ}
    (hC : 1 ≤ C) : 0 ≤ case2NearConst M C := by
  have hp := case2ProfileConst_nonneg M hd hC
  have hk := case2TwoConst_nonneg M hd hC
  unfold case2NearConst
  positivity

/-- Every cutoff two-point value is dominated by the literal Case 2 majorant. -/
theorem cutTwoPoint_le_case2Wt (M : SourceModelData) (hd : 6 < M.d) {C : ℝ}
    (hC : 1 ≤ C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (r : ℝ) (x : M.V) :
    M.cutTwoPoint r 0 x ≤ case2ProfileConst M C * Wt ((M.d : ℝ) - 2) 0 ‖x‖ := by
  have hbar := one_le_case2Bar M hd hC
  have ht : ∀ x : M.V, x ≠ 0 → HD.litT M.kernel M.kernel_nonneg M.betaCrit x ≤
      (C * srcLowerUnit M.S ^ (-((M.d : ℝ) - 2))) * ‖x‖ ^ (-(M.d : ℝ) + 2) :=
    fun x hx => HD.litT_le_of_HD hbar (M.HD_to_supNorm hd hC hHD) hx
  have hmajor := HD.abs_le_conv_wt_of_case2 (t := HD.litT M.kernel M.kernel_nonneg M.betaCrit)
    (show 2 < M.d by omega) hbar (HD.litT_nonneg _ _ _) (HD.litT_zero _ _ _) ht x
  rw [abs_of_nonneg (HD.litT_nonneg _ _ _ _)] at hmajor
  exact (M.cutTwoPoint_le_twoPoint r 0 x).trans hmajor

/-- The uncut twofold convolution is bounded by the explicit `(d-4)`-kernel. -/
theorem uncutConvE_le_case2 (M : SourceModelData) (hd : 6 < M.d) {C : ℝ}
    (hC : 1 ≤ C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (u : M.V) :
    (∑' y, M.twoPointE M.betaCrit 0 y * M.twoPointE M.betaCrit 0 (u - y)) ≤
      ENNReal.ofReal (case2TwoConst M C * Wt ((M.d : ℝ) - 4) 0 ‖u‖) := by
  let t := HD.litT M.kernel M.kernel_nonneg M.betaCrit
  let Cbar := C * srcLowerUnit M.S ^ (-((M.d : ℝ) - 2))
  have hbar : 1 ≤ Cbar := one_le_case2Bar M hd hC
  have ht : ∀ x : M.V, x ≠ 0 → t x ≤ Cbar * ‖x‖ ^ (-(M.d : ℝ) + 2) :=
    fun x hx => HD.litT_le_of_HD hbar (M.HD_to_supNorm hd hC hHD) hx
  have hreal := HD.convolution_two_case2 hd hbar (HD.litT_nonneg _ _ _)
    (HD.litT_zero _ _ _) ht u
  have hbound : (∑' y, t y * t (u - y)) ≤
      case2TwoConst M C * Wt ((M.d : ℝ) - 4) 0 ‖u‖ := by
    have h := hreal.2.2
    rw [abs_of_nonneg hreal.2.1] at h
    dsimp only [case2TwoConst, t, Cbar] at h ⊢
    convert h using 1
    ring
  calc
    (∑' y, M.twoPointE M.betaCrit 0 y * M.twoPointE M.betaCrit 0 (u - y)) =
        ∑' y, ENNReal.ofReal (t y) * ENNReal.ofReal (t (u - y)) := by
      apply tsum_congr
      intro y
      rw [twoPointE_zero_eq_ofReal_litT, twoPointE_zero_eq_ofReal_litT]
    _ = ∑' y, ENNReal.ofReal (t y * t (u - y)) := by
      apply tsum_congr
      intro y
      rw [ENNReal.ofReal_mul (HD.litT_nonneg _ _ _ _)]
    _ = ENNReal.ofReal (∑' y, t y * t (u - y)) := by
      symm
      apply ENNReal.ofReal_tsum_of_nonneg
      · intro y
        exact mul_nonneg (HD.litT_nonneg _ _ _ _) (HD.litT_nonneg _ _ _ _)
      · exact hreal.1
    _ ≤ ENNReal.ofReal (case2TwoConst M C * Wt ((M.d : ℝ) - 4) 0 ‖u‖) :=
      ENNReal.ofReal_le_ofReal hbound

/-- Cutoff domination, translation invariance and one equivalence reindexing identify the
inner two-leg sum with the twofold convolution at `z-x`. -/
theorem cutoffInnerE_le_case2 (M : SourceModelData) (hd : 6 < M.d) {C : ℝ}
    (hC : 1 ≤ C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (r : ℝ) (x z : M.V) :
    (∑' y, M.cutTwoPointE r x y * M.cutTwoPointE r y z) ≤
      ENNReal.ofReal (case2TwoConst M C * Wt ((M.d : ℝ) - 4) 0 ‖z - x‖) := by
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
    _ ≤ ENNReal.ofReal (case2TwoConst M C * Wt ((M.d : ℝ) - 4) 0 ‖z - x‖) :=
      uncutConvE_le_case2 M hd hC hHD (z - x)

end PercLib.CriticalLRP.Orchestration.I512

#print axioms PercLib.CriticalLRP.Orchestration.I512.twoPointE_eq_origin
#print axioms PercLib.CriticalLRP.Orchestration.I512.twoPointE_zero_eq_ofReal_litT
#print axioms PercLib.CriticalLRP.Orchestration.I512.cutTwoPoint_le_case2Wt
#print axioms PercLib.CriticalLRP.Orchestration.I512.uncutConvE_le_case2
#print axioms PercLib.CriticalLRP.Orchestration.I512.cutoffInnerE_le_case2


/- Consolidated from the independently checked `Main.lean` continuation. -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false

@[expose] public section

open scoped ENNReal BigOperators

namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv

/-- Pull the outer two-point factor out of the inner sum and apply the literal uncut
convolution bound. -/
theorem weightedTriangleX_le_afterInner (M : SourceModelData) (hd : 6 < M.d) {C : ℝ}
    (hC : 1 ≤ C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (r : ℝ) (z : M.V) :
    weightedTriangleX M r z ≤
      ∑' x : M.V, (ENNReal.ofReal (sqEuclid x) * M.cutTwoPointE r 0 x) *
        ENNReal.ofReal (case2TwoConst M C * Wt ((M.d : ℝ) - 4) 0 ‖z - x‖) := by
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
        ENNReal.ofReal (case2TwoConst M C * Wt ((M.d : ℝ) - 4) 0 ‖z - x‖) := by
      refine ENNReal.tsum_le_tsum fun x => ?_
      exact mul_le_mul le_rfl (cutoffInnerE_le_case2 M hd hC hHD r x z) bot_le bot_le

/-- The near majorant, valid pointwise for every outer vertex. -/
theorem afterInner_le_near (M : SourceModelData) (hd : 6 < M.d) {C : ℝ}
    (hC : 1 ≤ C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (r : ℝ) (z x : M.V) :
    (ENNReal.ofReal (sqEuclid x) * M.cutTwoPointE r 0 x) *
        ENNReal.ofReal (case2TwoConst M C * Wt ((M.d : ℝ) - 4) 0 ‖z - x‖) ≤
      ENNReal.ofReal (case2NearConst M C) *
        ENNReal.ofReal (Wt ((M.d : ℝ) - 4) 0 ‖x‖ * Wt ((M.d : ℝ) - 4) 0 ‖z - x‖) := by
  let τ := M.cutTwoPoint r 0 x
  let K₂ := case2TwoConst M C
  let A := case2ProfileConst M C
  let wx := Wt ((M.d : ℝ) - 4) 0 ‖x‖
  let wu := Wt ((M.d : ℝ) - 4) 0 ‖z - x‖
  have hs : 0 ≤ sqEuclid x := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hτ : 0 ≤ τ := M.cutTwoPoint_nonneg r 0 x
  have hK₂ : 0 ≤ K₂ := case2TwoConst_nonneg M hd hC
  have hA : 0 ≤ A := case2ProfileConst_nonneg M hd hC
  have hwu : 0 ≤ wu := Wt_nonneg (norm_nonneg _)
  have hww : 0 ≤ wx * wu := mul_nonneg (Wt_nonneg (norm_nonneg _)) hwu
  have hbound : τ ≤ A * Wt ((M.d : ℝ) - 2) 0 ‖x‖ := cutTwoPoint_le_case2Wt M hd hC hHD r x
  have hnear : sqEuclid x * τ ≤ (M.d : ℝ) * A * wx := by
    calc
      sqEuclid x * τ ≤ sqEuclid x * (A * Wt ((M.d : ℝ) - 2) 0 ‖x‖) :=
        mul_le_mul_of_nonneg_left hbound hs
      _ ≤ (M.d : ℝ) * A * wx := sqEuclid_mul_le_near x A hA
  have hreal : sqEuclid x * τ * (K₂ * wu) ≤ case2NearConst M C * (wx * wu) := by
    calc
      sqEuclid x * τ * (K₂ * wu) ≤ ((M.d : ℝ) * A * wx) * (K₂ * wu) :=
        mul_le_mul_of_nonneg_right hnear (mul_nonneg hK₂ hwu)
      _ = case2NearConst M C * (wx * wu) := by
        simp only [case2NearConst]
        ring
  have hn : 0 ≤ case2NearConst M C := case2NearConst_nonneg M hd hC
  rw [M.cutTwoPointE_eq_ofReal]
  calc
    (ENNReal.ofReal (sqEuclid x) * ENNReal.ofReal τ) * ENNReal.ofReal (K₂ * wu) =
        ENNReal.ofReal (sqEuclid x * τ * (K₂ * wu)) := by
      rw [ENNReal.ofReal_mul (mul_nonneg hs hτ), ENNReal.ofReal_mul hs]
    _ ≤ ENNReal.ofReal (case2NearConst M C * (wx * wu)) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (case2NearConst M C) * ENNReal.ofReal (wx * wu) :=
      ENNReal.ofReal_mul hn

/-- The far majorant.  The remaining cutoff two-point factor is deliberately retained so that
its sum is the exact cutoff first moment. -/
theorem afterInner_le_far (M : SourceModelData) (hd : 6 < M.d) {C : ℝ}
    (hC : 1 ≤ C) (r q R : ℝ) (z x : M.V) (hq : 0 ≤ q)
    (hR : 0 < R) (hz : ‖z‖ ≤ q * R) (hfar : R < 1 + ‖z - x‖) :
    (ENNReal.ofReal (sqEuclid x) * M.cutTwoPointE r 0 x) *
        ENNReal.ofReal (case2TwoConst M C * Wt ((M.d : ℝ) - 4) 0 ‖z - x‖) ≤
      ENNReal.ofReal (case2FarConst M C q R) * M.cutTwoPointE r 0 x := by
  let τ := M.cutTwoPoint r 0 x
  let K₂ := case2TwoConst M C
  let wu := Wt ((M.d : ℝ) - 4) 0 ‖z - x‖
  have hs : 0 ≤ sqEuclid x := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hτ : 0 ≤ τ := M.cutTwoPoint_nonneg r 0 x
  have hK₂ : 0 ≤ K₂ := case2TwoConst_nonneg M hd hC
  have hwu : 0 ≤ wu := Wt_nonneg (norm_nonneg _)
  have hfarReal : sqEuclid x * (K₂ * wu) ≤
      (M.d : ℝ) * K₂ * (1 + q) ^ 2 * R ^ ((6 : ℝ) - M.d) :=
    sqEuclid_mul_wt_le_far x z q R K₂ (show 6 ≤ M.d by omega) hK₂ hq hR hz hfar
  have hreal : sqEuclid x * τ * (K₂ * wu) ≤ case2FarConst M C q R * τ := by
    calc
      sqEuclid x * τ * (K₂ * wu) = τ * (sqEuclid x * (K₂ * wu)) := by ring
      _ ≤ τ * ((M.d : ℝ) * K₂ * (1 + q) ^ 2 * R ^ ((6 : ℝ) - M.d)) :=
        mul_le_mul_of_nonneg_left hfarReal hτ
      _ = case2FarConst M C q R * τ := by
        simp only [case2FarConst, K₂]
        ring
  have hfc : 0 ≤ case2FarConst M C q R := by
    unfold case2FarConst
    positivity
  rw [M.cutTwoPointE_eq_ofReal]
  calc
    (ENNReal.ofReal (sqEuclid x) * ENNReal.ofReal τ) * ENNReal.ofReal (K₂ * wu) =
        ENNReal.ofReal (sqEuclid x * τ * (K₂ * wu)) := by
      rw [ENNReal.ofReal_mul (mul_nonneg hs hτ), ENNReal.ofReal_mul hs]
    _ ≤ ENNReal.ofReal (case2FarConst M C q R * τ) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (case2FarConst M C q R) * ENNReal.ofReal τ :=
      ENNReal.ofReal_mul hfc

/-- **Case 2 near/far estimate for Lemma I.5.12.**  The first term is the explicit near
`(d-4)`-kernel sum; the second is the exact cutoff first moment multiplied by the far factor
`(1+q)^2 R^(6-d)`.  No finiteness of that first moment is assumed. -/
theorem weightedTriangleX_le_case2Near_add_far (M : SourceModelData) (hd : 6 < M.d) {C : ℝ}
    (hC : 1 ≤ C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (r q R : ℝ) (z : M.V) (hq : 0 ≤ q) (hR : 0 < R) (hz : ‖z‖ ≤ q * R) :
    weightedTriangleX M r z ≤
      ENNReal.ofReal (case2NearConst M C) * case2Near M z R +
        ENNReal.ofReal (case2FarConst M C q R) * M.cutMoment 1 r := by
  calc
    weightedTriangleX M r z ≤
        ∑' x : M.V, (ENNReal.ofReal (sqEuclid x) * M.cutTwoPointE r 0 x) *
          ENNReal.ofReal (case2TwoConst M C * Wt ((M.d : ℝ) - 4) 0 ‖z - x‖) :=
      weightedTriangleX_le_afterInner M hd hC hHD r z
    _ ≤ ∑' x : M.V, if 1 + ‖z - x‖ ≤ R then
        ENNReal.ofReal (case2NearConst M C) *
          ENNReal.ofReal (Wt ((M.d : ℝ) - 4) 0 ‖x‖ * Wt ((M.d : ℝ) - 4) 0 ‖z - x‖)
        else ENNReal.ofReal (case2FarConst M C q R) * M.cutTwoPointE r 0 x := by
      refine ENNReal.tsum_le_tsum fun x => ?_
      by_cases hx : 1 + ‖z - x‖ ≤ R
      · simpa only [hx, ite_true] using afterInner_le_near M hd hC hHD r z x
      · have hxfar : R < 1 + ‖z - x‖ := lt_of_not_ge hx
        simpa only [hx, hxfar, ite_false] using
          afterInner_le_far M hd hC r q R z x hq hR hz hxfar
    _ = ∑' x : M.V, ((if 1 + ‖z - x‖ ≤ R then
          ENNReal.ofReal (case2NearConst M C) *
            ENNReal.ofReal (Wt ((M.d : ℝ) - 4) 0 ‖x‖ * Wt ((M.d : ℝ) - 4) 0 ‖z - x‖)
          else 0) +
        (if R < 1 + ‖z - x‖ then
          ENNReal.ofReal (case2FarConst M C q R) * M.cutTwoPointE r 0 x else 0)) := by
      apply tsum_congr
      intro x
      by_cases hx : 1 + ‖z - x‖ ≤ R
      · have hxfar : ¬ R < 1 + ‖z - x‖ := not_lt_of_ge hx
        simp [hx, hxfar]
      · have hxfar : R < 1 + ‖z - x‖ := lt_of_not_ge hx
        simp [hx, hxfar]
    _ = (∑' x : M.V, if 1 + ‖z - x‖ ≤ R then
          ENNReal.ofReal (case2NearConst M C) *
            ENNReal.ofReal (Wt ((M.d : ℝ) - 4) 0 ‖x‖ * Wt ((M.d : ℝ) - 4) 0 ‖z - x‖)
          else 0) +
        (∑' x : M.V, if R < 1 + ‖z - x‖ then
          ENNReal.ofReal (case2FarConst M C q R) * M.cutTwoPointE r 0 x else 0) :=
      ENNReal.tsum_add
    _ = ENNReal.ofReal (case2NearConst M C) * case2Near M z R +
        ENNReal.ofReal (case2FarConst M C q R) *
          (∑' x : M.V, if R < 1 + ‖z - x‖ then M.cutTwoPointE r 0 x else 0) := by
      congr 1
      · rw [case2Near, ← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro x
        by_cases hx : 1 + ‖z - x‖ ≤ R <;> simp [hx]
      · rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro x
        by_cases hx : R < 1 + ‖z - x‖ <;> simp [hx]
    _ ≤ ENNReal.ofReal (case2NearConst M C) * case2Near M z R +
        ENNReal.ofReal (case2FarConst M C q R) * (∑' x : M.V, M.cutTwoPointE r 0 x) := by
      apply add_le_add_right
      apply mul_le_mul le_rfl _ bot_le bot_le
      refine ENNReal.tsum_le_tsum fun x => ?_
      by_cases hx : R < 1 + ‖z - x‖ <;> simp [hx]
    _ = ENNReal.ofReal (case2NearConst M C) * case2Near M z R +
        ENNReal.ofReal (case2FarConst M C q R) * M.cutMoment 1 r := by
      rw [M.tsum_cutTwoPointE_eq_cutMoment]

/-- **Source-radius form of the Case 2 near/far estimate.**  These are the paper's actual
side conditions `r ≥ 2`, `z ∈ B_r` and `R ≥ 2r`.  The source/supremum norm comparison is paid
only in the far constant; the cutoff law and first moment are unchanged. -/
theorem weightedTriangleX_le_case2Near_add_far_sourceBall (M : SourceModelData)
    (hd : 6 < M.d) {C : ℝ} (hC : 1 ≤ C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (r R : ℝ) (z : M.V) (hr : 2 ≤ r) (hR : 2 * r ≤ R) (hz : z ∈ M.ball r) :
    weightedTriangleX M r z ≤
      ENNReal.ofReal (case2NearConst M C) * case2Near M z R +
        ENNReal.ofReal (case2FarConst M C (1 / (2 * srcLowerUnit M.S)) R) *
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
  exact weightedTriangleX_le_case2Near_add_far M hd hC hHD r
    (1 / (2 * srcLowerUnit M.S)) R z hq hR0 hzq

end PercLib.CriticalLRP.Orchestration.I512

#print axioms PercLib.CriticalLRP.Orchestration.I512.weightedTriangleX_le_afterInner
#print axioms PercLib.CriticalLRP.Orchestration.I512.afterInner_le_near
#print axioms PercLib.CriticalLRP.Orchestration.I512.afterInner_le_far
#print axioms PercLib.CriticalLRP.Orchestration.I512.weightedTriangleX_le_case2Near_add_far
#print axioms PercLib.CriticalLRP.Orchestration.I512.weightedTriangleX_le_case2Near_add_far_sourceBall
