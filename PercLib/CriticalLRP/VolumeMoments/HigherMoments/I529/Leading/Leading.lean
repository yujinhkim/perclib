/-
Reviewed conditional normalized leading assembly from smx9ymoo4/m2.
Restored/mixed-cluster and common moment inputs remain explicit.
-/

/-
Actual restored/Riemann leading-error assembly for signed monomial splittings.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I529.Leading.Derivative

/-! # Riemann replacement after the exact restored residual -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology Asymptotics

namespace PercLib.CriticalLRP.I529

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I527
open PercLib.CriticalLRP.I528
open PercLib.CriticalLRP.Orchestration
open LongRangePercolation.LatticeBallRiemann

attribute [local instance] Classical.propDecidable

/-- Algebraic/analytic heart of the signed Riemann correction.  The absolute
bound on `L` is essential: `J = 0` does not make the lower-order lattice-ball
discrepancy disappear. -/
theorem abs_residual_add_ball_sub_scaled_le {d : ℕ} {α r R E B L J A H η C : ℝ}
    (c : ℕ) (hr : 0 < r)
    (hE : |E| ≤ η * r ^ ((d : ℝ) + α) * H)
    (hL : |r ^ (c : ℝ) * L| ≤ C * H)
    (hR : R = E + B * L)
    (hJ : A = L * J) :
    |R - r ^ (((d + c : ℕ) : ℝ)) * A| ≤
      (η + C * |B / r ^ (((d + c : ℕ) : ℝ)) - J| * r ^ (-α)) *
        r ^ ((d : ℝ) + α) * H := by
  let z : ℝ := B / r ^ (((d + c : ℕ) : ℝ)) - J
  have hpow : r ^ (((d + c : ℕ) : ℝ)) = r ^ (d : ℝ) * r ^ (c : ℝ) := by
    rw [Nat.cast_add, Real.rpow_add hr]
  have hscale : r ^ (-α) * r ^ ((d : ℝ) + α) = r ^ (d : ℝ) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have hden : r ^ (((d + c : ℕ) : ℝ)) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hr _)
  have hz : (B - r ^ (((d + c : ℕ) : ℝ)) * J) * L = z * (r ^ (((d + c : ℕ) : ℝ)) * L) := by
    dsimp [z]
    field_simp
  have hdecomp : R - r ^ (((d + c : ℕ) : ℝ)) * A =
      E + z * (r ^ (((d + c : ℕ) : ℝ)) * L) := by
    rw [hR, hJ]
    calc
      E + B * L - r ^ (((d + c : ℕ) : ℝ)) * (L * J) =
          E + (B - r ^ (((d + c : ℕ) : ℝ)) * J) * L := by ring
      _ = _ := by rw [hz]
  have hsecond : |z * (r ^ (((d + c : ℕ) : ℝ)) * L)| ≤
      |z| * r ^ (d : ℝ) * (C * H) := by
    calc
      |z * (r ^ (((d + c : ℕ) : ℝ)) * L)| =
          |z| * r ^ (((d + c : ℕ) : ℝ)) * |L| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr.le _)]
        ring
      _ = |z| * r ^ (d : ℝ) * |r ^ (c : ℝ) * L| := by
        rw [hpow, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr.le _)]
        ring
      _ ≤ |z| * r ^ (d : ℝ) * (C * H) := by
        exact mul_le_mul_of_nonneg_left hL (by positivity)
  rw [hdecomp]
  calc
    |E + z * (r ^ (((d + c : ℕ) : ℝ)) * L)| ≤
        |E| + |z * (r ^ (((d + c : ℕ) : ℝ)) * L)| := abs_add_le _ _
    _ ≤ η * r ^ ((d : ℝ) + α) * H + |z| * r ^ (d : ℝ) * (C * H) :=
      add_le_add hE hsecond
    _ = (η + C * |z| * r ^ (-α)) * r ^ ((d : ℝ) + α) * H := by
      calc
        _ = η * r ^ ((d : ℝ) + α) * H +
            C * |z| * (r ^ (-α) * r ^ ((d : ℝ) + α)) * H := by
          rw [hscale]
          ring
        _ = _ := by ring

/-- The normalized arbitrary-source bridge discrepancy for one splitting tends
to zero, including odd signed degree and zero limiting integral. -/
theorem tendsto_sourceBridgeBallSum_div_rpow_sub_integral (M : SourceModelData)
    {n : ℕ} (I : Finset (Fin n)) (S : (i : I) → Fin 3 → Multiset (Fin M.d → ℝ)) :
    Tendsto (fun r : ℝ => sourceBridgeBallSum M r I S /
      r ^ (((M.d + thirdDegree S : ℕ) : ℝ)) - splittingUnitBallIntegral M I S)
      atTop (𝓝 0) := by
  have h := (tendsto_sourceBridgeBallProduct_div_pow M S).sub_const
    (∫ z in M.S.toLatticeBallRiemann.normBall 1,
      ∏ i : I, realMonomialEval (S i 2) z)
  simpa only [sourceBridgeBallSum, splittingUnitBallIntegral, Real.rpow_natCast,
    sub_self] using h

/-- **Exact per-splitting `hR` predecessor at the accepted corrected scale.**
The first input bounds only the actual restored/decoupling residual.  The
Riemann part is proved, not assumed. -/
theorem abs_splittingContribution_sub_scaledLeading_le
    (M : SourceModelData) {n : ℕ} (P : Fin n → SourceMonomial M.d)
    (i : SplittingIndex M.d n) {r H η C : ℝ}
    (hr : 0 < r)
    (hE : |restoredSplitResidual M r P i.1 i.2| ≤ η * r ^ ((M.d : ℝ) + M.α) * H)
    (hL : |r ^ (splittingThirdDegree i : ℝ) * twoClusterFactor M r P i.1 i.2| ≤
      C * H) :
    |splittingContribution M r P i - r ^ (((M.d + splittingThirdDegree i : ℕ) : ℝ)) *
        splittingLeading M r P i| ≤
      (η + C * |sourceBridgeBallSum M r i.1 i.2 /
        r ^ (((M.d + splittingThirdDegree i : ℕ) : ℝ)) -
          splittingUnitBallIntegral M i.1 i.2| * r ^ (-M.α)) *
        r ^ ((M.d : ℝ) + M.α) * H := by
  apply abs_residual_add_ball_sub_scaled_le (c := splittingThirdDegree i)
    hr hE hL
  · exact splittingContribution_eq_residual_add_ball_mul_factor M r P i.1 i.2
  · exact leadingSplitProduct_eq_factor_mul_integral M r P i.1 i.2

end PercLib.CriticalLRP.I529

#print axioms PercLib.CriticalLRP.I529.abs_residual_add_ball_sub_scaled_le
#print axioms PercLib.CriticalLRP.I529.tendsto_sourceBridgeBallSum_div_rpow_sub_integral
#print axioms PercLib.CriticalLRP.I529.abs_splittingContribution_sub_scaledLeading_le
