/-
Ultramath swarm `smx3wh6u3`, member `m6`, direction `d2`.

Source: T. Hutchcroft, *Critical long-range percolation I: High effective
dimension*, arXiv:2508.18807v1, PDF p. 64, proof of Lemma I.5.11.

The uncut critical two-point upper bounds in Cases 2 and 3 dominate the cutoff
two-point function. Combined with the already-proved lattice ball-shell
estimates, this file bounds the actual squared-Euclidean near mass. The norm
comparison constants are retained explicitly. No first-moment lower bound,
radius selection, or full statement of Lemma I.5.11 is assumed.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.NearFar
public import PercLib.CriticalLRP.Analysis.Case3Hydro

/-! # HD+ near-mass estimates for Lemma I.5.11 -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PercLib.CriticalLRP.Orchestration.I511

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.Orchestration.M2
open M5

/-- A squared-Euclidean near ball contained in a source-norm ball has its
cutoff two-point mass bounded by the uncut critical mass of that source ball.
The cutoff law and the infinite-volume uncut law are both used literally. -/
theorem radialNear_le_ofReal_sum_tau_of_subset (M : SourceModelData) (r R s : ℝ)
    (hsub : ∀ y : M.V, dot (toVec y) (toVec y) ≤ R ^ 2 → y ∈ M.ball (2 * s)) :
    (∑' y : M.V, if dot (toVec y) (toVec y) ≤ R ^ 2 then
      cutTwoPointE M r y else 0) ≤
      ENNReal.ofReal (∑ y ∈ (M.finite_ball (2 * s)).toFinset, M.tau y) := by
  classical
  calc
    (∑' y : M.V, if dot (toVec y) (toVec y) ≤ R ^ 2 then
        cutTwoPointE M r y else 0)
        ≤ ∑' y : M.V, if y ∈ M.ball (2 * s) then
            ENNReal.ofReal (M.tau y) else 0 := by
      refine ENNReal.tsum_le_tsum fun y => ?_
      by_cases hy : dot (toVec y) (toVec y) ≤ R ^ 2
      · have hyb : y ∈ M.ball (2 * s) := hsub y hy
        simp only [hy, hyb, ite_true]
        rw [cutTwoPointE_eq_production, M.cutTwoPointE_eq_ofReal,
          ENNReal.ofReal_le_ofReal_iff (M.tau_nonneg y)]
        have h := M.cutTwoPoint_le_twoPoint r 0 y
        rwa [← M.tau_eq_twoPoint y] at h
      · simp [hy]
    _ = ∑ y ∈ (M.finite_ball (2 * s)).toFinset, ENNReal.ofReal (M.tau y) := by
      rw [tsum_eq_sum (s := (M.finite_ball (2 * s)).toFinset) (by
        intro y hy
        have hyb : y ∉ M.ball (2 * s) := by
          intro hmem
          exact hy ((M.finite_ball (2 * s)).mem_toFinset.mpr hmem)
        simp [hyb])]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hyb : y ∈ M.ball (2 * s) :=
        (M.finite_ball (2 * s)).mem_toFinset.mp hy
      simp [hyb]
    _ = ENNReal.ofReal (∑ y ∈ (M.finite_ball (2 * s)).toFinset, M.tau y) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => M.tau_nonneg y)]

/-! ## The Euclidean/source-norm comparison -/

/-- The squared-Euclidean ball of radius `R` is contained in the source-norm
ball of radius `2 * srcUpperConst S * R`. The factor `2` is deliberate slack;
the exact comparison is `ρ(v) ≤ srcUpperConst S * R`. -/
theorem euclideanBall_subset_scaled_sourceBall (M : SourceModelData) {R : ℝ}
    (hR : 0 ≤ R) (y : M.V) (hy : dot (toVec y) (toVec y) ≤ R ^ 2) :
    y ∈ M.ball (2 * (CriticalLRPConv.srcUpperConst M.S * R)) := by
  have hnorm : ‖toVec y‖ ≤ R := by
    rw [pi_norm_le_iff_of_nonneg hR]
    intro i
    rw [Real.norm_eq_abs]
    apply abs_le_of_sq_le_sq _ hR
    calc
      (toVec y i) ^ 2 ≤ ∑ j : Fin M.d, (toVec y j) ^ 2 := by
        exact Finset.single_le_sum (fun j _ => sq_nonneg (toVec y j)) (Finset.mem_univ i)
      _ = dot (toVec y) (toVec y) := by simp [dot, pow_two]
      _ ≤ R ^ 2 := hy
  change M.S.ρ (toVec y) ≤ 2 * (CriticalLRPConv.srcUpperConst M.S * R)
  calc
    M.S.ρ (toVec y) ≤ CriticalLRPConv.srcUpperConst M.S * ‖toVec y‖ :=
      CriticalLRPConv.srcNorm_le_upper M.S (toVec y)
    _ ≤ CriticalLRPConv.srcUpperConst M.S * R :=
      mul_le_mul_of_nonneg_left hnorm (CriticalLRPConv.srcUpperConst_pos M.S).le
    _ ≤ 2 * (CriticalLRPConv.srcUpperConst M.S * R) := by
      have hnonneg : 0 ≤ CriticalLRPConv.srcUpperConst M.S * R :=
        mul_nonneg (CriticalLRPConv.srcUpperConst_pos M.S).le hR
      linarith

/-- The near mass bounded by an uncut source-ball sum, with the explicit
Euclidean/source-norm comparison filled in. -/
theorem radialNear_le_ofReal_sum_tau_scaled (M : SourceModelData) (r R : ℝ)
    (hR : 0 ≤ R) :
    (∑' y : M.V, if dot (toVec y) (toVec y) ≤ R ^ 2 then
      cutTwoPointE M r y else 0) ≤
      ENNReal.ofReal (∑ y ∈
        (M.finite_ball (2 * (CriticalLRPConv.srcUpperConst M.S * R))).toFinset,
        M.tau y) :=
  radialNear_le_ofReal_sum_tau_of_subset M r R
    (CriticalLRPConv.srcUpperConst M.S * R)
    (euclideanBall_subset_scaled_sourceBall M hR)

/-! ## Case 2: the log-free HD+ estimate -/

/-- **Actual cutoff near-mass estimate in Case 2 of (HD+).** The constant `K`
is the one supplied by the lattice shell estimate and is independent of both
the cutoff `r` and the Euclidean near radius `R`. -/
theorem exists_radialNear_le_ofReal_case2 (M : SourceModelData) (hd : 6 < M.d)
    (C : ℝ) (hC : 0 < C)
    (hb : ∀ x y : M.V, x ≠ y → M.twoPoint M.betaCrit x y
      ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2)) :
    ∃ K : ℝ, 0 < K ∧ ∀ r R : ℝ, 0 ≤ R →
      2 ≤ CriticalLRPConv.srcUpperConst M.S * R →
      (∑' y : M.V, if dot (toVec y) (toVec y) ≤ R ^ 2 then
        cutTwoPointE M r y else 0) ≤
        ENNReal.ofReal (K * (CriticalLRPConv.srcUpperConst M.S * R) ^ 2) := by
  obtain ⟨K, hK, hsum⟩ := M5.sum_tau_ball_le_of_case2 M hd C hC hb
  refine ⟨K, hK, fun r R hR hs => ?_⟩
  exact (radialNear_le_ofReal_sum_tau_scaled M r R hR).trans
    (ENNReal.ofReal_le_ofReal (hsum (CriticalLRPConv.srcUpperConst M.S * R) hs))

/-! ## Case 3: the logarithmic HD+ estimate -/

/-- **Actual cutoff near-mass estimate in Case 3 of (HD+).** The logarithm is
evaluated at the compared source-norm radius `srcUpperConst S * R`, not silently
replaced by `log R`; the remaining elementary logarithmic comparison is kept
separate from the percolation estimate. -/
theorem exists_radialNear_le_ofReal_case3 (M : SourceModelData)
    (h : M.Case3HD) :
    ∃ K : ℝ, 0 < K ∧ ∀ r R : ℝ, 0 ≤ R →
      2 ≤ CriticalLRPConv.srcUpperConst M.S * R →
      (∑' y : M.V, if dot (toVec y) (toVec y) ≤ R ^ 2 then
        cutTwoPointE M r y else 0) ≤
        ENNReal.ofReal (K * (CriticalLRPConv.srcUpperConst M.S * R) ^ 2 *
          (Real.log (CriticalLRPConv.srcUpperConst M.S * R))⁻¹) := by
  obtain ⟨K, hK, hsum⟩ := M5.sum_tau_ball_le_of_case3 M h
  refine ⟨K, hK, fun r R hR hs => ?_⟩
  exact (radialNear_le_ofReal_sum_tau_scaled M r R hR).trans
    (ENNReal.ofReal_le_ofReal (hsum (CriticalLRPConv.srcUpperConst M.S * R) hs))

/-- The Case-3 bound in the source's `R^2 / log R` normalization. The
additional `1 < R` premise makes `log R` positive; the norm-comparison constant
is absorbed only after the logarithms have been compared. -/
theorem exists_radialNear_le_ofReal_logRadius_case3 (M : SourceModelData)
    (h : M.Case3HD) :
    ∃ K : ℝ, 0 < K ∧ ∀ r R : ℝ, 1 < R →
      2 ≤ CriticalLRPConv.srcUpperConst M.S * R →
      (∑' y : M.V, if dot (toVec y) (toVec y) ≤ R ^ 2 then
        cutTwoPointE M r y else 0) ≤
        ENNReal.ofReal (K * R ^ 2 * (Real.log R)⁻¹) := by
  obtain ⟨K, hK, hnear⟩ := exists_radialNear_le_ofReal_case3 M h
  let U : ℝ := CriticalLRPConv.srcUpperConst M.S
  have hU0 : 0 < U := CriticalLRPConv.srcUpperConst_pos M.S
  have hU1 : 1 ≤ U := CriticalLRPConv.one_le_srcUpperConst M.S
  refine ⟨K * U ^ 2, by positivity, fun r R hR hs => ?_⟩
  have hR0 : 0 ≤ R := by linarith
  have hRpos : 0 < R := by linarith
  have hlogR : 0 < Real.log R := Real.log_pos hR
  have hRU : R ≤ U * R := by
    have : 0 ≤ (U - 1) * R := mul_nonneg (by linarith) hR0
    dsimp [U] at *
    nlinarith
  have hlog : Real.log R ≤ Real.log (U * R) := Real.log_le_log hRpos hRU
  have hinv : (Real.log (U * R))⁻¹ ≤ (Real.log R)⁻¹ := inv_anti₀ hlogR hlog
  refine (hnear r R hR0 (by simpa [U] using hs)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  change K * (U * R) ^ 2 * (Real.log (U * R))⁻¹ ≤
    K * U ^ 2 * R ^ 2 * (Real.log R)⁻¹
  calc
    K * (U * R) ^ 2 * (Real.log (U * R))⁻¹ =
        (K * U ^ 2 * R ^ 2) * (Real.log (U * R))⁻¹ := by ring
    _ ≤ (K * U ^ 2 * R ^ 2) * (Real.log R)⁻¹ := by
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = K * U ^ 2 * R ^ 2 * (Real.log R)⁻¹ := by ring

end PercLib.CriticalLRP.Orchestration.I511

#print axioms PercLib.CriticalLRP.Orchestration.I511.radialNear_le_ofReal_sum_tau_of_subset
#print axioms PercLib.CriticalLRP.Orchestration.I511.euclideanBall_subset_scaled_sourceBall
#print axioms PercLib.CriticalLRP.Orchestration.I511.radialNear_le_ofReal_sum_tau_scaled
#print axioms PercLib.CriticalLRP.Orchestration.I511.exists_radialNear_le_ofReal_case2
#print axioms PercLib.CriticalLRP.Orchestration.I511.exists_radialNear_le_ofReal_case3
#print axioms PercLib.CriticalLRP.Orchestration.I511.exists_radialNear_le_ofReal_logRadius_case3
