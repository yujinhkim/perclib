/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Hutchcroft, *Critical long-range percolation I: High effective dimension*,
arXiv:2508.18807v1, Theorem I.2.13 (p. 27) in the log-free HD regime.
-/
module

public import PercLib.CriticalLRP.Tightness.I215

/-!
# The spatial two-point bound in the log-free HD regime

The source's Theorem I.2.13 asserts, at the uncut critical law,
`∑_{x ∈ B_r} P_{β_c}(0 ↔ x) ≼ r^α` uniformly for every `r ≥ 1`.
We prove this conclusion when `d > 6`, `2 ≤ α`, and the pointwise upper bound
from Case 2 of (HD) holds.  The latter is an explicit hypothesis, not a new proof
of the lace-expansion input.

For `r ≥ 2`, production's genuine lattice-shell estimate
`M5.sum_tau_ball_le_of_case2` bounds the sum over the larger ball `B_{2r}` by
`K r^2`; monotonicity in the ball and `2 ≤ α` give the claim.  For `1 ≤ r ≤ 2`,
the probability bound `τ ≤ 1` and `B_r ⊆ B_2` give the uniform finite constant
`|B_2|`.  The proof uses the actual source-norm balls and uncut critical law.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I213Case2

open PercLib.CriticalLRP Orchestration

/-- **Theorem I.2.13 in the log-free HD regime with `2 ≤ α`.**
The only two-point input is the displayed Case-2 (HD) bound `hb`; no spatial
average or finite-volume estimate is assumed. -/
theorem spatialTwoPointAverage_of_caseTwo (M : SourceModelData)
    (hd : 6 < M.d) (hα : 2 ≤ M.α) (C : ℝ) (hC : 0 < C)
    (hb : ∀ x y : M.V, x ≠ y → M.twoPoint M.betaCrit x y
      ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2)) :
    M2I215.SpatialTwoPointAverage M := by
  classical
  obtain ⟨K, hK, hsum⟩ := M5.sum_tau_ball_le_of_case2 M hd C hC hb
  set N : ℝ := ((M.ball 2).ncard : ℝ) with hNdef
  have hN : 0 ≤ N := by rw [hNdef]; positivity
  have hcard (s : ℝ) :
      ∑ x ∈ (M.finite_ball s).toFinset, M.tau x ≤ ((M.ball s).ncard : ℝ) := by
    have h₁ : ∑ _x ∈ (M.finite_ball s).toFinset, (1 : ℝ) =
        ((M.ball s).ncard : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (Set.ncard_eq_toFinset_card (M.ball s) (M.finite_ball s)).symm
    rw [← h₁]
    exact Finset.sum_le_sum fun x _ => M2I215.tau_le_one M x
  refine ⟨K + N, by positivity, fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have hrpow : 0 ≤ r ^ M.α := Real.rpow_nonneg hr0.le _
  by_cases hr2 : 2 ≤ r
  · have hsub : (M.finite_ball r).toFinset ⊆ (M.finite_ball (2 * r)).toFinset := by
      intro x hx
      rw [Set.Finite.mem_toFinset] at hx ⊢
      change M.S.ρ (toVec x) ≤ r at hx
      change M.S.ρ (toVec x) ≤ 2 * r
      exact hx.trans (by linarith)
    calc
      ∑ x ∈ (M.finite_ball r).toFinset, M.tau x
          ≤ ∑ x ∈ (M.finite_ball (2 * r)).toFinset, M.tau x := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro x _ _
            exact M.tau_nonneg x
      _ ≤ K * r ^ (2 : ℝ) := by
            simpa only [Real.rpow_two] using hsum r hr2
      _ ≤ K * r ^ M.α :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr hα) hK.le
      _ ≤ (K + N) * r ^ M.α :=
            mul_le_mul_of_nonneg_right (by linarith) hrpow
  · have hrle : r ≤ 2 := le_of_not_ge hr2
    have hsub : (M.finite_ball r).toFinset ⊆ (M.finite_ball 2).toFinset := by
      intro x hx
      rw [Set.Finite.mem_toFinset] at hx ⊢
      change M.S.ρ (toVec x) ≤ r at hx
      change M.S.ρ (toVec x) ≤ 2
      exact hx.trans hrle
    have hone : 1 ≤ r ^ M.α := Real.one_le_rpow hr M.hα.le
    calc
      ∑ x ∈ (M.finite_ball r).toFinset, M.tau x
          ≤ ∑ x ∈ (M.finite_ball 2).toFinset, M.tau x := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro x _ _
            exact M.tau_nonneg x
      _ ≤ N := by simpa only [hNdef] using hcard 2
      _ ≤ N * r ^ M.α := by nlinarith
      _ ≤ (K + N) * r ^ M.α :=
            mul_le_mul_of_nonneg_right (by linarith) hrpow

end PercLib.CriticalLRP.I213Case2

set_option linter.hashCommand false
#print axioms PercLib.CriticalLRP.I213Case2.spatialTwoPointAverage_of_caseTwo
