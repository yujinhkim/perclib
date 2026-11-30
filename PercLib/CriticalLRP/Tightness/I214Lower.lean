/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Hutchcroft, *Critical long-range percolation I: High effective dimension*,
arXiv:2508.18807v1, p. 27: the lower spatial consequence of Theorem I.2.14.
-/
module

public import PercLib.CriticalLRP.Tightness.I215

/-!
# A finite-ball lower bound from the lower half of Theorem I.2.14

Theorem I.2.14 itself is an external theorem and is not proved here. Its lower
half says that, when `α < 1`, there is `c > 0` such that
`c ‖x‖^(-d+α) ≤ P_{β_c}(0 ↔ x)` for every nonzero lattice point `x`.
We prove the resulting uniform lower bound on the *actual finite source-ball
sum* of the uncut critical two-point function:

`A r^α ≤ ∑_{x ∈ B_r} P_{β_c}(0 ↔ x)`, for some `A > 0` and every `r ≥ 1`.

At large radii the constant is explicit: `A = c / 2^(d+1)`. The proof uses the
unit-volume lattice-ball cardinality lower bound and excludes the origin before
applying the off-diagonal two-point estimate. At small radii the diagonal term
`P_{β_c}(0 ↔ 0) = 1` gives a uniform positive lower bound. No finite-window
law is substituted for the source's uncut critical law.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I214

open PercLib.CriticalLRP Orchestration

noncomputable section

/-- The explicit large-radius finite-ball lower bound obtained from the lower
half of Theorem I.2.14. Here `C` is the unit-cube norm bound used by the
unit-volume lattice-ball cardinality sandwich. -/
theorem sum_tau_lower_large (M : SourceModelData) {c C r : ℝ}
    (hc : 0 < c)
    (hC : ∀ y : Fin M.d → ℝ, (∀ j, 0 ≤ y j ∧ y j < 1) → M.S.ρ y ≤ C)
    (hC0 : 0 ≤ C) (hαd : M.α < (M.d : ℝ))
    (hlow : ∀ x : M.V, x ≠ 0 →
      c * (M.S.dist 0 x) ^ (-(M.d : ℝ) + M.α) ≤ M.twoPoint M.betaCrit 0 x)
    (hr : max (2 * C) 4 ≤ r) :
    c / 2 ^ (M.d + 1) * r ^ M.α ≤
      ∑ x ∈ (M.finite_ball r).toFinset, M.tau x := by
  classical
  have hr4 : 4 ≤ r := le_trans (le_max_right _ _) hr
  have hr2C : 2 * C ≤ r := le_trans (le_max_left _ _) hr
  have hr0 : 0 < r := by linarith
  have hBfin : (M.ball r).Finite := M.finite_ball r
  set B : Finset M.V := hBfin.toFinset with hB
  set s : Finset M.V := B.erase 0 with hs
  have h0mem : (0 : M.V) ∈ B := by
    rw [hB, Set.Finite.mem_toFinset]
    change M.S.ρ (toVec (0 : M.V)) ≤ r
    have hz : toVec (0 : M.V) = 0 := by funext i; simp [Orchestration.toVec]
    rw [hz, M.S.ρ_zero]
    exact hr0.le
  have hcardeq : (s.card : ℝ) = ((M.ball r).ncard : ℝ) - 1 := by
    have h1 : s.card = B.card - 1 := by
      rw [hs]
      exact Finset.card_erase_of_mem h0mem
    have h2 : (B.card : ℝ) = ((M.ball r).ncard : ℝ) := by
      rw [hB, ← Set.ncard_eq_toFinset_card (M.ball r) hBfin]
    have h3 : (1 : ℕ) ≤ B.card := Finset.card_pos.mpr ⟨0, h0mem⟩
    rw [h1, Nat.cast_sub h3, h2]
    norm_num
  have hcard : (r / 2) ^ M.d / 2 ≤ (s.card : ℝ) := by
    have hge := BallAverage.ball_ncard_ge M hC hC0 (r := r) (by linarith : C < r)
    have h1 : r / 2 ≤ r - C := by linarith
    have h2 : (r / 2) ^ M.d ≤ (r - C) ^ M.d := by
      exact pow_le_pow_left₀ (by linarith) h1 M.d
    have h3 : (2 : ℝ) ≤ (r / 2) ^ M.d := by
      have h2le : (2 : ℝ) ≤ r / 2 := by linarith
      calc (2 : ℝ) ≤ r / 2 := h2le
        _ = (r / 2) ^ 1 := (pow_one _).symm
        _ ≤ (r / 2) ^ M.d := pow_le_pow_right₀ (by linarith) M.hd
    rw [hcardeq]
    linarith
  have hexp : (-(M.d : ℝ) + M.α) ≤ 0 := by linarith
  have hterm : ∀ x ∈ s, c * r ^ (-(M.d : ℝ) + M.α) ≤ M.tau x := by
    intro x hx
    have hxB : x ∈ B := Finset.mem_of_mem_erase hx
    have hxmem : x ∈ M.ball r := by
      rw [hB] at hxB
      exact (M.finite_ball r).mem_toFinset.mp hxB
    have hxne : x ≠ 0 := by
      rw [hs] at hx
      exact Finset.ne_of_mem_erase hx
    have hdist : M.S.dist 0 x = M.S.ρ (toVec x) := by
      rw [Orchestration.SourceNormData.dist]
      have hsub : toVec ((0 : M.V) - x) = -(toVec x) := by
        rw [Orchestration.toVec_sub]
        have hz : toVec (0 : M.V) = 0 := by funext i; simp [Orchestration.toVec]
        rw [hz, zero_sub]
      rw [hsub, M.S.ρ_neg]
    have hle : M.S.dist 0 x ≤ r := by
      rw [hdist]
      exact hxmem
    have hpos : 0 < M.S.dist 0 x :=
      Orchestration.SourceNormData.dist_pos M.S (x := (0 : M.V)) (y := x) (Ne.symm hxne)
    have hrpow : r ^ (-(M.d : ℝ) + M.α) ≤
        (M.S.dist 0 x) ^ (-(M.d : ℝ) + M.α) :=
      Real.rpow_le_rpow_of_nonpos hpos hle hexp
    rw [M.tau_eq_twoPoint]
    exact (mul_le_mul_of_nonneg_left hrpow hc.le).trans (hlow x hxne)
  have hsum1 : ∑ x ∈ s, c * r ^ (-(M.d : ℝ) + M.α) ≤ ∑ x ∈ s, M.tau x :=
    Finset.sum_le_sum hterm
  have hsum2 : ∑ x ∈ s, M.tau x ≤ ∑ x ∈ B, M.tau x := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · rw [hs]
      exact Finset.erase_subset _ _
    · intro i _ _
      exact M.tau_nonneg i
  have harith : c / 2 ^ (M.d + 1) * r ^ M.α =
      c * r ^ (-(M.d : ℝ) + M.α) * (r / 2) ^ M.d / 2 := by
    have h1 : (r / 2) ^ M.d = r ^ M.d / 2 ^ M.d := div_pow r 2 M.d
    have h2 : r ^ (-(M.d : ℝ) + M.α) * r ^ M.d = r ^ M.α := by
      rw [← Real.rpow_natCast (x := r) (n := M.d), ← Real.rpow_add hr0]
      congr 1
      ring
    have h3 : (2 : ℝ) ^ (M.d + 1) = 2 ^ M.d * 2 := by rw [pow_succ]
    have hpos2 : (0 : ℝ) < 2 ^ M.d := by positivity
    rw [h1, h3]
    field_simp
    nlinarith [h2]
  calc c / 2 ^ (M.d + 1) * r ^ M.α
      = c * r ^ (-(M.d : ℝ) + M.α) * (r / 2) ^ M.d / 2 := harith
    _ ≤ c * r ^ (-(M.d : ℝ) + M.α) * (s.card : ℝ) := by
        have hfactor : 0 ≤ c * r ^ (-(M.d : ℝ) + M.α) :=
          mul_nonneg hc.le (Real.rpow_nonneg hr0.le _)
        have hmul := mul_le_mul_of_nonneg_left (show (r / 2) ^ M.d / 2 ≤
          (s.card : ℝ) from hcard) hfactor
        nlinarith
    _ = ∑ x ∈ s, c * r ^ (-(M.d : ℝ) + M.α) := by simp [mul_comm]
    _ ≤ ∑ x ∈ s, M.tau x := hsum1
    _ ≤ ∑ x ∈ B, M.tau x := hsum2
    _ = ∑ x ∈ (M.finite_ball r).toFinset, M.tau x := rfl

/-- Uniform lower spatial bound at the actual uncut critical law, assuming only
the lower half of the pointwise estimate in Theorem I.2.14. The source range
`α < 1`, together with `1 ≤ d`, supplies `α < d`. -/
theorem exists_sum_tau_lower_of_i214_lower (M : SourceModelData)
    {c : ℝ} (hc : 0 < c) (hα1 : M.α < 1)
    (hlow : ∀ x : M.V, x ≠ 0 →
      c * (M.S.dist 0 x) ^ (-(M.d : ℝ) + M.α) ≤ M.twoPoint M.betaCrit 0 x) :
    ∃ A : ℝ, 0 < A ∧ ∀ r : ℝ, 1 ≤ r →
      A * r ^ M.α ≤ ∑ x ∈ (M.finite_ball r).toFinset, M.tau x := by
  classical
  obtain ⟨C, hC⟩ := BallAverage.exists_cube_bound M
  have hC0 : 0 ≤ C := BallAverage.cube_bound_nonneg M hC
  have hd1 : (1 : ℝ) ≤ (M.d : ℝ) := by exact_mod_cast M.hd
  have hαd : M.α < (M.d : ℝ) := lt_of_lt_of_le hα1 hd1
  set R : ℝ := max (2 * C) 4 with hR
  set D : ℝ := c / 2 ^ (M.d + 1) with hD
  have hR4 : 4 ≤ R := by rw [hR]; exact le_max_right _ _
  have hR0 : 0 < R := by linarith
  have hD0 : 0 < D := by rw [hD]; positivity
  refine ⟨min D (R ^ M.α)⁻¹, lt_min hD0 (inv_pos.mpr (Real.rpow_pos_of_pos hR0 _)), ?_⟩
  intro r hr
  have hr0 : 0 < r := by linarith
  by_cases hrR : R ≤ r
  · calc min D (R ^ M.α)⁻¹ * r ^ M.α ≤ D * r ^ M.α :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hr0.le _)
      _ ≤ ∑ x ∈ (M.finite_ball r).toFinset, M.tau x := by
        rw [hD]
        exact sum_tau_lower_large M hc hC hC0 hαd hlow (by rwa [← hR])
  · have hrle : r ≤ R := le_of_not_ge hrR
    have hrpow : r ^ M.α ≤ R ^ M.α :=
      Real.rpow_le_rpow hr0.le hrle M.hα.le
    have hAone : min D (R ^ M.α)⁻¹ * r ^ M.α ≤ 1 := by
      calc min D (R ^ M.α)⁻¹ * r ^ M.α ≤ (R ^ M.α)⁻¹ * r ^ M.α :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hr0.le _)
        _ ≤ (R ^ M.α)⁻¹ * R ^ M.α :=
          mul_le_mul_of_nonneg_left hrpow (inv_nonneg.mpr (Real.rpow_nonneg hR0.le _))
        _ = 1 := inv_mul_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hR0 _))
    have h0mem : (0 : M.V) ∈ (M.finite_ball r).toFinset := by
      rw [Set.Finite.mem_toFinset]
      change M.S.ρ (toVec (0 : M.V)) ≤ r
      have hz : toVec (0 : M.V) = 0 := by funext i; simp [Orchestration.toVec]
      rw [hz, M.S.ρ_zero]
      exact hr0.le
    have htau0 : M.tau (0 : M.V) = 1 := by
      rw [M.tau_eq_twoPoint, M.twoPointFunction_toReal, twoPointFunction_self]
      simp
    have hone : (1 : ℝ) ≤ ∑ x ∈ (M.finite_ball r).toFinset, M.tau x := by
      rw [← htau0]
      exact Finset.single_le_sum (fun i _ => M.tau_nonneg i) h0mem
    exact hAone.trans hone

end

end PercLib.CriticalLRP.I214

set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.I214.sum_tau_lower_large
#print axioms PercLib.CriticalLRP.I214.exists_sum_tau_lower_of_i214_lower
