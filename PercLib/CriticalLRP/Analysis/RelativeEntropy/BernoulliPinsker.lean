/-
# The Bernoulli / two-point Pinsker inequality with the `max` event probability

arXiv:2106.06400v3, Theorem 3.1 asserts, for a measurable event `A`,

  |P_{β₁}(A) - P_{β₂}(A)|²
    ≤ |β₁ - β₂|² / min{β₁, β₂} · max{P_{β₁}(A), P_{β₂}(A)} · ∑_e J_e Rev_{β₁}(T, e).

The factor `max{P_{β₁}(A), P_{β₂}(A)}` comes from the **two-point** Pinsker refinement

  kl(p ‖ q)  :=  p log(p/q) + (1-p) log((1-p)/(1-q))
                ≥ (p - q)² / (2 · max{p, q}),

combined with the KL bound `(β₂-β₁)²/(2β₁) · ∑` already available in the repository
(`LRP.AdaptivePlan.klDiv_ans_le`, whose constant carries an extra `1/2`); the two `2`s cancel
and reproduce exactly the source's `1/min{β₁,β₂}`.

This file contains only real-number inequalities, so it is independent of the percolation model.

## Main results

* `LRP.KLBern.log_le_half_sub_inv` : `log z ≤ (z - z⁻¹)/2` for `z ≥ 1`.
* `LRP.KLBern.add_sq_half_le_neg_log_one_sub` : `s + s²/2 ≤ -log(1-s)` for `0 ≤ s < 1`.
* `LRP.KLBern.klBern_ge_strong` : for `0 < q ≤ p < 1`,
  `kl(p‖q) ≥ (p-q)²/(2p) + (p-q)²/(2(1-q))`.
* `LRP.KLBern.klBern_ge_pinsker` : `(p-q)²/(2·max{p,q}) ≤ kl(p‖q)` for `p ∈ [0,1]`, `q ∈ (0,1)`.

No definition is introduced; every statement is an explicit real inequality.
-/
module
public import Mathlib

/-! # Bernoulli Pinsker bounds with maximum event probability -/

/-! # Bernoulli Pinsker bounds with maximum event probability -/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

namespace LRP
namespace KLBern

/-- `log z ≤ (z - z⁻¹)/2` for `z ≥ 1`.

This is `sinh (log z) ≥ log z`.  The inequality *reverses* for `z ≤ 1`, so `1 ≤ z` is
essential; the constant `1/2` is what makes the two-point Pinsker constant sharp. -/
theorem log_le_half_sub_inv {z : ℝ} (hz : 1 ≤ z) :
    Real.log z ≤ (z - z⁻¹) / 2 := by
  have hz0 : (0 : ℝ) < z := lt_of_lt_of_le zero_lt_one hz
  have hx : 0 ≤ Real.log z := Real.log_nonneg hz
  have hsinh : Real.log z ≤ Real.sinh (Real.log z) := Real.self_le_sinh_iff.2 hx
  have hval : Real.sinh (Real.log z) = (z - z⁻¹) / 2 := by
    rw [Real.sinh_eq, Real.exp_log hz0, Real.exp_neg, Real.exp_log hz0]
  linarith

/-- The second-order lower bound `s + s²/2 ≤ -log (1 - s)` on `[0, 1)`.

Derived from `Real.le_log_one_add_of_nonneg` at `x = s/(1-s)`, which gives
`log (1/(1-s)) ≥ 2s/(2-s)`, together with the elementary `2s/(2-s) ≥ s + s²/2`.

This is the only place where the *second-order* strength of `log` enters: the linear form
`-log (1-s) ≥ s` leaves a slack of `(p-q)²/(2p)` and would degrade the source's constant
`1/min{β₁,β₂}`. -/
theorem add_sq_half_le_neg_log_one_sub {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) :
    s + s ^ 2 / 2 ≤ -Real.log (1 - s) := by
  have h1' : (0 : ℝ) < 1 - s := by linarith
  have hne : (1 : ℝ) - s ≠ 0 := h1'.ne'
  have hx : 0 ≤ s / (1 - s) := div_nonneg h0 h1'.le
  have key := Real.le_log_one_add_of_nonneg hx
  have hone : 1 + s / (1 - s) = (1 - s)⁻¹ := by
    field_simp
    ring
  have htwo : 2 * (s / (1 - s)) / (s / (1 - s) + 2) = 2 * s / (2 - s) := by
    have h2s : (2 : ℝ) - s ≠ 0 := by linarith
    field_simp
    ring
  rw [hone, htwo, Real.log_inv] at key
  have hthree : s + s ^ 2 / 2 ≤ 2 * s / (2 - s) := by
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 - s)]
    nlinarith [mul_nonneg h0 (sq_nonneg s)]
  linarith

/-- **Two-point Pinsker, sharp orientation.**  For `0 < q ≤ p < 1`,

  `kl(p‖q) ≥ (p-q)²/(2p) + (p-q)²/(2(1-q))`,

where `kl(p‖q) = p log(p/q) + (1-p) log((1-p)/(1-q))` is the relative entropy of the two-point
laws `(p, 1-p)` and `(q, 1-q)`.

The two halves come from the two log bounds above:
`p log(p/q) ≥ (p-q) + (p-q)²/(2p)` and
`(1-p) log((1-p)/(1-q)) ≥ -(p-q)(2-p-q)/(2(1-q))`. -/
theorem klBern_ge_strong {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hqp : q ≤ p) :
    (p - q) ^ 2 / (2 * p) + (p - q) ^ 2 / (2 * (1 - q)) ≤
      p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  have hp1' : (0 : ℝ) < 1 - p := by linarith
  have hq1' : (0 : ℝ) < 1 - q := by linarith
  have hpne : p ≠ 0 := hp0.ne'
  have hpne' : (1 : ℝ) - p ≠ 0 := hp1'.ne'
  have hqne' : (1 : ℝ) - q ≠ 0 := hq1'.ne'
  -- first term
  have hs0 : 0 ≤ (p - q) / p := div_nonneg (by linarith) hp0.le
  have hs1 : (p - q) / p < 1 := by
    rw [div_lt_one hp0]
    linarith
  have ht1 : (p - q) + (p - q) ^ 2 / (2 * p) ≤ p * Real.log (p / q) := by
    have h := add_sq_half_le_neg_log_one_sub hs0 hs1
    have hone : 1 - (p - q) / p = q / p := by
      field_simp
      ring
    rw [hone] at h
    have hA : -Real.log (q / p) = Real.log (p / q) := by
      rw [← Real.log_inv, inv_div]
    rw [hA] at h
    have hmul := mul_le_mul_of_nonneg_left h hp0.le
    have heq : p * ((p - q) / p + ((p - q) / p) ^ 2 / 2) =
        (p - q) + (p - q) ^ 2 / (2 * p) := by
      field_simp
    rwa [heq] at hmul
  -- second term
  have hu : 1 ≤ (1 - q) / (1 - p) := by
    rw [le_div_iff₀ hp1']
    linarith
  have ht2 : -((p - q) * (2 - p - q) / (2 * (1 - q))) ≤
      (1 - p) * Real.log ((1 - p) / (1 - q)) := by
    have hlog := log_le_half_sub_inv hu
    have hB : Real.log ((1 - p) / (1 - q)) = -Real.log ((1 - q) / (1 - p)) := by
      rw [← Real.log_inv, inv_div]
    have hD : (1 - p) * (((1 - q) / (1 - p)) - ((1 - q) / (1 - p))⁻¹) / 2 =
        (p - q) * (2 - p - q) / (2 * (1 - q)) := by
      field_simp
      ring
    rw [hB, ← hD]
    have hmul := mul_le_mul_of_nonneg_left hlog hp1'.le
    linarith
  have hfinal : (p - q) + (p - q) ^ 2 / (2 * p) -
      (p - q) * (2 - p - q) / (2 * (1 - q)) =
      (p - q) ^ 2 / (2 * p) + (p - q) ^ 2 / (2 * (1 - q)) := by
    field_simp
    ring
  linarith

/-- **Two-point Pinsker with `max` event probability.**  For `p ∈ [0,1]` and `q ∈ (0,1)`,

  `(p - q)² / (2 · max{p,q}) ≤ kl(p‖q)`.

Both orientations are the two halves of `klBern_ge_strong`: for `q ≤ p` use it on `(p,q)`;
for `p ≤ q` use it on `(1-p, 1-q)`, which leaves `kl` unchanged and turns the
`1/(2(1-q'))` half into `1/(2q)`.  The boundary cases `p = 0` and `p = 1` are direct
consequences of `add_sq_half_le_neg_log_one_sub`. -/
theorem klBern_ge_pinsker {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    (p - q) ^ 2 / (2 * max p q) ≤
      p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  have hq1' : (0 : ℝ) < 1 - q := by linarith
  have hqne : q ≠ 0 := hq0.ne'
  rcases eq_or_lt_of_le hp0 with hp_eq | hp_pos
  · -- `p = 0`
    subst hp_eq
    rw [max_eq_right hq0.le]
    have hz : (0 : ℝ) * Real.log (0 / q) = 0 := by
      rw [zero_div, Real.log_zero, mul_zero]
    rw [hz, sub_zero, one_mul]
    have hl : Real.log (1 / (1 - q)) = -Real.log (1 - q) := by
      rw [one_div, Real.log_inv]
    rw [hl]
    have h := add_sq_half_le_neg_log_one_sub hq0.le hq1
    have hsq : ((0 : ℝ) - q) ^ 2 / (2 * q) = q / 2 := by
      field_simp
      ring
    rw [hsq]
    nlinarith [h, sq_nonneg q]
  · rcases eq_or_lt_of_le hp1 with hp_eq | hp_lt
    · -- `p = 1`
      subst hp_eq
      rw [max_eq_left hq1.le]
      have hz : (1 : ℝ) - 1 = 0 := sub_self 1
      rw [hz, zero_div, Real.log_zero, mul_zero, add_zero, one_mul]
      have hl : Real.log (1 / q) = -Real.log q := by
        rw [one_div, Real.log_inv]
      rw [hl]
      have h := add_sq_half_le_neg_log_one_sub (s := 1 - q) (by linarith) (by linarith)
      rw [sub_sub_cancel] at h
      nlinarith [h, sq_nonneg q]
    · -- `0 < p < 1`
      rcases le_total q p with hqp | hpq
      · have hstr := klBern_ge_strong hp_pos hp_lt hq0 hqp
        rw [max_eq_left hqp]
        have hnn : 0 ≤ (p - q) ^ 2 / (2 * (1 - q)) :=
          div_nonneg (sq_nonneg _) (by linarith)
        linarith
      · have hstr := klBern_ge_strong (p := 1 - p) (q := 1 - q)
          (by linarith) (by linarith) hq1' (by linarith)
        have hs1 : (1 : ℝ) - (1 - q) = q := sub_sub_cancel 1 q
        have hs2 : ((1 - p) - (1 - q)) ^ 2 = (p - q) ^ 2 := by ring
        rw [hs2] at hstr
        simp only [sub_sub_cancel] at hstr
        rw [max_eq_right hpq]
        have hnn : 0 ≤ (p - q) ^ 2 / (2 * (1 - p)) :=
          div_nonneg (sq_nonneg _) (by linarith)
        linarith

set_option linter.hashCommand false in
#print axioms LRP.KLBern.log_le_half_sub_inv

set_option linter.hashCommand false in
#print axioms LRP.KLBern.add_sq_half_le_neg_log_one_sub

set_option linter.hashCommand false in
#print axioms LRP.KLBern.klBern_ge_strong

set_option linter.hashCommand false in
#print axioms LRP.KLBern.klBern_ge_pinsker

end KLBern
end LRP
