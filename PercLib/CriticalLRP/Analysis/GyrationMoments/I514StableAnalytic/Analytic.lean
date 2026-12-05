/-
Integration source:
Source overlay: `.ultramath/smx9xhkmx/m2/src/`.
Integrated Lean module: `.ultramath/smx9xhkmx/m2/Analytic.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Remaining source/maths inputs stay explicit at their conditional scope.
-/

module

public import
  PercLib.CriticalLRP.Analysis.GyrationMoments.I514StableAnalytic.StableSeries.Recurrence
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Analytic convergence from the inverse coefficient recurrence -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open Filter Finset Set PowerSeries
open scoped Topology BigOperators PowerSeries

namespace PercLib.CriticalLRP.EvenMoment

open PercLib.CriticalLRP.I518

noncomputable section

/-- The stable formal inverse identity in the reduced variable `z = t²`. -/
theorem stableCoeff_reduced_inverse {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    {B : ℕ → ℝ} (hB0 : B 0 = 1) :
    (1 + factorialSeries (remainderSeq (stableCoeff α B))) *
      (1 - factorialSeries (integratedSourceSeq α B)) = 1 := by
  apply expand_two_injective
  simp only [map_mul, map_add, map_sub, map_one, ← evenEGF_eq_expand_two_factorialSeries]
  exact stableCoeff_evenEGF_inverse hα hα2 hB0

/-- Coefficients of a denominator-free inverse identity satisfy the finite
strictly-lower-triangular recurrence. -/
theorem coeff_eq_add_convolution_of_inverse {a c : ℕ → ℝ}
    (hc0 : c 0 = 0)
    (hinv : (1 + PowerSeries.mk a) * (1 - PowerSeries.mk c) = 1)
    {n : ℕ} (hn : 1 ≤ n) :
    a n = c n + ∑ k ∈ Finset.range n, a k * c (n - k) := by
  have he : (1 + PowerSeries.mk a) * (1 - PowerSeries.mk c) =
      1 + PowerSeries.mk a - PowerSeries.mk c - PowerSeries.mk a * PowerSeries.mk c := by
    ring
  rw [he] at hinv
  have h := congrArg (PowerSeries.coeff n) hinv
  simp only [map_sub, map_add] at h
  rw [coeff_mul_range] at h
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one,
    ite_eq_right (by omega : ¬ n = 0), zero_add, sub_eq_zero] at h
  rw [Finset.sum_range_succ] at h
  simp only [Nat.sub_self, hc0, mul_zero, add_zero] at h
  linarith

/-- A finite reversed convolution sum is bounded by the total weighted sum. -/
theorem sum_reverse_weight_le_tsum {c : ℕ → ℝ} {ρ : ℝ}
    (hs : Summable (fun n => ‖c n * ρ ^ n‖)) (n : ℕ) :
    (∑ k ∈ Finset.range n, ‖c (n - k) * ρ ^ (n - k)‖) ≤
      ∑' j, ‖c j * ρ ^ j‖ := by
  let w : ℕ → ℝ := fun j => ‖c j * ρ ^ j‖
  have hw : ∀ j, 0 ≤ w j := fun _ => norm_nonneg _
  have hws : Summable w := hs
  have hshift : Summable (fun j => w (j + 1)) := (summable_nat_add_iff 1).2 hws
  have hrefl : (∑ k ∈ Finset.range n, w (n - k)) =
      ∑ j ∈ Finset.range n, w (j + 1) := by
    calc
      (∑ k ∈ Finset.range n, w (n - k)) =
          ∑ k ∈ Finset.range n, w (n - 1 - k + 1) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hkn : k < n := Finset.mem_range.mp hk
        congr 2
        omega
      _ = ∑ j ∈ Finset.range n, w (j + 1) :=
        Finset.sum_range_reflect (fun j => w (j + 1)) n
  have hfin : (∑ j ∈ Finset.range n, w (j + 1)) ≤ ∑' j, w (j + 1) :=
    hshift.sum_le_tsum (Finset.range n) (fun _ _ => hw _)
  have htail : (∑' j, w (j + 1)) ≤ ∑' j, w j := by
    have hzero : 0 ≤ w 0 := hw 0
    rw [hws.tsum_eq_zero_add]
    linarith
  exact hrefl.le.trans (hfin.trans htail)

/-- **Contraction bound for formal inverses.** If the weighted source
coefficients are summable with total mass `< 1`, then the inverse coefficients
are uniformly bounded at the same positive radius. -/
theorem weighted_inverse_coeff_bound {a c : ℕ → ℝ} {ρ : ℝ}
    (ha0 : a 0 = 0)
    (hrec : ∀ {n : ℕ}, 1 ≤ n →
      a n = c n + ∑ k ∈ Finset.range n, a k * c (n - k))
    (hs : Summable (fun n => ‖c n * ρ ^ n‖))
    (hS : (∑' n, ‖c n * ρ ^ n‖) < 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n, ‖a n * ρ ^ n‖ ≤ D := by
  let w : ℕ → ℝ := fun n => ‖c n * ρ ^ n‖
  let S : ℝ := ∑' n, w n
  have hw : ∀ n, 0 ≤ w n := fun _ => norm_nonneg _
  have hS0 : 0 ≤ S := tsum_nonneg hw
  have hden : 0 < 1 - S := sub_pos.mpr hS
  let D : ℝ := S / (1 - S)
  have hD : 0 ≤ D := div_nonneg hS0 hden.le
  have hSD : S + D * S = D := by
    dsimp [D]
    field_simp
    ring
  refine ⟨D, hD, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn0 : n = 0
    · subst n
      simp [ha0, hD]
    · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hweighted : a n * ρ ^ n = c n * ρ ^ n +
          ∑ k ∈ Finset.range n, (a k * ρ ^ k) * (c (n - k) * ρ ^ (n - k)) := by
        rw [hrec hn, add_mul, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        have hkn : k < n := Finset.mem_range.mp hk
        have hpow : ρ ^ n = ρ ^ k * ρ ^ (n - k) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hpow]
        ring
      rw [hweighted]
      calc
        ‖c n * ρ ^ n + ∑ k ∈ Finset.range n,
            (a k * ρ ^ k) * (c (n - k) * ρ ^ (n - k))‖ ≤
            ‖c n * ρ ^ n‖ + ‖∑ k ∈ Finset.range n,
              (a k * ρ ^ k) * (c (n - k) * ρ ^ (n - k))‖ := norm_add_le _ _
        _ ≤ w n + ∑ k ∈ Finset.range n, D * w (n - k) := by
          apply add_le_add (le_refl _)
          calc
            ‖∑ k ∈ Finset.range n, (a k * ρ ^ k) * (c (n - k) * ρ ^ (n - k))‖ ≤
                ∑ k ∈ Finset.range n,
                  ‖(a k * ρ ^ k) * (c (n - k) * ρ ^ (n - k))‖ := norm_sum_le _ _
            _ = ∑ k ∈ Finset.range n, ‖a k * ρ ^ k‖ * w (n - k) := by
              apply Finset.sum_congr rfl
              intro k hk
              rw [norm_mul]
            _ ≤ ∑ k ∈ Finset.range n, D * w (n - k) := by
              apply Finset.sum_le_sum
              intro k hk
              have hkn : k < n := Finset.mem_range.mp hk
              exact mul_le_mul_of_nonneg_right (ih k hkn) (hw _)
        _ = w n + D * ∑ k ∈ Finset.range n, w (n - k) := by rw [Finset.mul_sum]
        _ ≤ S + D * S := by
          have hcn : w n ≤ S := hs.le_tsum n (fun _ _ => hw _)
          have hrev : (∑ k ∈ Finset.range n, w (n - k)) ≤ S :=
            sum_reverse_weight_le_tsum hs n
          exact add_le_add hcn (mul_le_mul_of_nonneg_left hrev hD)
        _ = D := hSD

/-- Under the contraction hypothesis the reduced inverse coefficients are
absolutely summable at every strictly smaller positive scale. -/
theorem summable_inverse_terms_of_weighted_bound {a c : ℕ → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (ha0 : a 0 = 0)
    (hrec : ∀ {n : ℕ}, 1 ≤ n →
      a n = c n + ∑ k ∈ Finset.range n, a k * c (n - k))
    (hs : Summable (fun n => ‖c n * ρ ^ n‖))
    (hS : (∑' n, ‖c n * ρ ^ n‖) < 1) {z : ℝ} (hz : |z| < ρ) :
    Summable (fun n => ‖a n * z ^ n‖) := by
  obtain ⟨D, hD, hbound⟩ := weighted_inverse_coeff_bound ha0 hrec hs hS
  have hz0 : 0 ≤ |z| := abs_nonneg z
  have hq : |z| / ρ < 1 := (div_lt_one hρ).2 hz
  have hg : Summable (fun n : ℕ => D * (|z| / ρ) ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg hz0 hρ.le) hq).mul_left D
  apply Summable.of_norm_bounded hg
  intro n
  simp only [norm_mul, norm_pow, Real.norm_eq_abs, abs_abs]
  have hρpow : 0 < ρ ^ n := pow_pos hρ n
  have hb := hbound n
  simp only [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos hρ] at hb
  have heq : |a n| * |z| ^ n = (|a n| * ρ ^ n) * (|z| / ρ) ^ n := by
    rw [div_pow]
    field_simp
  rw [heq]
  exact mul_le_mul_of_nonneg_right hb (pow_nonneg (div_nonneg hz0 hρ.le) n)

end
end PercLib.CriticalLRP.EvenMoment

namespace PercLib.CriticalLRP.EvenMoment

noncomputable section

/-- A geometric bound on `B` gives an explicit weighted geometric bound for
the integrated source coefficients. -/
theorem integratedSource_coeff_weight_le {α C ρ x : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hC : 0 ≤ C) (hρ : 0 < ρ)
    {B : ℕ → ℝ} (hB : ∀ p, |B p| ≤ C ^ p) (hq : C * ρ ≤ x) (n : ℕ) :
    ‖PowerSeries.coeff n (factorialSeries (integratedSourceSeq α B)) * ρ ^ n‖ ≤
      (α / (2 - α)) * x ^ n := by
  have hδ : 0 < 2 - α := sub_pos.mpr hα2
  have hK : 0 ≤ α / (2 - α) := div_nonneg hα.le hδ.le
  by_cases hn : n = 0
  · subst n
    simp [factorialSeries, integratedSourceSeq, hK]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hden : 0 < 2 * (n : ℝ) - α := by linarith
    have hfac : (0 : ℝ) < ((2 * n).factorial : ℝ) := by positivity
    have hfac1 : (1 : ℝ) ≤ ((2 * n).factorial : ℝ) := by
      exact_mod_cast (Nat.factorial_pos (2 * n))
    have hq0 : 0 ≤ C * ρ := mul_nonneg hC hρ.le
    rw [factorialSeries_coeff]
    simp only [integratedSourceSeq, hn, ↓reduceIte]
    calc
      ‖(α * B n / (2 * (n : ℝ) - α)) / ((2 * n).factorial : ℝ) * ρ ^ n‖ =
          (α / (2 * (n : ℝ) - α)) * (|B n| / ((2 * n).factorial : ℝ)) * ρ ^ n := by
        simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_pos hα,
          abs_of_pos hden, abs_of_pos hfac, abs_of_pos hρ]
        ring
      _ ≤ (α / (2 * (n : ℝ) - α)) * (C ^ n / ((2 * n).factorial : ℝ)) * ρ ^ n := by
        gcongr
        exact hB n
      _ ≤ (α / (2 * (n : ℝ) - α)) * C ^ n * ρ ^ n := by
        have hdrop : C ^ n / ((2 * n).factorial : ℝ) ≤ C ^ n := by
          rw [div_le_iff₀ hfac]
          exact le_mul_of_one_le_right (pow_nonneg hC n) hfac1
        gcongr
      _ ≤ (α / (2 - α)) * C ^ n * ρ ^ n := by
        have hcoef : α / (2 * (n : ℝ) - α) ≤ α / (2 - α) := by
          apply (div_le_div_iff₀ hden hδ).2
          nlinarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoef (pow_nonneg hC n)) (pow_nonneg hρ.le n)
      _ = (α / (2 - α)) * (C * ρ) ^ n := by
        rw [mul_pow]
        ring
      _ ≤ (α / (2 - α)) * x ^ n := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq n) hK

/-- There is an explicit positive radius on which the integrated source's
weighted mass is finite and strictly less than one. -/
theorem integratedSource_exists_contraction_radius {α C : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hC : 0 ≤ C)
    {B : ℕ → ℝ} (hB : ∀ p, |B p| ≤ C ^ p) :
    ∃ ρ : ℝ, 0 < ρ ∧
      Summable (fun n => ‖PowerSeries.coeff n
        (factorialSeries (integratedSourceSeq α B)) * ρ ^ n‖) ∧
      (∑' n, ‖PowerSeries.coeff n
        (factorialSeries (integratedSourceSeq α B)) * ρ ^ n‖) < 1 := by
  let δ : ℝ := 2 - α
  let K : ℝ := α / δ
  let x : ℝ := δ / (2 * (α + 2))
  let ρ : ℝ := x / (C + 1)
  have hδ : 0 < δ := sub_pos.mpr hα2
  have hα2pos : 0 < α + 2 := by linarith
  have hK : 0 < K := div_pos hα hδ
  have hx : 0 < x := div_pos hδ (mul_pos (by norm_num) hα2pos)
  have hx1 : x < 1 := by
    dsimp [x]
    rw [div_lt_one (mul_pos (by norm_num) hα2pos)]
    dsimp [δ]
    linarith
  have hρ : 0 < ρ := div_pos hx (by linarith)
  have hq : C * ρ ≤ x := by
    have hfrac : C / (C + 1) ≤ 1 := by
      rw [div_le_one (by linarith : (0 : ℝ) < C + 1)]
      linarith
    have heq : C * ρ = (C / (C + 1)) * x := by
      dsimp [ρ]
      field_simp
    rw [heq]
    exact mul_le_of_le_one_left hx.le hfrac
  have hq0 : 0 ≤ C * ρ := mul_nonneg hC hρ.le
  have hbound : ∀ n, ‖PowerSeries.coeff n
      (factorialSeries (integratedSourceSeq α B)) * ρ ^ n‖ ≤ K * x ^ n := by
    intro n
    exact integratedSource_coeff_weight_le hα hα2 hC hρ hB hq n
  have hg : Summable (fun n : ℕ => K * x ^ n) :=
    (summable_geometric_of_lt_one hx.le hx1).mul_left K
  let w : ℕ → ℝ := fun n => ‖PowerSeries.coeff n
    (factorialSeries (integratedSourceSeq α B)) * ρ ^ n‖
  have hw : ∀ n, 0 ≤ w n := fun _ => norm_nonneg _
  have hs : Summable w := Summable.of_nonneg_of_le (fun n => by positivity) hbound hg
  have hw0 : w 0 = 0 := by simp [w, factorialSeries, integratedSourceSeq]
  have hshift : Summable (fun n => w (n + 1)) := (summable_nat_add_iff 1).2 hs
  have hgs : Summable (fun n : ℕ => K * x ^ (n + 1)) := by
    have heq : (fun n : ℕ => K * x ^ (n + 1)) = fun n => (K * x) * x ^ n := by
      funext n
      rw [pow_succ]
      ring
    rw [heq]
    exact (summable_geometric_of_lt_one hx.le hx1).mul_left (K * x)
  have hshift_le : (∑' n, w (n + 1)) ≤ ∑' n : ℕ, K * x ^ (n + 1) :=
    Summable.tsum_le_tsum (fun n => hbound (n + 1)) hshift hgs
  have hgeom : (∑' n : ℕ, K * x ^ (n + 1)) = K * x / (1 - x) := by
    have heq : (fun n : ℕ => K * x ^ (n + 1)) = fun n => (K * x) * x ^ n := by
      funext n
      rw [pow_succ]
      ring
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one hx.le hx1]
    ring
  have hsmall : K * x / (1 - x) < 1 := by
    rw [div_lt_one (sub_pos.mpr hx1)]
    dsimp [K, x, δ]
    field_simp
    nlinarith
  refine ⟨ρ, hρ, hs, ?_⟩
  change (∑' n, w n) < 1
  rw [hs.tsum_eq_zero_add, hw0, zero_add]
  exact hshift_le.trans_lt (hgeom.le.trans_lt hsmall)

end
end PercLib.CriticalLRP.EvenMoment

namespace PercLib.CriticalLRP.EvenMoment

noncomputable section

/-- Weighted absolute summability at `ρ` gives ordinary absolute summability
at every strictly smaller real scale. -/
theorem summable_terms_of_summable_weighted {c : ℕ → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hs : Summable (fun n => ‖c n * ρ ^ n‖))
    {z : ℝ} (hz : |z| < ρ) :
    Summable (fun n => ‖c n * z ^ n‖) := by
  let D : ℝ := ∑' n, ‖c n * ρ ^ n‖
  have hD : 0 ≤ D := tsum_nonneg (fun _ => norm_nonneg _)
  have hbound : ∀ n, ‖c n * ρ ^ n‖ ≤ D := by
    intro n
    exact hs.le_tsum n (fun _ _ => norm_nonneg _)
  have hz0 : 0 ≤ |z| := abs_nonneg z
  have hq : |z| / ρ < 1 := (div_lt_one hρ).2 hz
  have hg : Summable (fun n : ℕ => D * (|z| / ρ) ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg hz0 hρ.le) hq).mul_left D
  apply Summable.of_norm_bounded hg
  intro n
  simp only [norm_mul, norm_pow, Real.norm_eq_abs, abs_abs]
  have hb := hbound n
  simp only [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos hρ] at hb
  rw [show |c n| * |z| ^ n = (|c n| * ρ ^ n) * (|z| / ρ) ^ n by
    rw [div_pow]
    field_simp]
  exact mul_le_mul_of_nonneg_right hb (pow_nonneg (div_nonneg hz0 hρ.le) n)

end
end PercLib.CriticalLRP.EvenMoment

namespace PercLib.CriticalLRP.EvenMoment

noncomputable section

/-- **Positive-radius analytic convergence of both reduced stable EGFs.** A
raw geometric bound on `B` suffices; the analytic conclusion is proved from
absolute summability, not inferred from the formal power series identity. -/
theorem stable_reduced_absSummable_of_bound {α C : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hC : 0 ≤ C)
    {B : ℕ → ℝ} (hB0 : B 0 = 1) (hB : ∀ p, |B p| ≤ C ^ p) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : ℝ, |z| < ρ →
      Summable (fun n => ‖PowerSeries.coeff n
        (factorialSeries (remainderSeq (stableCoeff α B))) * z ^ n‖) ∧
      Summable (fun n => ‖PowerSeries.coeff n
        (factorialSeries (integratedSourceSeq α B)) * z ^ n‖) := by
  obtain ⟨ρ, hρ, hs, hS⟩ := integratedSource_exists_contraction_radius hα hα2 hC hB
  let a : ℕ → ℝ := fun n => PowerSeries.coeff n
    (factorialSeries (remainderSeq (stableCoeff α B)))
  let c : ℕ → ℝ := fun n => PowerSeries.coeff n
    (factorialSeries (integratedSourceSeq α B))
  have hma : PowerSeries.mk a = factorialSeries (remainderSeq (stableCoeff α B)) := by
    ext n
    simp [a]
  have hmc : PowerSeries.mk c = factorialSeries (integratedSourceSeq α B) := by
    ext n
    simp [c]
  have ha0 : a 0 = 0 := by simp [a, factorialSeries, remainderSeq]
  have hc0 : c 0 = 0 := by simp [c, factorialSeries, integratedSourceSeq]
  have hi : (1 + PowerSeries.mk a) * (1 - PowerSeries.mk c) = 1 := by
    rw [hma, hmc]
    exact stableCoeff_reduced_inverse hα hα2 hB0
  have hrec : ∀ {n : ℕ}, 1 ≤ n →
      a n = c n + ∑ k ∈ Finset.range n, a k * c (n - k) := fun hn =>
    coeff_eq_add_convolution_of_inverse hc0 hi hn
  refine ⟨ρ, hρ, fun z hz => ⟨?_, ?_⟩⟩
  · exact summable_inverse_terms_of_weighted_bound hρ ha0 hrec hs hS hz
  · exact summable_terms_of_summable_weighted hρ hs hz

end
end PercLib.CriticalLRP.EvenMoment

namespace PercLib.CriticalLRP.EvenMoment

noncomputable section

/-- The Cauchy coefficients of two absolutely summable real power series are
summable and sum to the product of their sums. -/
theorem summable_cauchy_coefficients {a c : ℕ → ℝ} {z : ℕ → ℝ} :
    (Summable (fun n => ‖a n * z n‖) → Summable (fun n => ‖c n * z n‖) →
      Summable (fun n => ∑ k ∈ Finset.range (n + 1),
        (a k * z k) * (c (n - k) * z (n - k))) ∧
      ((∑' n, a n * z n) * (∑' n, c n * z n) =
        ∑' n, ∑ k ∈ Finset.range (n + 1),
          (a k * z k) * (c (n - k) * z (n - k)))) := by
  intro ha hc
  have hprod : Summable (fun x : ℕ × ℕ =>
      (a x.1 * z x.1) * (c x.2 * z x.2)) :=
    summable_mul_of_summable_norm ha hc
  constructor
  · exact summable_sum_mul_range_of_summable_mul
      (f := fun n => a n * z n) (g := fun n => c n * z n) hprod
  · exact tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha hc

/-- The coefficient of `A - C - AC` vanishes under the inverse recurrence. -/
theorem cauchy_difference_eq_zero {a c : ℕ → ℝ} {z : ℝ} (n : ℕ)
    (ha0 : a 0 = 0) (hc0 : c 0 = 0)
    (hrec : ∀ {n : ℕ}, 1 ≤ n →
      a n = c n + ∑ k ∈ Finset.range n, a k * c (n - k)) :
    a n * z ^ n - c n * z ^ n -
      (∑ k ∈ Finset.range (n + 1),
        (a k * z ^ k) * (c (n - k) * z ^ (n - k))) = 0 := by
  by_cases hn : n = 0
  · subst n
    simp [ha0, hc0]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hp : (∑ k ∈ Finset.range (n + 1),
        (a k * z ^ k) * (c (n - k) * z ^ (n - k))) =
        (∑ k ∈ Finset.range n, a k * c (n - k)) * z ^ n := by
      rw [Finset.sum_range_succ, Nat.sub_self, hc0, zero_mul, mul_zero, add_zero, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k < n := Finset.mem_range.mp hk
      have hpow : z ^ n = z ^ k * z ^ (n - k) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow]
      ring
    rw [hp]
    have hr := hrec hn1
    linear_combination (z ^ n) * hr

/-- Absolutely convergent coefficient series satisfy the numerical inverse
identity whenever their coefficients satisfy the finite inverse recurrence. -/
theorem one_add_tsum_mul_one_sub_tsum {a c : ℕ → ℝ} {z : ℝ}
    (ha : Summable (fun n => ‖a n * z ^ n‖))
    (hc : Summable (fun n => ‖c n * z ^ n‖))
    (ha0 : a 0 = 0) (hc0 : c 0 = 0)
    (hrec : ∀ {n : ℕ}, 1 ≤ n →
      a n = c n + ∑ k ∈ Finset.range n, a k * c (n - k)) :
    (1 + ∑' n, a n * z ^ n) * (1 - ∑' n, c n * z ^ n) = 1 := by
  let f : ℕ → ℝ := fun n => a n * z ^ n
  let g : ℕ → ℝ := fun n => c n * z ^ n
  let p : ℕ → ℝ := fun n => ∑ k ∈ Finset.range (n + 1),
    (a k * z ^ k) * (c (n - k) * z ^ (n - k))
  have hA : Summable f := ha.of_norm
  have hC : Summable g := hc.of_norm
  have hpack := summable_cauchy_coefficients (z := fun n => z ^ n) ha hc
  have hP : Summable p := hpack.1
  have hcauchy : (∑' n, f n) * (∑' n, g n) = ∑' n, p n := hpack.2
  have hzero : ∀ n, f n - g n - p n = 0 := fun n =>
    cauchy_difference_eq_zero n ha0 hc0 hrec
  have hsum : (∑' n, (f n - g n - p n)) = 0 := by
    rw [tsum_congr hzero]
    exact tsum_zero
  have hsplit : (∑' n, (f n - g n - p n)) =
      ((∑' n, f n) - (∑' n, g n)) - (∑' n, p n) := by
    calc
      (∑' n, (f n - g n - p n)) = (∑' n, (f n - g n)) - (∑' n, p n) :=
        Summable.tsum_sub (hA.sub hC) hP
      _ = ((∑' n, f n) - (∑' n, g n)) - (∑' n, p n) := by
        rw [Summable.tsum_sub hA hC]
  calc
    (1 + ∑' n, a n * z ^ n) * (1 - ∑' n, c n * z ^ n) =
        1 + ((∑' n, f n) - (∑' n, g n)) - (∑' n, p n) := by
      rw [← hcauchy]
      dsimp [f, g]
      ring
    _ = 1 + ∑' n, (f n - g n - p n) := by rw [hsplit]; ring
    _ = 1 := by rw [hsum]; ring

/-- The reduced stable series obey the actual local numerical inverse law. -/
theorem stable_reduced_local_inverse_of_bound {α C : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hC : 0 ≤ C)
    {B : ℕ → ℝ} (hB0 : B 0 = 1) (hB : ∀ p, |B p| ≤ C ^ p) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : ℝ, |z| < ρ →
      (1 + ∑' n, PowerSeries.coeff n
          (factorialSeries (remainderSeq (stableCoeff α B))) * z ^ n) *
        (1 - ∑' n, PowerSeries.coeff n
          (factorialSeries (integratedSourceSeq α B)) * z ^ n) = 1 := by
  obtain ⟨ρ, hρ, hsums⟩ := stable_reduced_absSummable_of_bound hα hα2 hC hB0 hB
  let a : ℕ → ℝ := fun n => PowerSeries.coeff n
    (factorialSeries (remainderSeq (stableCoeff α B)))
  let c : ℕ → ℝ := fun n => PowerSeries.coeff n
    (factorialSeries (integratedSourceSeq α B))
  have hma : PowerSeries.mk a = factorialSeries (remainderSeq (stableCoeff α B)) := by
    ext n
    simp [a]
  have hmc : PowerSeries.mk c = factorialSeries (integratedSourceSeq α B) := by
    ext n
    simp [c]
  have ha0 : a 0 = 0 := by simp [a, factorialSeries, remainderSeq]
  have hc0 : c 0 = 0 := by simp [c, factorialSeries, integratedSourceSeq]
  have hi : (1 + PowerSeries.mk a) * (1 - PowerSeries.mk c) = 1 := by
    rw [hma, hmc]
    exact stableCoeff_reduced_inverse hα hα2 hB0
  have hrec : ∀ {n : ℕ}, 1 ≤ n →
      a n = c n + ∑ k ∈ Finset.range n, a k * c (n - k) := fun hn =>
    coeff_eq_add_convolution_of_inverse hc0 hi hn
  refine ⟨ρ, hρ, fun z hz => ?_⟩
  exact one_add_tsum_mul_one_sub_tsum (hsums z hz).1 (hsums z hz).2 ha0 hc0 hrec

end
end PercLib.CriticalLRP.EvenMoment

namespace PercLib.CriticalLRP.EvenMoment

noncomputable section

/-- Weighted absolute convergence gives genuine analyticity at the origin,
not merely a formal power-series statement. -/
theorem analyticAt_tsum_zero_of_summable_weighted {c : ℕ → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hs : Summable (fun n => ‖c n * ρ ^ n‖)) :
    AnalyticAt ℝ (fun z : ℝ => ∑' n, c n * z ^ n) 0 := by
  let r : NNReal := ⟨ρ, hρ.le⟩
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  have hr : (r : ENNReal) ≤ p.radius := by
    apply FormalMultilinearSeries.le_radius_of_summable_norm
    change Summable (fun n => ‖p n‖ * ρ ^ n)
    simpa only [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
      Real.norm_eq_abs, abs_of_pos hρ, smul_eq_mul] using hs
  have hrpos : 0 < p.radius := by
    have hr0 : (0 : ENNReal) < (r : ENNReal) := by
      exact_mod_cast hρ
    exact hr0.trans_le hr
  have hOn : HasFPowerSeriesOnBall p.sum p 0 p.radius :=
    p.hasFPowerSeriesOnBall hrpos
  have heq : p.sum = (fun z : ℝ => ∑' n, c n * z ^ n) := by
    change FormalMultilinearSeries.ofScalarsSum c = _
    rw [FormalMultilinearSeries.ofScalarsSum_eq_tsum]
    funext z
    simp only [smul_eq_mul]
  rw [heq] at hOn
  exact hOn.hasFPowerSeriesAt.analyticAt

end
end PercLib.CriticalLRP.EvenMoment

namespace PercLib.CriticalLRP.EvenMoment

noncomputable section

/-- Positive-radius analyticity and the zero-neighbourhood inverse identity for
the reduced stable EGF and its integrated source. -/
theorem stable_reduced_analytic_package_of_bound {α C : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hC : 0 ≤ C)
    {B : ℕ → ℝ} (hB0 : B 0 = 1) (hB : ∀ p, |B p| ≤ C ^ p) :
    ∃ ρ : ℝ, 0 < ρ ∧
      AnalyticAt ℝ (fun z : ℝ => ∑' n, PowerSeries.coeff n
        (factorialSeries (remainderSeq (stableCoeff α B))) * z ^ n) 0 ∧
      AnalyticAt ℝ (fun z : ℝ => ∑' n, PowerSeries.coeff n
        (factorialSeries (integratedSourceSeq α B)) * z ^ n) 0 ∧
      ∀ z : ℝ, |z| < ρ →
        (1 + ∑' n, PowerSeries.coeff n
            (factorialSeries (remainderSeq (stableCoeff α B))) * z ^ n) *
          (1 - ∑' n, PowerSeries.coeff n
            (factorialSeries (integratedSourceSeq α B)) * z ^ n) = 1 := by
  obtain ⟨r, hr, hsums⟩ := stable_reduced_absSummable_of_bound hα hα2 hC hB0 hB
  let s : ℝ := r / 2
  have hs : 0 < s := div_pos hr (by norm_num)
  have hsr : |s| < r := by rw [abs_of_pos hs]; dsimp [s]; linarith
  have hAa : AnalyticAt ℝ (fun z : ℝ => ∑' n, PowerSeries.coeff n
      (factorialSeries (remainderSeq (stableCoeff α B))) * z ^ n) 0 :=
    analyticAt_tsum_zero_of_summable_weighted hs (hsums s hsr).1
  have hCa : AnalyticAt ℝ (fun z : ℝ => ∑' n, PowerSeries.coeff n
      (factorialSeries (integratedSourceSeq α B)) * z ^ n) 0 :=
    analyticAt_tsum_zero_of_summable_weighted hs (hsums s hsr).2
  obtain ⟨ρ, hρ, hinv⟩ := stable_reduced_local_inverse_of_bound hα hα2 hC hB0 hB
  exact ⟨ρ, hρ, hAa, hCa, hinv⟩

end
end PercLib.CriticalLRP.EvenMoment

#print axioms PercLib.CriticalLRP.EvenMoment.weighted_inverse_coeff_bound
#print axioms PercLib.CriticalLRP.EvenMoment.integratedSource_exists_contraction_radius
#print axioms PercLib.CriticalLRP.EvenMoment.stable_reduced_absSummable_of_bound
#print axioms PercLib.CriticalLRP.EvenMoment.one_add_tsum_mul_one_sub_tsum
#print axioms PercLib.CriticalLRP.EvenMoment.analyticAt_tsum_zero_of_summable_weighted
#print axioms PercLib.CriticalLRP.EvenMoment.stable_reduced_analytic_package_of_bound
