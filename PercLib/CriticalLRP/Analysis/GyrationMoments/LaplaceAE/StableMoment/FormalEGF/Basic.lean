/-
Integrated from member packet `smx9gn1vj/m1` after coordinator source review
and independent strict compilation. The full member-relative source mapping is
retained in this batch's integration documentation. This is PARTIAL support,
not a FULL numbered-row promotion.
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# The formal exponential-generating-function equation in Proposition I.5.14

Source: T. Hutchcroft, *Critical long-range percolation I: High effective dimension*,
arXiv:2508.18807v1, (I.5.24) on pp. 76--77.

This module treats only the scalar formal-series part of the stable (`α < 2`)
branch of Proposition I.5.14. `seriesDriver` is `t C' - α C + α`, and `seriesODE`
is the displayed equation for the remainder `A(t) = ∑_{p≥1} A_{2p}t^{2p}/(2p)!`.
We prove that `(1+A)(1-C)=1` gives a solution and that the zero-constant-term
solution is unique at every nonresonant degree. Resonant degrees are allowed when
both candidates vanish there; this includes even series in the actual range
`0 < α < 2`. There is no percolation or convergence assertion in this file.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open Finset PowerSeries
open scoped BigOperators PowerSeries

namespace PercLib.CriticalLRP.EvenMoment

noncomputable section

/-- The right-hand driver `t C' - α C + α` as a formal power series. -/
noncomputable def seriesDriver (α : ℝ) (C : ℝ⟦X⟧) : ℝ⟦X⟧ :=
  X * d⁄dX C - PowerSeries.C α * C + PowerSeries.C α

/-- The formal exponential-generating-function ODE (I.5.24), written for the
remainder `A`, whose constant term is zero. -/
def seriesODE (α : ℝ) (A C : ℝ⟦X⟧) : Prop :=
  X * d⁄dX A + PowerSeries.C α * A + PowerSeries.C α =
    (1 + A) ^ 2 * seriesDriver α C

/-- The exponential generating series supported at even powers:
`evenEGF a = ∑_p a_p X^(2p) / (2p)!` formally. -/
noncomputable def evenEGF (a : ℕ → ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n => if Even n then a (n / 2) / (n.factorial : ℝ) else 0

@[simp] theorem evenEGF_coeff_of_odd (a : ℕ → ℝ) {n : ℕ} (hn : Odd n) :
    PowerSeries.coeff n (evenEGF a) = 0 := by
  have hne : ¬Even n := Nat.not_even_iff_odd.mpr hn
  simp [evenEGF, hne]

/-- The constant term is the zeroth coefficient of the input sequence. -/
theorem evenEGF_constantCoeff (a : ℕ → ℝ) :
    PowerSeries.constantCoeff (evenEGF a) = a 0 := by
  simp [evenEGF]

/-- Coefficients at even powers, with the exact factorial normalization. -/
theorem evenEGF_coeff_two_mul (a : ℕ → ℝ) (p : ℕ) :
    PowerSeries.coeff (2 * p) (evenEGF a) = a p / ((2 * p).factorial : ℝ) := by
  have he : Even (2 * p) := even_two_mul p
  simp [evenEGF, he]

/-- A coefficient of a product depends on the leading coefficient of the left
factor and only the constant coefficient of the right factor when all lower
coefficients of the left factor vanish. -/
theorem coeff_mul_of_left_coeff_eq_zero_lt {D Q : ℝ⟦X⟧} {n : ℕ}
    (hD : ∀ k, k < n → PowerSeries.coeff k D = 0) :
    PowerSeries.coeff n (D * Q) = PowerSeries.coeff n D * PowerSeries.coeff 0 Q := by
  classical
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (n, 0)]
  · rintro ⟨a, b⟩ hab hne
    have hsum : a + b = n := Finset.mem_antidiagonal.mp hab
    by_cases ha : a < n
    · rw [hD a ha, zero_mul]
    · have han : a = n := by omega
      have hb0 : b = 0 := by omega
      exfalso
      apply hne
      apply Prod.ext <;> assumption
  · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- The scalar part of the candidate-solution calculation. -/
theorem inverse_series_scalar_identity (α : ℝ) {A C : ℝ⟦X⟧}
    (hinv : (1 + A) * (1 - C) = 1) :
    PowerSeries.C α * A + PowerSeries.C α =
      (1 + A) ^ 2 * (-PowerSeries.C α * C + PowerSeries.C α) := by
  have hs : (1 + A) ^ 2 * (1 - C) = 1 + A := by
    calc
      (1 + A) ^ 2 * (1 - C) = (1 + A) * ((1 + A) * (1 - C)) := by ring
      _ = (1 + A) * 1 := by rw [hinv]
      _ = 1 + A := mul_one _
  calc
    PowerSeries.C α * A + PowerSeries.C α = PowerSeries.C α * (1 + A) := by ring
    _ = PowerSeries.C α * ((1 + A) ^ 2 * (1 - C)) := by rw [hs]
    _ = (1 + A) ^ 2 * (-PowerSeries.C α * C + PowerSeries.C α) := by ring

/-- **The candidate EGF solves the formal ODE.** If `1+A = (1-C)⁻¹`, expressed
without denominators by `(1+A)(1-C)=1`, then `A` satisfies (I.5.24). -/
theorem seriesODE_of_inverse (α : ℝ) {A C : ℝ⟦X⟧}
    (hinv : (1 + A) * (1 - C) = 1) : seriesODE α A C := by
  have hd0 := congrArg (fun q : ℝ⟦X⟧ => d⁄dX q) hinv
  have hd : (1 - C) * d⁄dX A = (1 + A) * d⁄dX C := by
    simp only [Derivation.leibniz, map_add, map_sub,
      PowerSeries.derivative_one, zero_add] at hd0
    linear_combination hd0
  have hscaled : X * d⁄dX A = (1 + A) ^ 2 * (X * d⁄dX C) := by
    calc
      X * d⁄dX A = ((1 + A) * (1 - C)) * (X * d⁄dX A) := by rw [hinv, one_mul]
      _ = (1 + A) * X * ((1 - C) * d⁄dX A) := by ring
      _ = (1 + A) * X * ((1 + A) * d⁄dX C) := by rw [hd]
      _ = (1 + A) ^ 2 * (X * d⁄dX C) := by ring
  have hs := inverse_series_scalar_identity α hinv
  unfold seriesODE seriesDriver
  calc
    X * d⁄dX A + PowerSeries.C α * A + PowerSeries.C α =
        X * d⁄dX A + (PowerSeries.C α * A + PowerSeries.C α) := by ring
    _ = (1 + A) ^ 2 * (X * d⁄dX C) +
        (1 + A) ^ 2 * (-PowerSeries.C α * C + PowerSeries.C α) := by rw [hscaled, hs]
    _ = (1 + A) ^ 2 * (X * d⁄dX C - PowerSeries.C α * C + PowerSeries.C α) := by ring

/-- Coefficients of two ODE left-hand sides differ by `(n+α)` times the
coefficient difference at every positive degree `n`. -/
theorem coeff_seriesLHS_sub {α : ℝ} {A₁ A₂ : ℝ⟦X⟧} {n : ℕ} (hn : 0 < n) :
    PowerSeries.coeff n (X * d⁄dX A₁ + PowerSeries.C α * A₁ + PowerSeries.C α) -
      PowerSeries.coeff n (X * d⁄dX A₂ + PowerSeries.C α * A₂ + PowerSeries.C α) =
    ((n : ℝ) + α) * (PowerSeries.coeff n A₁ - PowerSeries.coeff n A₂) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
    PowerSeries.coeff_C, PowerSeries.coeff_C_mul, Nat.succ_ne_zero, ↓reduceIte, add_zero]
  push_cast
  ring

/-- Given equality below `n`, ODE right-hand sides differ at `n` by exactly
`2α` times the coefficient difference. -/
theorem coeff_seriesRHS_sub_of_eq_lt {α : ℝ} {A₁ A₂ C : ℝ⟦X⟧} {n : ℕ}
    (hA₁0 : PowerSeries.coeff 0 A₁ = 0) (hA₂0 : PowerSeries.coeff 0 A₂ = 0)
    (hC0 : PowerSeries.coeff 0 C = 0)
    (hlt : ∀ k, k < n → PowerSeries.coeff k A₁ = PowerSeries.coeff k A₂) :
    PowerSeries.coeff n ((1 + A₁) ^ 2 * seriesDriver α C) -
      PowerSeries.coeff n ((1 + A₂) ^ 2 * seriesDriver α C) =
    2 * α * (PowerSeries.coeff n A₁ - PowerSeries.coeff n A₂) := by
  let D : ℝ⟦X⟧ := A₁ - A₂
  let Q : ℝ⟦X⟧ := (2 + A₁ + A₂) * seriesDriver α C
  have hD : ∀ k, k < n → PowerSeries.coeff k D = 0 := by
    intro k hk
    simp [D, hlt k hk]
  calc
    PowerSeries.coeff n ((1 + A₁) ^ 2 * seriesDriver α C) -
        PowerSeries.coeff n ((1 + A₂) ^ 2 * seriesDriver α C) =
      PowerSeries.coeff n (D * Q) := by
        rw [← map_sub]
        congr 1
        simp only [D, Q]
        ring
    _ = PowerSeries.coeff n D * PowerSeries.coeff 0 Q := coeff_mul_of_left_coeff_eq_zero_lt hD
    _ = 2 * α * (PowerSeries.coeff n A₁ - PowerSeries.coeff n A₂) := by
      have hA₁c : PowerSeries.constantCoeff A₁ = 0 := by
        rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      have hA₂c : PowerSeries.constantCoeff A₂ = 0 := by
        rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      have hCc : PowerSeries.constantCoeff C = 0 := by
        rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      have htwo : PowerSeries.constantCoeff (2 : ℝ⟦X⟧) = 2 := by
        exact map_natCast PowerSeries.constantCoeff 2
      have hQ0 : PowerSeries.coeff 0 Q = 2 * α := by
        simp [Q, seriesDriver, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          hA₁c, hA₂c, hCc, htwo]
      simp [D, hQ0]
      ring

/-- **Uniqueness for the formal EGF equation.** Two zero-constant-term solutions
with the same `C` coincide. At a positive resonant degree `n = α` we require
only that both solutions have coefficient zero there. Even stable series satisfy
this odd-degree condition vacuously, and even positive degrees are nonresonant
when `α < 2`. -/
theorem seriesODE_unique {α : ℝ} {A₁ A₂ C : ℝ⟦X⟧}
    (hA₁0 : PowerSeries.constantCoeff A₁ = 0)
    (hA₂0 : PowerSeries.constantCoeff A₂ = 0)
    (hC0 : PowerSeries.constantCoeff C = 0)
    (hres : ∀ n : ℕ, 0 < n → (n : ℝ) = α →
      PowerSeries.coeff n A₁ = 0 ∧ PowerSeries.coeff n A₂ = 0)
    (h₁ : seriesODE α A₁ C) (h₂ : seriesODE α A₂ C) : A₁ = A₂ := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      by_cases hn : 0 < n
      · have hlt : ∀ k, k < n → PowerSeries.coeff k A₁ = PowerSeries.coeff k A₂ :=
          fun k hk => ih k hk
        have hc₁ := congrArg (PowerSeries.coeff n) h₁
        have hc₂ := congrArg (PowerSeries.coeff n) h₂
        have hl := coeff_seriesLHS_sub (α := α) (A₁ := A₁) (A₂ := A₂) hn
        have hr := coeff_seriesRHS_sub_of_eq_lt (α := α) (C := C)
          (by simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hA₁0)
          (by simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hA₂0)
          (by simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hC0) hlt
        have heq : ((n : ℝ) - α) *
            (PowerSeries.coeff n A₁ - PowerSeries.coeff n A₂) = 0 := by
          rw [show PowerSeries.coeff n
              (X * d⁄dX A₁ + PowerSeries.C α * A₁ + PowerSeries.C α) =
              PowerSeries.coeff n ((1 + A₁) ^ 2 * seriesDriver α C) from hc₁] at hl
          rw [show PowerSeries.coeff n
              (X * d⁄dX A₂ + PowerSeries.C α * A₂ + PowerSeries.C α) =
              PowerSeries.coeff n ((1 + A₂) ^ 2 * seriesDriver α C) from hc₂] at hl
          rw [hr] at hl
          nlinarith [hl]
        by_cases hna : (n : ℝ) = α
        · exact (hres n hn hna).1.trans (hres n hn hna).2.symm
        · have hnz : (n : ℝ) - α ≠ 0 := sub_ne_zero.mpr hna
          exact sub_eq_zero.mp (mul_eq_zero.mp heq |>.resolve_left hnz)
      · have hz : n = 0 := Nat.eq_zero_of_not_pos hn
        subst n
        simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hA₁0, hA₂0]

/-- A series with zero odd coefficients is fixed by `X ↦ -X`. -/
theorem rescale_neg_one_eq_self_of_odd_coeff {C : ℝ⟦X⟧}
    (hodd : ∀ n : ℕ, Odd n → PowerSeries.coeff n C = 0) :
    PowerSeries.rescale (-1 : ℝ) C = C := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_rescale]
  rcases Nat.even_or_odd n with he | ho
  · rw [he.neg_one_pow, one_mul]
  · rw [ho.neg_one_pow, hodd n ho, mul_zero]

/-- The zero-constant-term remainder of `(1-C)⁻¹`. -/
noncomputable def inverseRemainder (C : ℝ⟦X⟧) : ℝ⟦X⟧ := (1 - C)⁻¹ - 1

/-- The candidate inverse has zero constant term when `C` has zero constant term. -/
theorem inverseRemainder_constantCoeff {C : ℝ⟦X⟧}
    (hC0 : PowerSeries.constantCoeff C = 0) :
    PowerSeries.constantCoeff (inverseRemainder C) = 0 := by
  simp [inverseRemainder, PowerSeries.constantCoeff_inv, hC0]

/-- The candidate inverse satisfies the denominator-free inverse identity. -/
theorem inverseRemainder_inverse {C : ℝ⟦X⟧}
    (hC0 : PowerSeries.constantCoeff C = 0) :
    (1 + inverseRemainder C) * (1 - C) = 1 := by
  have hne : PowerSeries.constantCoeff (1 - C) ≠ 0 := by simp [hC0]
  have h := PowerSeries.inv_mul_cancel (1 - C) hne
  unfold inverseRemainder
  convert h using 1
  ring

/-- Parity passes to the inverse-series remainder. -/
theorem rescale_inverseRemainder {C : ℝ⟦X⟧}
    (hC0 : PowerSeries.constantCoeff C = 0)
    (hodd : ∀ n : ℕ, Odd n → PowerSeries.coeff n C = 0) :
    PowerSeries.rescale (-1 : ℝ) (inverseRemainder C) = inverseRemainder C := by
  have hne : PowerSeries.constantCoeff (1 - C) ≠ 0 := by simp [hC0]
  have hCfix : PowerSeries.rescale (-1 : ℝ) C = C :=
    rescale_neg_one_eq_self_of_odd_coeff hodd
  have hCfix1 : PowerSeries.rescale (-1 : ℝ) (1 - C) = 1 - C := by
    rw [map_sub, map_one, hCfix]
  have hr0 := PowerSeries.inv_mul_cancel (1 - C) hne
  have hr := congrArg (fun q : ℝ⟦X⟧ => PowerSeries.rescale (-1 : ℝ) q) hr0
  simp only [map_mul, map_one, hCfix1] at hr
  have hSfix : PowerSeries.rescale (-1 : ℝ) (1 - C)⁻¹ = (1 - C)⁻¹ := by
    symm
    apply (PowerSeries.inv_eq_iff_mul_eq_one hne).mpr
    simpa [mul_comm] using hr
  unfold inverseRemainder
  rw [map_sub, map_one, hSfix]

/-- The inverse-series remainder has zero odd coefficients. -/
theorem inverseRemainder_coeff_of_odd {C : ℝ⟦X⟧}
    (hC0 : PowerSeries.constantCoeff C = 0)
    (hCodd : ∀ n : ℕ, Odd n → PowerSeries.coeff n C = 0)
    {n : ℕ} (hn : Odd n) : PowerSeries.coeff n (inverseRemainder C) = 0 := by
  have hfix := rescale_inverseRemainder hC0 hCodd
  have heq := congrArg (fun q : ℝ⟦X⟧ => PowerSeries.coeff n q) hfix
  have heq' : -PowerSeries.coeff n (inverseRemainder C) =
      PowerSeries.coeff n (inverseRemainder C) := by
    simpa [PowerSeries.coeff_rescale, hn.neg_one_pow] using heq
  linarith

/-- **The all-`p` formal EGF identity for an even solution of (I.5.24).**
The source series `A` and `C` have zero constant and odd coefficients. Outside
odd degrees we impose nonresonance; this is precisely what the stable range
requires. The conclusion is the displayed EGF formula, written without
using division by a series whose convergence is not at issue here. -/
theorem egf_inverse_of_seriesODE {α : ℝ} {A C : ℝ⟦X⟧}
    (hA0 : PowerSeries.constantCoeff A = 0)
    (hC0 : PowerSeries.constantCoeff C = 0)
    (hAodd : ∀ n : ℕ, Odd n → PowerSeries.coeff n A = 0)
    (hCodd : ∀ n : ℕ, Odd n → PowerSeries.coeff n C = 0)
    (hnonres : ∀ n : ℕ, 0 < n → Even n → (n : ℝ) ≠ α)
    (hODE : seriesODE α A C) :
    (1 + A) * (1 - C) = 1 := by
  let B := inverseRemainder C
  have hB0 : PowerSeries.constantCoeff B = 0 := inverseRemainder_constantCoeff hC0
  have hBodd : ∀ n : ℕ, Odd n → PowerSeries.coeff n B = 0 :=
    fun _ hn => inverseRemainder_coeff_of_odd hC0 hCodd hn
  have hBinv : (1 + B) * (1 - C) = 1 := inverseRemainder_inverse hC0
  have hBODE : seriesODE α B C := seriesODE_of_inverse α hBinv
  have hres : ∀ n : ℕ, 0 < n → (n : ℝ) = α →
      PowerSeries.coeff n A = 0 ∧ PowerSeries.coeff n B = 0 := by
    intro n hn hna
    rcases Nat.even_or_odd n with he | ho
    · exact (hnonres n hn he hna).elim
    · exact ⟨hAodd n ho, hBodd n ho⟩
  have hAB : A = B := seriesODE_unique hA0 hB0 hC0 hres hODE hBODE
  rw [hAB]
  exact hBinv

/-- **Stable-range corollary.** For `α < 2`, every positive even degree is
nonresonant, so no excluded value `α = 1` is needed in the EGF conclusion. -/
theorem egf_inverse_of_seriesODE_of_alpha_lt_two {α : ℝ} {A C : ℝ⟦X⟧}
    (hα : α < 2)
    (hA0 : PowerSeries.constantCoeff A = 0)
    (hC0 : PowerSeries.constantCoeff C = 0)
    (hAodd : ∀ n : ℕ, Odd n → PowerSeries.coeff n A = 0)
    (hCodd : ∀ n : ℕ, Odd n → PowerSeries.coeff n C = 0)
    (hODE : seriesODE α A C) :
    (1 + A) * (1 - C) = 1 := by
  apply egf_inverse_of_seriesODE hA0 hC0 hAodd hCodd _ hODE
  intro n hn he hna
  have htwo : 2 ≤ n := by
    obtain ⟨k, rfl⟩ := he
    omega
  have htwoR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast htwo
  linarith

/-- The EGF conclusion with the source's explicit even-power and factorial
normalization. Here `a 0 = c 0 = 0`, so `1 + evenEGF a` and `1 - evenEGF c`
are respectively the full moment EGF and its proposed reciprocal. -/
theorem evenEGF_inverse_of_seriesODE_of_alpha_lt_two {α : ℝ} {a c : ℕ → ℝ}
    (hα : α < 2) (ha0 : a 0 = 0) (hc0 : c 0 = 0)
    (hODE : seriesODE α (evenEGF a) (evenEGF c)) :
    (1 + evenEGF a) * (1 - evenEGF c) = 1 := by
  apply egf_inverse_of_seriesODE_of_alpha_lt_two hα
  · exact (evenEGF_constantCoeff a).trans ha0
  · exact (evenEGF_constantCoeff c).trans hc0
  · exact fun _ hn => evenEGF_coeff_of_odd a hn
  · exact fun _ hn => evenEGF_coeff_of_odd c hn
  · exact hODE

end
end PercLib.CriticalLRP.EvenMoment

#print axioms PercLib.CriticalLRP.EvenMoment.coeff_mul_of_left_coeff_eq_zero_lt
#print axioms PercLib.CriticalLRP.EvenMoment.seriesODE_of_inverse
#print axioms PercLib.CriticalLRP.EvenMoment.coeff_seriesRHS_sub_of_eq_lt
#print axioms PercLib.CriticalLRP.EvenMoment.seriesODE_unique
#print axioms PercLib.CriticalLRP.EvenMoment.egf_inverse_of_seriesODE
#print axioms PercLib.CriticalLRP.EvenMoment.egf_inverse_of_seriesODE_of_alpha_lt_two
#print axioms PercLib.CriticalLRP.EvenMoment.evenEGF_inverse_of_seriesODE_of_alpha_lt_two
