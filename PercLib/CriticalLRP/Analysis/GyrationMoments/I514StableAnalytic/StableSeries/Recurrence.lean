/-
Integration source:
Source overlay: `.ultramath/smx9xhkmx/m2/src/`.
Integrated Lean module: `.ultramath/smx9xhkmx/m2/Recurrence.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Remaining source/maths inputs stay explicit at their conditional scope.
-/

module

public import
  PercLib.CriticalLRP.Analysis.GyrationMoments.I514StableAnalytic.StableSeries.Basic

/-! # The stable recurrence is the reduced series ODE -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open Filter Finset Set PowerSeries
open scoped Topology BigOperators PowerSeries

namespace PercLib.CriticalLRP.EvenMoment

open PercLib.CriticalLRP.Analysis
open PercLib.CriticalLRP.I518

noncomputable section

/-- At positive order the two omitted trinomial terms are the only difference
between the unrestricted and source sums. -/
theorem fullTriSum_eq_stableTriSum_add {A B : ℕ → ℝ} {p : ℕ} (hp : 1 ≤ p) :
    fullTriSum A B p = stableTriSum A B p + 2 * (A 0 * A p * B 0) := by
  let t : ℕ → ℕ → ℝ := fun a b =>
    triCoeff p a b (p - a - b) * A a * A b * B (p - a - b)
  let e₁ : ℕ → ℕ → ℝ := fun a b => if a = p then t a b else 0
  let e₂ : ℕ → ℕ → ℝ := fun a b => if b = p then t a b else 0
  have hdecomp : fullTriSum A B p = stableTriSum A B p +
      (∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a), e₁ a b) +
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a), e₂ a b := by
    calc
      fullTriSum A B p = ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
          ((if a = p ∨ b = p then 0 else t a b) + e₁ a b + e₂ a b) := by
        unfold fullTriSum
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        by_cases hap : a = p
        · subst a
          have hb0 : b = 0 := by
            have := Finset.mem_range.mp hb
            omega
          subst b
          have hp0 : p ≠ 0 := by omega
          have hp0' : 0 ≠ p := Ne.symm hp0
          simp [e₁, e₂, t, hp0']
        · by_cases hbp : b = p
          · subst b
            have ha0 : a = 0 := by
              have ha' := Finset.mem_range.mp ha
              have hb' := Finset.mem_range.mp hb
              omega
            subst a
            have hp0 : p ≠ 0 := by omega
            have hp0' : 0 ≠ p := Ne.symm hp0
            simp [e₁, e₂, t, hap]
          · simp [e₁, e₂, t, hap, hbp]
      _ = _ := by
        unfold stableTriSum
        simp only [Finset.sum_add_distrib]
        rfl
  have he₁ : (∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a), e₁ a b) =
      A 0 * A p * B 0 := by
    have ht : triCoeff p p 0 0 = 1 := by
      simp [triCoeff, Nat.factorial_ne_zero]
    rw [Finset.sum_eq_single p]
    · simp [e₁, t, ht, mul_comm]
    · intro a ha hane
      apply Finset.sum_eq_zero
      intro b hb
      simp [e₁, hane]
    · intro hpnot
      exact (hpnot (Finset.mem_range.mpr (by omega))).elim
  have he₂ : (∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a), e₂ a b) =
      A 0 * A p * B 0 := by
    have ht : triCoeff p 0 p 0 = 1 := by
      simp [triCoeff, Nat.factorial_ne_zero]
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single p]
      · simp [e₂, t, ht]
      · intro b hb hne
        simp [e₂, hne]
      · intro hpnot
        exact (hpnot (Finset.mem_range.mpr (by omega))).elim
    · intro a ha hane
      apply Finset.sum_eq_zero
      intro b hb
      have hbp : b ≠ p := by
        have ha' := Finset.mem_range.mp ha
        have hb' := Finset.mem_range.mp hb
        omega
      simp [e₂, hbp]
    · intro h0not
      exact (h0not (Finset.mem_range.mpr (by omega))).elim
  rw [hdecomp, he₁, he₂]
  ring

/-- Removing the constant coefficient recovers a factorial series whose input
has constant value one. -/
theorem one_add_factorialSeries_remainderSeq {A : ℕ → ℝ} (hA0 : A 0 = 1) :
    1 + factorialSeries (remainderSeq A) = factorialSeries A := by
  ext p
  cases p with
  | zero =>
    simp only [map_add, PowerSeries.coeff_zero_one, factorialSeries_coeff,
      remainderSeq_zero, Nat.mul_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_zero, hA0]
  | succ p => simp [remainderSeq]

/-- Cauchy products use ordinary range sums instead of antidiagonals. -/
theorem coeff_mul_range (F G : ℝ⟦X⟧) (p : ℕ) :
    PowerSeries.coeff p (F * G) =
      ∑ a ∈ Finset.range (p + 1), PowerSeries.coeff a F * PowerSeries.coeff (p - a) G := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => PowerSeries.coeff a F * PowerSeries.coeff b G) p]

/-- Cauchy products of reduced factorial series use ordinary nested range sums. -/
theorem coeff_factorialSeries_mul (A B : ℕ → ℝ) (p : ℕ) :
    PowerSeries.coeff p (factorialSeries A * factorialSeries B) =
      ∑ a ∈ Finset.range (p + 1),
        (A a / ((2 * a).factorial : ℝ)) * (B (p - a) / ((2 * (p - a)).factorial : ℝ)) := by
  rw [coeff_mul_range]
  simp only [factorialSeries_coeff]

/-- Coefficients of the reduced ODE right-hand side are the unrestricted
scalar trinomial sum, with the exact factorial normalization. -/
theorem coeff_reduced_rhs {α : ℝ} {A B : ℕ → ℝ} (hA0 : A 0 = 1) (p : ℕ) :
    PowerSeries.coeff p (PowerSeries.C α *
      (1 + factorialSeries (remainderSeq A)) ^ 2 * factorialSeries B) =
        α * fullTriSum A B p / ((2 * p).factorial : ℝ) := by
  rw [one_add_factorialSeries_remainderSeq hA0, mul_assoc, PowerSeries.coeff_C_mul]
  simp only [pow_two]
  rw [mul_assoc]
  rw [coeff_mul_range (F := factorialSeries A)
    (G := factorialSeries A * factorialSeries B) (p := p)]
  simp_rw [coeff_mul_range (F := factorialSeries A) (G := factorialSeries B)]
  simp only [factorialSeries_coeff]
  unfold fullTriSum triCoeff
  rw [Finset.mul_sum, mul_div_assoc, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply congrArg (fun x : ℝ => α * x)
  have ha_range : a < p + 1 := Finset.mem_range.mp ha
  have har : p - a + 1 = p + 1 - a := by omega
  rw [har, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  have ha' : a ≤ p := by
    have := Finset.mem_range.mp ha
    omega
  have hb' : b ≤ p - a := by
    have := Finset.mem_range.mp hb
    omega
  have hfact : (((2 * p).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have hfa : (((2 * a).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have hfb : (((2 * b).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have hfc : (((2 * (p - a - b)).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hfact, hfa, hfb, hfc]


/-- The left reduced-ODE coefficient at order zero. -/
theorem coeff_reduced_lhs_zero (α : ℝ) (a : ℕ → ℝ) :
    PowerSeries.coeff 0 (PowerSeries.C 2 * X * d⁄dX (factorialSeries (remainderSeq a)) +
      PowerSeries.C α * factorialSeries (remainderSeq a) + PowerSeries.C α) = α := by
  simp [mul_assoc, factorialSeries, remainderSeq]

/-- The left reduced-ODE coefficient at a positive order. -/
theorem coeff_reduced_lhs_succ (α : ℝ) (a : ℕ → ℝ) (p : ℕ) :
    PowerSeries.coeff (p + 1) (PowerSeries.C 2 * X * d⁄dX (factorialSeries (remainderSeq a)) +
      PowerSeries.C α * factorialSeries (remainderSeq a) + PowerSeries.C α) =
        (2 * ((p + 1 : ℕ) : ℝ) + α) * a (p + 1) / ((2 * (p + 1)).factorial : ℝ) := by
  simp [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
    factorialSeries_coeff, remainderSeq]
  ring

/-- Production's trinomial recurrence is precisely the reduced series ODE. -/
theorem reducedSeriesODE_stableCoeff {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    {B : ℕ → ℝ} (hB0 : B 0 = 1) :
    reducedSeriesODE α (factorialSeries (remainderSeq (stableCoeff α B)))
      (factorialSeries B) := by
  unfold reducedSeriesODE
  ext p
  cases p with
  | zero =>
      rw [coeff_reduced_lhs_zero, coeff_reduced_rhs (stableCoeff_zero α B)]
      simp [fullTriSum, triCoeff, hB0]
  | succ p =>
      have hp : 1 ≤ p + 1 := Nat.succ_pos p
      rw [coeff_reduced_lhs_succ, coeff_reduced_rhs (stableCoeff_zero α B),
        fullTriSum_eq_stableTriSum_add hp]
      simp only [stableCoeff_zero, hB0, one_mul]
      have hden : 0 < 2 * ((p + 1 : ℕ) : ℝ) - α := by
        have hq : (1 : ℝ) ≤ (p + 1 : ℕ) := by exact_mod_cast hp
        linarith
      have hrec := stableCoeff_recurrence α B hp
      have hrec' : α * stableTriSum (stableCoeff α B) B (p + 1) =
          (2 * ((p + 1 : ℕ) : ℝ) - α) * stableCoeff α B (p + 1) := by
        rw [hrec]
        field_simp [hden.ne']
      have hfact : (((2 * (p + 1)).factorial : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hfact]
      nlinarith [hrec']

/-- The zero coefficient of the reduced kernel relation. -/
theorem coeff_reduced_kernel_lhs_zero (α : ℝ) (B : ℕ → ℝ) :
    PowerSeries.coeff 0 (PowerSeries.C α * (factorialSeries B - 1)) = α * (B 0 - 1) := by
  simp [factorialSeries]

/-- The positive coefficient of the reduced kernel relation. -/
theorem coeff_reduced_kernel_lhs_succ (α : ℝ) (B : ℕ → ℝ) (p : ℕ) :
    PowerSeries.coeff (p + 1) (PowerSeries.C α * (factorialSeries B - 1)) =
      α * B (p + 1) / ((2 * (p + 1)).factorial : ℝ) := by
  simp [factorialSeries_coeff, mul_div_assoc]

/-- The right-hand coefficient of the reduced kernel relation at order zero. -/
theorem coeff_reduced_kernel_rhs_zero (α : ℝ) (c : ℕ → ℝ) :
    PowerSeries.coeff 0 (PowerSeries.C 2 * X * d⁄dX (factorialSeries c) -
      PowerSeries.C α * factorialSeries c) = -α * c 0 := by
  simp [mul_assoc, factorialSeries]

/-- The right-hand coefficient of the reduced kernel relation at positive order. -/
theorem coeff_reduced_kernel_rhs_succ (α : ℝ) (c : ℕ → ℝ) (p : ℕ) :
    PowerSeries.coeff (p + 1) (PowerSeries.C 2 * X * d⁄dX (factorialSeries c) -
      PowerSeries.C α * factorialSeries c) =
        (2 * ((p + 1 : ℕ) : ℝ) - α) * c (p + 1) / ((2 * (p + 1)).factorial : ℝ) := by
  simp [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
    factorialSeries_coeff]
  ring

/-- The explicitly integrated source coefficients satisfy the reduced kernel relation. -/
theorem reducedKernelRelation_integratedSource {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    {B : ℕ → ℝ} (hB0 : B 0 = 1) :
    reducedKernelRelation α (factorialSeries (integratedSourceSeq α B)) (factorialSeries B) := by
  unfold reducedKernelRelation
  ext p
  cases p with
  | zero =>
      rw [coeff_reduced_kernel_lhs_zero, coeff_reduced_kernel_rhs_zero]
      simp [integratedSourceSeq, hB0]
  | succ p =>
      rw [coeff_reduced_kernel_lhs_succ, coeff_reduced_kernel_rhs_succ]
      simp only [integratedSourceSeq, Nat.succ_ne_zero, ↓reduceIte]
      have hden : 0 < 2 * ((p + 1 : ℕ) : ℝ) - α := by
        have hq : (1 : ℝ) ≤ (p + 1 : ℕ) := by
          exact_mod_cast Nat.succ_pos p
        linarith
      have hfact : (((2 * (p + 1)).factorial : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hden.ne', hfact]

/-- The exact recurrence-to-seriesODE bridge, with the source's explicit `C`. -/
theorem stableCoeff_seriesODE {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    {B : ℕ → ℝ} (hB0 : B 0 = 1) :
    seriesODE α (evenEGF (remainderSeq (stableCoeff α B)))
      (evenEGF (integratedSourceSeq α B)) := by
  exact seriesODE_of_reduced (reducedSeriesODE_stableCoeff hα hα2 hB0)
    (reducedKernelRelation_integratedSource hα hα2 hB0)

/-- The stable coefficient EGF has the source inverse as a formal identity. -/
theorem stableCoeff_evenEGF_inverse {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    {B : ℕ → ℝ} (hB0 : B 0 = 1) :
    (1 + evenEGF (remainderSeq (stableCoeff α B))) *
      (1 - evenEGF (integratedSourceSeq α B)) = 1 := by
  exact evenEGF_inverse_of_seriesODE_of_alpha_lt_two hα2
    (remainderSeq_zero _) (by simp [integratedSourceSeq])
    (stableCoeff_seriesODE hα hα2 hB0)

#print axioms PercLib.CriticalLRP.EvenMoment.reducedSeriesODE_stableCoeff
#print axioms PercLib.CriticalLRP.EvenMoment.reducedKernelRelation_integratedSource
#print axioms PercLib.CriticalLRP.EvenMoment.stableCoeff_seriesODE
#print axioms PercLib.CriticalLRP.EvenMoment.stableCoeff_evenEGF_inverse

end
end PercLib.CriticalLRP.EvenMoment

#print axioms PercLib.CriticalLRP.EvenMoment.fullTriSum_eq_stableTriSum_add
#print axioms PercLib.CriticalLRP.EvenMoment.coeff_reduced_rhs
