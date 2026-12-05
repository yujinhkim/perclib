/-
Reviewed completed partial package from smx9ymoo4; named inputs remain explicit.
No FULL-row promotion is claimed by this migration comment.
-/

/-
Source: Hutchcroft, *Critical long-range percolation I: High effective
 dimension*, Proposition I.5.14 and its proof, especially the trinomial
 recurrence preceding (I.5.24) and the integrated source series following it.

Scope: algebraic/measure-theoretic coefficient normalization only.  This file
 neither reproves the stable moment induction nor asserts any HD+ predecessor.
 The directional homogeneity identifies the coefficient family used at a
 rescaled direction; the zero-direction formulas make every degenerate value
 explicit.  All source-ball integrals use the production unit-volume source
 norm ball and the production `SourceModelData.α`.
-/

module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I514StableAnalytic.SourceAssembly

/-! # Directional positivity and homogeneity for the stable I.5.14 coefficients -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Topology BigOperators ENNReal NNReal

namespace PercLib.CriticalLRP.EvenMoment

open PercLib.CriticalLRP
open PercLib.CriticalLRP.Analysis
open PercLib.CriticalLRP.I518
open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.Orchestration.M2

noncomputable section

/-- Scaling the direction scales its source-ball even moment by `t^(2c)`.
No positivity or smallness of `t` is needed. -/
theorem sourceBallPow_smul_direction (M : SourceModelData) (t : ℝ)
    (u : Fin M.d → ℝ) (c : ℕ) :
    SourceModelData.sourceBallPow M (t • u) c =
      t ^ (2 * c) * SourceModelData.sourceBallPow M u c := by
  unfold SourceModelData.sourceBallPow
  have hdot : ∀ y : Fin M.d → ℝ, M2.dot y (t • u) = t * M2.dot y u := by
    intro y
    unfold M2.dot
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [hdot, mul_pow]
  rw [MeasureTheory.integral_const_mul]

/-- The stable trinomial sum has exactly homogeneity degree `2p`.  Only the
strictly lower coefficient values are needed, matching the defining recursion. -/
theorem stableTriSum_smul_of_lt {A A' B B' : ℕ → ℝ} (t : ℝ) {p : ℕ}
    (hA : ∀ a, a < p → A' a = t ^ (2 * a) * A a)
    (hB : ∀ c, B' c = t ^ (2 * c) * B c) :
    stableTriSum A' B' p = t ^ (2 * p) * stableTriSum A B p := by
  unfold stableTriSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  by_cases hab : a = p ∨ b = p
  · simp [hab]
  · have ha' : a < p := by
      have ha_range := Finset.mem_range.mp ha
      omega
    have hb' : b < p := by
      have ha_range := Finset.mem_range.mp ha
      have hb_range := Finset.mem_range.mp hb
      omega
    simp only [hab, hA a ha', hA b hb', hB]
    have hpow : t ^ (2 * a) * t ^ (2 * b) * t ^ (2 * (p - a - b)) =
        t ^ (2 * p) := by
      rw [← pow_add, ← pow_add]
      congr 1
      have ha_range := Finset.mem_range.mp ha
      have hb_range := Finset.mem_range.mp hb
      omega
    calc
      triCoeff p a b (p - a - b) * (t ^ (2 * a) * A a) *
          (t ^ (2 * b) * A b) * (t ^ (2 * (p - a - b)) * B (p - a - b)) =
        (t ^ (2 * a) * t ^ (2 * b) * t ^ (2 * (p - a - b))) *
          (triCoeff p a b (p - a - b) * A a * A b * B (p - a - b)) := by ring
      _ = t ^ (2 * p) *
          (triCoeff p a b (p - a - b) * A a * A b * B (p - a - b)) := by rw [hpow]

/-- The complete stable coefficient recursion is homogeneous of degree `2p`
under `B' c = t^(2c) B c`.  In particular, this is an equality with the actual
recursive `stableCoeff`, not with an arbitrary sequence satisfying ratios. -/
theorem stableCoeff_smul {α : ℝ} {B B' : ℕ → ℝ} (t : ℝ)
    (hB : ∀ c, B' c = t ^ (2 * c) * B c) (p : ℕ) :
    stableCoeff α B' p = t ^ (2 * p) * stableCoeff α B p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
      cases p with
      | zero => simp
      | succ p =>
          rw [stableCoeff_succ α B' p, stableCoeff_succ α B p]
          have htri : stableTriSum (stableCoeff α B') B' (p + 1) =
              t ^ (2 * (p + 1)) * stableTriSum (stableCoeff α B) B (p + 1) :=
            stableTriSum_smul_of_lt t (fun a ha => ih a ha) hB
          rw [htri]
          ring

/-- At the actual normalized source, rescaling the direction rescales the
`p`-th stable coefficient by precisely `t^(2p)`. -/
theorem stableCoeff_smul_direction (M : SourceModelData) (t : ℝ)
    (u : Fin M.d → ℝ) (p : ℕ) :
    stableCoeff M.α (SourceModelData.sourceBallPow M (t • u)) p =
      t ^ (2 * p) * stableCoeff M.α (SourceModelData.sourceBallPow M u) p := by
  exact stableCoeff_smul t (fun c => sourceBallPow_smul_direction M t u c) p

/-- The integrated source coefficients have the same exact homogeneity. -/
theorem integratedSourceSeq_smul {α : ℝ} {B B' : ℕ → ℝ} (t : ℝ)
    (hB : ∀ c, B' c = t ^ (2 * c) * B c) (p : ℕ) :
    integratedSourceSeq α B' p = t ^ (2 * p) * integratedSourceSeq α B p := by
  by_cases hp : p = 0
  · simp [integratedSourceSeq, hp]
  · simp only [integratedSourceSeq, hp, ↓reduceIte, hB]
    ring

/-- The full stable even generating series at direction `t • u` is the series
at direction `u` evaluated at scalar `t * z`.  This is a pointwise `tsum`
identity; positive-radius convergence is provided separately by
`stable_source_even_analytic_package`. -/
theorem stableCoeff_evenTsum_smul_direction (M : SourceModelData) (t z : ℝ)
    (u : Fin M.d → ℝ) :
    (∑' p, (stableCoeff M.α (SourceModelData.sourceBallPow M (t • u)) p /
      ((2 * p).factorial : ℝ)) * (z ^ 2) ^ p) =
    ∑' p, (stableCoeff M.α (SourceModelData.sourceBallPow M u) p /
      ((2 * p).factorial : ℝ)) * ((t * z) ^ 2) ^ p := by
  apply tsum_congr
  intro p
  rw [stableCoeff_smul_direction]
  simp only [mul_pow, pow_mul]
  ring

/-- The integrated source even generating series obeys the identical change of
variables, with its actual coefficient `α Bₚ / (2p-α)` and zero constant term. -/
theorem integratedSourceSeq_evenTsum_smul_direction (M : SourceModelData) (t z : ℝ)
    (u : Fin M.d → ℝ) :
    (∑' p, (integratedSourceSeq M.α
      (SourceModelData.sourceBallPow M (t • u)) p /
      ((2 * p).factorial : ℝ)) * (z ^ 2) ^ p) =
    ∑' p, (integratedSourceSeq M.α (SourceModelData.sourceBallPow M u) p /
      ((2 * p).factorial : ℝ)) * ((t * z) ^ 2) ^ p := by
  apply tsum_congr
  intro p
  rw [integratedSourceSeq_smul t (fun c => sourceBallPow_smul_direction M t u c) p]
  simp only [mul_pow, pow_mul]
  ring

/-- Every positive-order source-ball moment in the zero direction vanishes;
order zero is the unit volume of the actual source ball. -/
theorem sourceBallPow_zero_direction (M : SourceModelData) (c : ℕ) :
    SourceModelData.sourceBallPow M (0 : Fin M.d → ℝ) c =
      if c = 0 then 1 else 0 := by
  by_cases hc : c = 0
  · subst c
    simp [I514.sourceBallPow_zero]
  · have h := sourceBallPow_smul_direction M (0 : ℝ) (0 : Fin M.d → ℝ) c
    simpa [hc] using h

/-- The stable coefficients in the zero direction are `A₀ = 1` and `Aₚ = 0`
for `p > 0`, including the radius-independent algebraic values. -/
theorem stableCoeff_zero_direction (M : SourceModelData) (p : ℕ) :
    stableCoeff M.α (SourceModelData.sourceBallPow M (0 : Fin M.d → ℝ)) p =
      if p = 0 then 1 else 0 := by
  by_cases hp : p = 0
  · subst p
    simp
  · have h := stableCoeff_smul_direction M (0 : ℝ) (0 : Fin M.d → ℝ) p
    simpa [hp] using h

/-- The integrated source coefficients are strictly positive at every positive
order whenever the source-ball moments are strictly positive. -/
theorem integratedSourceSeq_pos {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    {B : ℕ → ℝ} (hB : ∀ c, 0 < B c) {p : ℕ} (hp : 1 ≤ p) :
    0 < integratedSourceSeq α B p := by
  simp only [integratedSourceSeq, show p ≠ 0 by omega, ↓reduceIte]
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  exact div_pos (mul_pos hα (hB p)) (by nlinarith)

/-- Strict positivity of the actual integrated source coefficients for a
nonzero direction in the stable regime. -/
theorem integratedSourceSeq_source_pos (M : SourceModelData)
    {u : Fin M.d → ℝ} (hu : u ≠ 0) (hα2 : M.α < 2) {p : ℕ} (hp : 1 ≤ p) :
    0 < integratedSourceSeq M.α (SourceModelData.sourceBallPow M u) p :=
  integratedSourceSeq_pos M.hα hα2
    (fun c => SourceModelData.sourceBallPow_pos M hu c) hp

/-- In the zero direction every integrated source coefficient vanishes,
including its conventionally zero constant term. -/
theorem integratedSourceSeq_zero_direction (M : SourceModelData) (p : ℕ) :
    integratedSourceSeq M.α
      (SourceModelData.sourceBallPow M (0 : Fin M.d → ℝ)) p = 0 := by
  by_cases hp : p = 0
  · simp [integratedSourceSeq, hp]
  · simp [integratedSourceSeq, sourceBallPow_zero_direction, hp]

end

end PercLib.CriticalLRP.EvenMoment

#print axioms PercLib.CriticalLRP.EvenMoment.sourceBallPow_smul_direction
#print axioms PercLib.CriticalLRP.EvenMoment.stableTriSum_smul_of_lt
#print axioms PercLib.CriticalLRP.EvenMoment.stableCoeff_smul
#print axioms PercLib.CriticalLRP.EvenMoment.stableCoeff_smul_direction
#print axioms PercLib.CriticalLRP.EvenMoment.integratedSourceSeq_smul
#print axioms PercLib.CriticalLRP.EvenMoment.stableCoeff_evenTsum_smul_direction
#print axioms PercLib.CriticalLRP.EvenMoment.integratedSourceSeq_evenTsum_smul_direction
#print axioms PercLib.CriticalLRP.EvenMoment.sourceBallPow_zero_direction
#print axioms PercLib.CriticalLRP.EvenMoment.stableCoeff_zero_direction
#print axioms PercLib.CriticalLRP.EvenMoment.integratedSourceSeq_pos
#print axioms PercLib.CriticalLRP.EvenMoment.integratedSourceSeq_source_pos
#print axioms PercLib.CriticalLRP.EvenMoment.integratedSourceSeq_zero_direction
