/-
Integration source:
`.ultramath/smx9xhkmx/m1/src/PercLib/CriticalLRP/Tightness/I213Final/Interpolation.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Remaining source/maths inputs stay explicit at their conditional scope.
-/

/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.
-/
module

public import PercLib.CriticalLRP.Tightness.I213Final.Critical

/-!
# I.2.13: interpolation between geometric scales
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I213Final

open PercLib.CriticalLRP Orchestration
open PercLib.CriticalLRP.FiniteVolume

/-- Every positive integer box radius is covered by the next `L`-adic scale.
The only interpolation loss is the explicit factor `L^α`. -/
theorem critical_nat_box_bound (M : SourceModelData) (L : ℕ) (A : ℝ)
    (hI : HierarchicalFinalBlockInput M L A) (hβc : 0 < M.betaCrit)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ a ∈ box M.d n, M.twoPoint M.betaCrit 0 a ≤
      (A * (L : ℝ) ^ ((M.d : ℝ) + M.α) * (L : ℝ) ^ M.α) /
        ((M.betaCrit : ℝ) * (((L - 2) ^ M.d : ℕ) : ℝ)) *
          (n : ℝ) ^ M.α := by
  classical
  have hL1nat : 1 < L := by have := hI.1; omega
  have hL1 : (1 : ℝ) < (L : ℝ) := by exact_mod_cast hL1nat
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := by positivity
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  obtain ⟨k, hkn, hnk⟩ := exists_nat_pow_near
    (x := (n : ℝ)) (y := (L : ℝ)) (by exact_mod_cast hn) hL1
  have hnbox : n ≤ L ^ (k + 1) := by exact_mod_cast hnk.le
  have hsub : box M.d n ⊆ box M.d (L ^ (k + 1)) := box_mono hnbox
  have hstep : ∑ a ∈ box M.d n, M.twoPoint M.betaCrit 0 a ≤
      ∑ a ∈ box M.d (L ^ (k + 1)), M.twoPoint M.betaCrit 0 a :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun a _ _ => M.twoPoint_nonneg M.betaCrit 0 a)
  have hscale := critical_pow_box_bound M L A hI hβc (k + 1)
  have hLn : (L : ℝ) ^ (k + 1) ≤ (L : ℝ) * (n : ℝ) := by
    calc
      (L : ℝ) ^ (k + 1) = (L : ℝ) ^ k * (L : ℝ) := pow_succ _ _
      _ ≤ (n : ℝ) * (L : ℝ) := mul_le_mul_of_nonneg_right hkn hL0
      _ = (L : ℝ) * (n : ℝ) := mul_comm _ _
  have hpow : (((L : ℝ) ^ (k + 1)) : ℝ) ^ M.α ≤
      ((L : ℝ) * (n : ℝ)) ^ M.α :=
    Real.rpow_le_rpow (by positivity) hLn M.hα.le
  have hmul : ((L : ℝ) * (n : ℝ)) ^ M.α =
      (L : ℝ) ^ M.α * (n : ℝ) ^ M.α := Real.mul_rpow hL0 hn0
  have hcoef : 0 ≤ (A * (L : ℝ) ^ ((M.d : ℝ) + M.α)) /
      ((M.betaCrit : ℝ) * (((L - 2) ^ M.d : ℕ) : ℝ)) := by
    have hA : 0 < A := hI.2.1
    have hFposNat : 0 < (L - 2) ^ M.d := by
      have hL3 : 3 ≤ L := hI.1
      exact pow_pos (by omega) _
    have hFpos : 0 < ((((L - 2) ^ M.d : ℕ) : ℝ)) := by exact_mod_cast hFposNat
    positivity
  calc
    ∑ a ∈ box M.d n, M.twoPoint M.betaCrit 0 a ≤
        ∑ a ∈ box M.d (L ^ (k + 1)), M.twoPoint M.betaCrit 0 a := hstep
    _ ≤ (A * (L : ℝ) ^ ((M.d : ℝ) + M.α)) /
        ((M.betaCrit : ℝ) * (((L - 2) ^ M.d : ℕ) : ℝ)) *
          ((L : ℝ) ^ (((k + 1 : ℕ) : ℝ))) ^ M.α := hscale
    _ = (A * (L : ℝ) ^ ((M.d : ℝ) + M.α)) /
        ((M.betaCrit : ℝ) * (((L - 2) ^ M.d : ℕ) : ℝ)) *
          (((L : ℝ) ^ (k + 1)) : ℝ) ^ M.α := by
      rw [Real.rpow_natCast]
    _ ≤ (A * (L : ℝ) ^ ((M.d : ℝ) + M.α)) /
        ((M.betaCrit : ℝ) * (((L - 2) ^ M.d : ℕ) : ℝ)) *
          ((L : ℝ) * (n : ℝ)) ^ M.α := mul_le_mul_of_nonneg_left hpow hcoef
    _ = (A * (L : ℝ) ^ ((M.d : ℝ) + M.α) * (L : ℝ) ^ M.α) /
        ((M.betaCrit : ℝ) * (((L - 2) ^ M.d : ℕ) : ℝ)) *
          (n : ℝ) ^ M.α := by rw [hmul]; ring

end PercLib.CriticalLRP.I213Final

set_option linter.hashCommand false
#print axioms PercLib.CriticalLRP.I213Final.critical_nat_box_bound
