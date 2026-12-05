/-
Integration source: `.ultramath/smx9xhkmx/m5/src/I529M5/Bounds.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Remaining source/maths inputs stay explicit at their conditional scope.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I529.Riemann.Defs

/-! # Signed envelope and local Lipschitz bounds for I.5.29 bridge products -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open scoped BigOperators Topology

namespace PercLib.CriticalLRP.I529

/-- A common envelope for all factors gives a signed envelope for the full
product. This is valid for the empty product and for signed factors. -/
theorem abs_realMonomialEval_le {d : ℕ} (m : Multiset (Fin d → ℝ))
    (C B : ℝ) (hC : 0 ≤ C) (hB : 1 ≤ B)
    (hu : ∀ u ∈ m, dirWeight u ≤ C) (y : Fin d → ℝ) (hy : ‖y‖ ≤ B) :
    |realMonomialEval m y| ≤ (C * B) ^ m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons u m ih =>
      have huy : dirWeight u ≤ C := hu u (by simp)
      have hum : ∀ v ∈ m, dirWeight v ≤ C := by
        intro v hv
        exact hu v (by simp [hv])
      have htail := ih hum
      have hB0 : 0 ≤ B := zero_le_one.trans hB
      have hlin : |realLinear u y| ≤ C * B := by
        calc
          |realLinear u y| ≤ dirWeight u * ‖y‖ := abs_realLinear_le u y
          _ ≤ C * B := mul_le_mul huy hy (norm_nonneg _) hC
      simp only [realMonomialEval_cons, Multiset.card_cons]
      rw [abs_mul]
      calc
        |realLinear u y| * |realMonomialEval m y|
            ≤ (C * B) * (C * B) ^ m.card := by
              exact mul_le_mul hlin htail (abs_nonneg _) (mul_nonneg hC hB0)
        _ = (C * B) ^ (m.card + 1) := by rw [pow_succ]; ring

/-- The sharp local bound: on a common bounded ball, a degree-`c` signed
product is Lipschitz with radial factor `B^(c-1)`. The zero-degree case is
proved separately, so no negative or truncated exponent enters the proof. -/
theorem abs_realMonomialEval_sub_le {d : ℕ} (m : Multiset (Fin d → ℝ))
    (C B : ℝ) (hC : 0 ≤ C) (hB : 1 ≤ B)
    (hu : ∀ u ∈ m, dirWeight u ≤ C) (y z : Fin d → ℝ)
    (hy : ‖y‖ ≤ B) (hz : ‖z‖ ≤ B) :
    |realMonomialEval m y - realMonomialEval m z| ≤
      (m.card : ℝ) * C ^ m.card * B ^ (m.card - 1) * ‖y - z‖ := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons u m ih =>
      have huy : dirWeight u ≤ C := hu u (by simp)
      have hum : ∀ v ∈ m, dirWeight v ≤ C := by
        intro v hv
        exact hu v (by simp [hv])
      have hB0 : 0 ≤ B := zero_le_one.trans hB
      have hD : 0 ≤ ‖y - z‖ := norm_nonneg _
      have hlinZ : |realLinear u z| ≤ C * B := by
        calc
          |realLinear u z| ≤ dirWeight u * ‖z‖ := abs_realLinear_le u z
          _ ≤ C * B := mul_le_mul huy hz (norm_nonneg _) hC
      have hlinD : |realLinear u y - realLinear u z| ≤ C * ‖y - z‖ := by
        have heq : realLinear u y - realLinear u z = realLinear u (y - z) := by
          simp only [realLinear, Pi.sub_apply, sub_mul]
          rw [Finset.sum_sub_distrib]
        rw [heq]
        calc
          |realLinear u (y - z)| ≤ dirWeight u * ‖y - z‖ := abs_realLinear_le u (y - z)
          _ ≤ C * ‖y - z‖ := mul_le_mul_of_nonneg_right huy hD
      have henv := abs_realMonomialEval_le m C B hC hB hum y hy
      by_cases hm : m = 0
      · subst m
        simpa using hlinD
      · have hk : 1 ≤ m.card := Multiset.card_pos.mpr hm
        have htail := ih hum
        have hpow : B * B ^ (m.card - 1) = B ^ m.card := by
          calc
            B * B ^ (m.card - 1) = B ^ (m.card - 1) * B := mul_comm _ _
            _ = B ^ (m.card - 1 + 1) := (pow_succ _ _).symm
            _ = B ^ m.card := by rw [Nat.sub_add_cancel hk]
        simp only [realMonomialEval_cons, Multiset.card_cons, Nat.add_sub_cancel]
        have hdecomp : realLinear u y * realMonomialEval m y -
            realLinear u z * realMonomialEval m z =
            (realLinear u y - realLinear u z) * realMonomialEval m y +
              realLinear u z * (realMonomialEval m y - realMonomialEval m z) := by ring
        rw [hdecomp]
        calc
          |(realLinear u y - realLinear u z) * realMonomialEval m y +
              realLinear u z * (realMonomialEval m y - realMonomialEval m z)|
              ≤ |realLinear u y - realLinear u z| * |realMonomialEval m y| +
                |realLinear u z| * |realMonomialEval m y - realMonomialEval m z| := by
                    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
          _ ≤ (C * ‖y - z‖) * (C * B) ^ m.card +
                (C * B) * ((m.card : ℝ) * C ^ m.card *
                  B ^ (m.card - 1) * ‖y - z‖) := by
                    apply add_le_add
                    · exact mul_le_mul hlinD henv (abs_nonneg _)
                        (mul_nonneg hC hD)
                    · exact mul_le_mul hlinZ htail (abs_nonneg _)
                        (mul_nonneg hC hB0)
          _ = ((m.card + 1 : ℕ) : ℝ) * C ^ (m.card + 1) *
                B ^ m.card * ‖y - z‖ := by
              rw [mul_pow]
              calc
                _ = C ^ (m.card + 1) * B ^ m.card * ‖y - z‖ +
                    (m.card : ℝ) * C ^ (m.card + 1) *
                      (B * B ^ (m.card - 1)) * ‖y - z‖ := by ring
                _ = _ := by rw [hpow]; push_cast; ring

end PercLib.CriticalLRP.I529

#print axioms PercLib.CriticalLRP.I529.abs_realMonomialEval_le
#print axioms PercLib.CriticalLRP.I529.abs_realMonomialEval_sub_le
