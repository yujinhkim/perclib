/-
Integration source:
`.ultramath/smx9xhkmx/m1/src/PercLib/CriticalLRP/Tightness/I213Final/Blocks.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Remaining source/maths inputs stay explicit at their conditional scope.
-/

/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.
-/
module

public import PercLib.CriticalLRP.Tightness.I213Final.Defs

/-!
# I.2.13: from excellent blocks to geometric-scale box bounds
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I213Final

open PercLib.CriticalLRP Orchestration
open PercLib.CriticalLRP.FiniteVolume

/-- The real-power identity used to cancel the lower interior-copy count. -/
theorem scale_cancellation (L A b d α : ℝ) (hL : 0 < L) (n : ℕ) :
    (A / b * L ^ ((d + α) * ((n : ℝ) + 1))) / L ^ (d * (n : ℝ)) =
      (A * L ^ (d + α)) / b * (L ^ (n : ℝ)) ^ α := by
  have hsub : L ^ (((d + α) * ((n : ℝ) + 1)) - d * (n : ℝ)) =
      L ^ ((d + α) * ((n : ℝ) + 1)) / L ^ (d * (n : ℝ)) :=
    Real.rpow_sub hL _ _
  have hexp : ((d + α) * ((n : ℝ) + 1)) - d * (n : ℝ) =
      (d + α) + (n : ℝ) * α := by ring
  calc
    (A / b * L ^ ((d + α) * ((n : ℝ) + 1))) / L ^ (d * (n : ℝ)) =
        (A / b) * (L ^ ((d + α) * ((n : ℝ) + 1)) / L ^ (d * (n : ℝ))) := by
      ring
    _ = (A / b) * (L ^ ((d + α) + (n : ℝ) * α)) := by rw [← hsub, hexp]
    _ = (A * L ^ (d + α)) / b * (L ^ (n : ℝ)) ^ α := by
      rw [Real.rpow_add hL, Real.rpow_mul hL.le]
      ring

/-- At every geometric scale, the final block predecessor gives the
subcritical box estimate.  The interior-copy factor `(L-2)^d` is retained
exactly, as in the final display of [76, proof of Theorem 1.1]. -/
theorem subcritical_pow_box_bound (M : SourceModelData) (L : ℕ) (A : ℝ)
    (hI : HierarchicalFinalBlockInput M L A) (β : ℝ≥0)
    (hβ : 0 < β) (hβc : β < M.betaCrit) (n : ℕ) :
    ∑ a ∈ box M.d (L ^ n), M.twoPoint β 0 a ≤
      (A * (L : ℝ) ^ ((M.d : ℝ) + M.α)) /
          ((β : ℝ) * (((L - 2) ^ M.d : ℕ) : ℝ)) *
        ((L : ℝ) ^ (n : ℝ)) ^ M.α := by
  classical
  obtain ⟨B, hlow, hupp⟩ := hI.2.2 β hβ hβc n
  let S : ℝ := ∑ a ∈ box M.d (L ^ n), M.twoPoint β 0 a
  let T : ℝ := ∑ x ∈ B, ∑ y ∈ B, M.twoPoint β x y
  let F : ℝ := (((L - 2) ^ M.d : ℕ) : ℝ)
  let Q : ℝ := ((L ^ (M.d * n) : ℕ) : ℝ)
  have hL3 : 3 ≤ L := hI.1
  have hFposNat : 0 < (L - 2) ^ M.d := pow_pos (by omega) _
  have hFpos : 0 < F := by
    dsimp [F]
    exact_mod_cast hFposNat
  have hQposNat : 0 < L ^ (M.d * n) := pow_pos (by omega) _
  have hQpos : 0 < Q := by
    dsimp [Q]
    exact_mod_cast hQposNat
  have hlow' : (F * Q) * S ≤ T := by
    dsimp [F, Q, S, T]
    rw [← Nat.cast_mul]
    exact hlow
  have hTQ : T ≤ A / (β : ℝ) * (L : ℝ) ^
      (((M.d : ℝ) + M.α) * ((n : ℝ) + 1)) := hupp
  have hmain : S ≤ (A / (β : ℝ) * (L : ℝ) ^
      (((M.d : ℝ) + M.α) * ((n : ℝ) + 1))) / (F * Q) := by
    exact (le_div_iff₀ (mul_pos hFpos hQpos)).2
      (by simpa [mul_comm] using hlow'.trans hTQ)
  have hcancel : (A / (β : ℝ) * (L : ℝ) ^
      (((M.d : ℝ) + M.α) * ((n : ℝ) + 1))) / (F * Q) =
      (A * (L : ℝ) ^ ((M.d : ℝ) + M.α)) / ((β : ℝ) * F) *
        ((L : ℝ) ^ (n : ℝ)) ^ M.α := by
    calc
      (A / (β : ℝ) * (L : ℝ) ^
          (((M.d : ℝ) + M.α) * ((n : ℝ) + 1))) / (F * Q) =
          ((A / (β : ℝ) * (L : ℝ) ^
            (((M.d : ℝ) + M.α) * ((n : ℝ) + 1))) / Q) / F := by ring
      _ = ((A * (L : ℝ) ^ ((M.d : ℝ) + M.α)) / (β : ℝ) *
          ((L : ℝ) ^ (n : ℝ)) ^ M.α) / F := by
        congr 1
        dsimp [Q]
        rw [Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_mul]
        exact scale_cancellation (L : ℝ) A (β : ℝ) (M.d : ℝ) M.α
          (by exact_mod_cast (show 0 < L by omega)) n
      _ = (A * (L : ℝ) ^ ((M.d : ℝ) + M.α)) / ((β : ℝ) * F) *
          ((L : ℝ) ^ (n : ℝ)) ^ M.α := by ring
  exact hmain.trans_eq hcancel

end PercLib.CriticalLRP.I213Final

set_option linter.hashCommand false
#print axioms PercLib.CriticalLRP.I213Final.scale_cancellation
#print axioms PercLib.CriticalLRP.I213Final.subcritical_pow_box_bound
