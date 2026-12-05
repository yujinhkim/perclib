/-
Integration source:
Source overlay: `.ultramath/smx9xhkmx/m2/src/`.
Integrated Lean module: `.ultramath/smx9xhkmx/m2/Basic.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Remaining source/maths inputs stay explicit at their conditional scope.
-/

module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.LaplaceAE.StableMoment.FormalEGF.Basic
public import PercLib.CriticalLRP.Analysis.GyrationMoments.LaplaceAE.StableMoment.Basic
public import Mathlib.RingTheory.PowerSeries.Expand

/-! # Reduced factorial series for the stable I.5.14 recurrence -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open Filter Finset Set PowerSeries
open scoped Topology BigOperators PowerSeries

namespace PercLib.CriticalLRP.EvenMoment

open PercLib.CriticalLRP.I518

noncomputable section

/-- The EGF in the reduced variable `z = t²`. -/
noncomputable def factorialSeries (a : ℕ → ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun p => a p / ((2 * p).factorial : ℝ)

@[simp] theorem factorialSeries_coeff (a : ℕ → ℝ) (p : ℕ) :
    PowerSeries.coeff p (factorialSeries a) = a p / ((2 * p).factorial : ℝ) := by
  simp [factorialSeries]

/-- The unrestricted scalar trinomial sum, with exactly production's index ranges. -/
noncomputable def fullTriSum (A B : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
    triCoeff p a b (p - a - b) * A a * A b * B (p - a - b)

/-- The remainder sequence, with its constant coefficient removed. -/
def remainderSeq (a : ℕ → ℝ) (p : ℕ) : ℝ := if p = 0 then 0 else a p

@[simp] theorem remainderSeq_zero (a : ℕ → ℝ) : remainderSeq a 0 = 0 := by
  simp [remainderSeq]

@[simp] theorem remainderSeq_of_ne_zero {a : ℕ → ℝ} {p : ℕ} (hp : p ≠ 0) :
    remainderSeq a p = a p := by
  simp [remainderSeq, hp]

/-- The integrated source coefficients `c₀ = 0` and
`cₚ = α Bₚ / (2p-α)` for `p > 0`. -/
noncomputable def integratedSourceSeq (α : ℝ) (B : ℕ → ℝ) (p : ℕ) : ℝ :=
  if p = 0 then 0 else α * B p / (2 * (p : ℝ) - α)

/-- The reduced form of (I.5.24), after using `α (D-1) = 2z C' - α C`. -/
def reducedSeriesODE (α : ℝ) (A D : ℝ⟦X⟧) : Prop :=
  PowerSeries.C 2 * X * d⁄dX A + PowerSeries.C α * A + PowerSeries.C α =
    PowerSeries.C α * (1 + A) ^ 2 * D

/-- The exact relation between the source-ball series and its integral. -/
def reducedKernelRelation (α : ℝ) (C D : ℝ⟦X⟧) : Prop :=
  PowerSeries.C α * (D - 1) =
    PowerSeries.C 2 * X * d⁄dX C - PowerSeries.C α * C

/-- Expansion by `X²` recovers the existing even EGF. -/
theorem evenEGF_eq_expand_two_factorialSeries (a : ℕ → ℝ) :
    evenEGF a = PowerSeries.expand 2 (by omega) (factorialSeries a) := by
  ext n
  rw [PowerSeries.coeff_expand]
  by_cases h : 2 ∣ n
  · obtain ⟨p, rfl⟩ := h
    simp [evenEGF_coeff_two_mul]
  · have hn : ¬ Even n := by
      intro he
      exact h (even_iff_exists_two_mul.mp he)
    simp [evenEGF, hn, h]

/-- Expansion by two is injective on formal power series. -/
theorem expand_two_injective {F G : ℝ⟦X⟧}
    (h : PowerSeries.expand 2 (by omega) F = PowerSeries.expand 2 (by omega) G) : F = G := by
  ext p
  have hc := congrArg (PowerSeries.coeff (2 * p)) h
  simpa using hc

/-- The chain rule in the precise normalization needed for `t d/dt = 2z d/dz`. -/
theorem expand_two_reducedDerivative (F : ℝ⟦X⟧) :
    PowerSeries.expand 2 (by omega)
        (PowerSeries.C 2 * X * d⁄dX F) = X * d⁄dX (PowerSeries.expand 2 (by omega) F) := by
  conv_lhs => rw [PowerSeries.expand_apply]
  conv_rhs => rw [PowerSeries.expand_apply,
    PowerSeries.derivative_subst (PowerSeries.HasSubst.X_pow (by omega))]
  rw [show d⁄dX ((X : ℝ⟦X⟧) ^ 2) = PowerSeries.C 2 * X by
    simp [pow_two, Derivation.leibniz, smul_eq_mul, map_ofNat]
    ring]
  have hsub : PowerSeries.HasSubst ((X : ℝ⟦X⟧) ^ 2) :=
    PowerSeries.HasSubst.X_pow (by omega)
  rw [PowerSeries.subst_mul hsub, PowerSeries.subst_mul hsub]
  have hCtwo : (PowerSeries.C (2 : ℝ)).subst ((X : ℝ⟦X⟧) ^ 2) =
      PowerSeries.C 2 := by
    rw [PowerSeries.subst_C]
    rfl
  simp only [PowerSeries.subst_X hsub, hCtwo]
  ring

/-- Transport the reduced ODE and kernel relation to the production even-series ODE. -/
theorem seriesODE_of_reduced {α : ℝ} {a c B : ℕ → ℝ}
    (hODE : reducedSeriesODE α (factorialSeries a) (factorialSeries B))
    (hkernel : reducedKernelRelation α (factorialSeries c) (factorialSeries B)) :
    seriesODE α (evenEGF a) (evenEGF c) := by
  have hderivA := expand_two_reducedDerivative (factorialSeries a)
  have hderivC := expand_two_reducedDerivative (factorialSeries c)
  have he := congrArg (PowerSeries.expand 2 (by omega)) hODE
  have hk := congrArg (PowerSeries.expand 2 (by omega)) hkernel
  simp only [map_add] at he
  simp only [map_sub] at hk
  rw [hderivA] at he
  rw [hderivC] at hk
  simp only [map_mul, map_add, map_sub, map_pow, map_one, PowerSeries.expand_C] at he hk
  simp only [evenEGF_eq_expand_two_factorialSeries]
  have hd : X * d⁄dX (PowerSeries.expand 2 (by omega) (factorialSeries c)) -
      PowerSeries.C α * PowerSeries.expand 2 (by omega) (factorialSeries c) +
        PowerSeries.C α =
          PowerSeries.C α * PowerSeries.expand 2 (by omega) (factorialSeries B) := by
    rw [← hk]
    ring
  unfold seriesODE seriesDriver
  rw [hd, he]
  ring

end
end PercLib.CriticalLRP.EvenMoment

#print axioms PercLib.CriticalLRP.EvenMoment.seriesODE_of_reduced
