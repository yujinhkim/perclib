/-
Integrated from `.ultramath/smx9k2mqq/m1` after coordinator source review
and strict compilation. This is PARTIAL stable-Green input, not a FULL
I.5.34 theorem or canonical-moment construction.
-/
/-
Stable Green representative and exact time-integration bounds for Lemma I.5.34.
This artifact does not assert the missing off-diagonal stable heat-kernel estimate.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.I535.Local
public import PercLib.CriticalLRP.LevyAnalysis.LevyMass

/-!
# Stable Green integration for Lemma I.5.34

The global almost-everywhere identity is obtained from production's compact-set
identity by sigma-compact exhaustion. The scalar integral theorem is the exact
split at `t = R^α` used to pass from the two standard stable heat-kernel bounds
to a Riesz potential bound. No heat-kernel estimate is assumed or asserted.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex Asymptotics
open scoped ENNReal NNReal Topology Pointwise BigOperators RealInnerProductSpace FourierTransform

namespace PercLib.CriticalLRP.Orchestration.I534StableGreen

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.LevyAnalysis
open PercLib.CriticalLRP.LevyAnalysis.I535
open PercLib.CriticalLRP.LevyAnalysis.I535.SourceSpace

variable {d : ℕ} (S : SourceNormData d)

/-- The real source-stable Green density is, globally almost everywhere, the
ordinary positive-time integral of the real transition representative. This
lifts production's compact-set statement without choosing new values on null
sets. -/
theorem stableGreenEReal_eq_integral_ae_global [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hd : α < (d : ℝ)) :
    stableGreenEReal S hα hα2 =ᵐ[volume]
      (fun x => ∫ t in Ioi (0 : ℝ),
        piInfETransitionReal S hα hα2 t x) := by
  rw [← volume.restrict_univ, ← iUnion_compactCovering]
  apply (ae_restrict_iUnion_iff _ _).2
  intro n
  exact stableGreenEReal_eq_integral_ae S hα hα2 hd
    (isCompact_compactCovering _ n)

/-- Exact positive-time integration of two stable majorants. Splitting at
`R^α` gives the Riesz exponent `α - d`: the small-time part uses
`t * R^(-d-α)` and the large-time part uses `t^(-d/α)`. This is only the scalar
integration step; the pointwise stable heat-kernel estimates remain separate. -/
theorem lintegral_Ioi_le_riesz_of_two_bounds {α A B R : ℝ}
    (hα : 0 < α) (hd : α < (d : ℝ)) (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 < R)
    (f : ℝ → ℝ≥0∞)
    (hnear : ∀ t ∈ Ioc (0 : ℝ) (R ^ α),
      f t ≤ ENNReal.ofReal (B * t * R ^ (-(d : ℝ) - α)))
    (hfar : ∀ t ∈ Ioi (R ^ α),
      f t ≤ ENNReal.ofReal (A * t ^ (-(d : ℝ) / α))) :
    (∫⁻ t in Ioi (0 : ℝ), f t) ≤
      ENNReal.ofReal ((B / 2 + α * A / ((d : ℝ) - α)) * R ^ (α - (d : ℝ))) := by
  have hT : 0 < R ^ α := Real.rpow_pos_of_pos hR _
  have hnearInt : (∫⁻ t in Ioc (0 : ℝ) (R ^ α), f t) ≤
      ENNReal.ofReal ((B / 2) * R ^ (α - (d : ℝ))) := by
    calc
      (∫⁻ t in Ioc (0 : ℝ) (R ^ α), f t) ≤
          ∫⁻ t in Ioc (0 : ℝ) (R ^ α),
            ENNReal.ofReal (B * t * R ^ (-(d : ℝ) - α)) := by
        exact setLIntegral_mono (by fun_prop) hnear
      _ = ENNReal.ofReal ((B / 2) * R ^ (α - (d : ℝ))) := by
        have hC : 0 ≤ B * R ^ (-(d : ℝ) - α) :=
          mul_nonneg hB (Real.rpow_nonneg hR.le _)
        have hpow : (R ^ α) ^ (2 : ℝ) * R ^ (-(d : ℝ) - α) =
            R ^ (α - (d : ℝ)) := by
          rw [← Real.rpow_mul hR.le, ← Real.rpow_add hR]
          congr 1
          ring
        calc
          (∫⁻ t in Ioc (0 : ℝ) (R ^ α),
              ENNReal.ofReal (B * t * R ^ (-(d : ℝ) - α))) =
              ∫⁻ t in Ioc (0 : ℝ) (R ^ α),
                ENNReal.ofReal (B * R ^ (-(d : ℝ) - α)) *
                  ENNReal.ofReal (t ^ (1 : ℝ)) := by
            apply setLIntegral_congr_fun measurableSet_Ioc
            intro t _ht
            dsimp only
            rw [show B * t * R ^ (-(d : ℝ) - α) =
              (B * R ^ (-(d : ℝ) - α)) * t by ring,
              ENNReal.ofReal_mul hC, Real.rpow_one]
          _ = ENNReal.ofReal (B * R ^ (-(d : ℝ) - α)) *
              (∫⁻ t in Ioc (0 : ℝ) (R ^ α), ENNReal.ofReal (t ^ (1 : ℝ))) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          _ = ENNReal.ofReal (B * R ^ (-(d : ℝ) - α)) *
              ENNReal.ofReal ((R ^ α) ^ ((1 : ℝ) + 1) / ((1 : ℝ) + 1)) := by
            rw [lintegral_Ioc_zero_rpow (by norm_num) hT.le]
          _ = ENNReal.ofReal ((B * R ^ (-(d : ℝ) - α)) *
              ((R ^ α) ^ ((1 : ℝ) + 1) / ((1 : ℝ) + 1))) := by
            rw [ENNReal.ofReal_mul hC]
          _ = ENNReal.ofReal ((B / 2) * R ^ (α - (d : ℝ))) := by
            congr 1
            calc
              (B * R ^ (-(d : ℝ) - α)) *
                  ((R ^ α) ^ ((1 : ℝ) + 1) / ((1 : ℝ) + 1)) =
                  (B / 2) * ((R ^ α) ^ (2 : ℝ) * R ^ (-(d : ℝ) - α)) := by
                norm_num
                ring
              _ = (B / 2) * R ^ (α - (d : ℝ)) := by rw [hpow]
  have hfarInt : (∫⁻ t in Ioi (R ^ α), f t) ≤
      ENNReal.ofReal ((α * A / ((d : ℝ) - α)) * R ^ (α - (d : ℝ))) := by
    calc
      (∫⁻ t in Ioi (R ^ α), f t) ≤
          ∫⁻ t in Ioi (R ^ α), ENNReal.ofReal (A * t ^ (-(d : ℝ) / α)) := by
        exact setLIntegral_mono (by fun_prop) hfar
      _ = ENNReal.ofReal ((α * A / ((d : ℝ) - α)) * R ^ (α - (d : ℝ))) := by
        rw [lintegral_Ioi_const_mul_rpow hA (by
          apply (div_lt_iff₀ hα).mpr
          linarith) hT]
        congr 1
        have hpow : (R ^ α) ^ (-(d : ℝ) / α + 1) = R ^ (α - (d : ℝ)) := by
          rw [← Real.rpow_mul hR.le]
          congr 1
          field_simp
          ring
        rw [hpow]
        have hdα : -(d : ℝ) + α ≠ 0 := by linarith
        field_simp [hα.ne', hdα]
        ring
  calc
    (∫⁻ t in Ioi (0 : ℝ), f t) =
        (∫⁻ t in Ioc (0 : ℝ) (R ^ α) ∪ Ioi (R ^ α), f t) := by
      rw [Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ R ^ α)]
    _ = (∫⁻ t in Ioc (0 : ℝ) (R ^ α), f t) +
        (∫⁻ t in Ioi (R ^ α), f t) := by
      rw [lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl)]
    _ ≤ ENNReal.ofReal ((B / 2) * R ^ (α - (d : ℝ))) +
        ENNReal.ofReal ((α * A / ((d : ℝ) - α)) * R ^ (α - (d : ℝ))) :=
      add_le_add hnearInt hfarInt
    _ = ENNReal.ofReal ((B / 2 + α * A / ((d : ℝ) - α)) *
        R ^ (α - (d : ℝ))) := by
      rw [← ENNReal.ofReal_add]
      · ring_nf
      · positivity
      · positivity

end PercLib.CriticalLRP.Orchestration.I534StableGreen

end
