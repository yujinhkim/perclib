/-
Integration source:
`.ultramath/smx9xhkmx/m1/src/PercLib/CriticalLRP/Tightness/I213Final/Critical.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Remaining source/maths inputs stay explicit at their conditional scope.
-/

/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.
-/
module

public import PercLib.CriticalLRP.Tightness.I213Final.Blocks
public import PercLib.Percolation.Bond.ProfileRegularity

/-!
# I.2.13: passage to the uncut critical law
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I213Final

open PercLib.CriticalLRP Orchestration
open PercLib.CriticalLRP.FiniteVolume
open PercLib.Percolation.Bond

/-- Connection probabilities are left-continuous in the intensity at the actual
uncut critical parameter.  This is production's finite-box exhaustion theorem,
not an additional hypothesis. -/
theorem continuousWithinAt_twoPoint (M : SourceModelData) (x y : M.V) :
    ContinuousWithinAt (fun β : ℝ≥0 => M.twoPoint β x y)
      (Iic M.betaCrit) M.betaCrit := by
  have hmono : Monotone (fun β : ℝ≥0 => bernoulliEdgeProb M.kernel M.kernel_nonneg β) := by
    intro β γ hβγ e
    exact bernoulliEdgeProb_mono M.kernel M.kernel_nonneg hβγ e
  have hcont : ∀ e : Sym2 M.V,
      Continuous (fun β : ℝ≥0 => bernoulliEdgeProb M.kernel M.kernel_nonneg β e) := by
    intro e
    apply Continuous.subtype_mk
    simpa only [bernoulliEdgeProb_coe] using
      (show Continuous (fun β : ℝ≥0 =>
        (1 : ℝ) - Real.exp (-((β : ℝ) * M.kernel e))) by fun_prop)
  have hE := continuousWithinAt_tau_Iic hmono hcont x y M.betaCrit
  have hreal := (ENNReal.tendsto_toReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top (tau_le_one _ x y))).comp hE.tendsto
  have hreal0 : ContinuousWithinAt
      (fun β : ℝ≥0 =>
        (tau (bernoulliEdgeProb M.kernel M.kernel_nonneg β) x y).toReal)
      (Iic M.betaCrit) M.betaCrit := hreal
  have hreal' : ContinuousWithinAt
      (fun β : ℝ≥0 => (twoPointFunction M.kernel M.kernel_nonneg β x y).toReal)
      (Iic M.betaCrit) M.betaCrit := by
    simpa only [KernelPower.twoPointFunction_eq_tau] using hreal0
  simpa only [M.twoPointFunction_toReal] using hreal'

/-- The geometric-scale estimate transfers from every positive subcritical
intensity to the uncut critical law without loss in its coefficient. -/
theorem critical_pow_box_bound (M : SourceModelData) (L : ℕ) (A : ℝ)
    (hI : HierarchicalFinalBlockInput M L A) (hβc : 0 < M.betaCrit) (n : ℕ) :
    ∑ a ∈ box M.d (L ^ n), M.twoPoint M.betaCrit 0 a ≤
      (A * (L : ℝ) ^ ((M.d : ℝ) + M.α)) /
          ((M.betaCrit : ℝ) * (((L - 2) ^ M.d : ℕ) : ℝ)) *
        ((L : ℝ) ^ (n : ℝ)) ^ M.α := by
  classical
  let C : ℝ := A * (L : ℝ) ^ ((M.d : ℝ) + M.α)
  let F : ℝ := (((L - 2) ^ M.d : ℕ) : ℝ)
  let P : ℝ := ((L : ℝ) ^ (n : ℝ)) ^ M.α
  let f : ℝ≥0 → ℝ := fun β => ∑ a ∈ box M.d (L ^ n), M.twoPoint β 0 a
  let g : ℝ≥0 → ℝ := fun β => C / ((β : ℝ) * F) * P
  have hf : Tendsto f (𝓝[<] M.betaCrit) (𝓝 (f M.betaCrit)) := by
    dsimp [f]
    apply tendsto_finsetSum
    intro a _ha
    exact (continuousWithinAt_twoPoint M 0 a).tendsto.mono_left
      (nhdsWithin_mono _ Iio_subset_Iic_self)
  have hcoe : Tendsto (fun β : ℝ≥0 => (β : ℝ)) (𝓝[<] M.betaCrit)
      (𝓝 (M.betaCrit : ℝ)) :=
    NNReal.continuous_coe.continuousAt.mono_left nhdsWithin_le_nhds
  have hFposNat : 0 < (L - 2) ^ M.d := by
    have hL3 : 3 ≤ L := hI.1
    exact pow_pos (by omega) _
  have hFpos : 0 < F := by
    dsimp [F]
    exact_mod_cast hFposNat
  have hden : Tendsto (fun β : ℝ≥0 => (β : ℝ) * F) (𝓝[<] M.betaCrit)
      (𝓝 ((M.betaCrit : ℝ) * F)) := hcoe.mul tendsto_const_nhds
  have hdiv : Tendsto (fun β : ℝ≥0 => C / ((β : ℝ) * F)) (𝓝[<] M.betaCrit)
      (𝓝 (C / ((M.betaCrit : ℝ) * F))) :=
    tendsto_const_nhds.div hden
      (mul_ne_zero (NNReal.coe_ne_zero.mpr hβc.ne') hFpos.ne')
  have hg : Tendsto g (𝓝[<] M.betaCrit) (𝓝 (g M.betaCrit)) := by
    dsimp [g]
    exact hdiv.mul tendsto_const_nhds
  have hle : f ≤ᶠ[𝓝[<] M.betaCrit] g := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds hβc).filter_mono nhdsWithin_le_nhds] with β hβ hβ0
    dsimp [f, g, C, P]
    exact subcritical_pow_box_bound M L A hI β hβ0 hβ n
  have : NeBot (𝓝[<] M.betaCrit) := nhdsLT_neBot_of_exists_lt ⟨0, hβc⟩
  exact le_of_tendsto_of_tendsto hf hg hle

end PercLib.CriticalLRP.I213Final

set_option linter.hashCommand false
#print axioms PercLib.CriticalLRP.I213Final.continuousWithinAt_twoPoint
#print axioms PercLib.CriticalLRP.I213Final.critical_pow_box_bound
