/-
Integrated from `.ultramath/smx9fpg1a/m8/I115RegularizationCapstone.lean` after
independent strict coordinator compilation of the full dependency chain at
base 02feb43807cc159ad3ae2fb37bae8b8dfab7a480.
-/
/-
Independent capstone for the exact scale regularization in Theorem I.1.15 of
T. Hutchcroft, *Critical long-range percolation I*, arXiv:2508.18807v1.

The homeomorphic scale and exact pair are imported as proved modules.  This
file checks the only remaining generic integration step: the original bounded
measurable slowly varying positive factor supplies regular-variation data for
its scale, whose exact homeomorphic regularization in turn supplies the whole
bounded mutually inverse pair interface used by the final model assembly.
No `1 < 2α` or other dimension restriction is added.
-/
module

public import PercLib.CriticalLRP.Analysis.CriticalDimension.ExactScale.Defs
public import PercLib.CriticalLRP.Analysis.CriticalDimension.ExactBoundedPair.Main

/-!
# Exact critical-dimensional regularization

Construction of the complete bounded mutually inverse pair from the
homeomorphic positive-index scale.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology

namespace PercLib.CriticalLRP.CriticalDimension

open PercLib.CriticalLRP Orchestration Analysis
open PercLib.CriticalLRP.Analysis.ExactScale

set_option autoImplicit false

/-- **Complete exact regularization interface.** This is the generic
construction input required by the Case-2 moment/tail capstone.  It is now a
conclusion from the reviewed homeomorphism and exact-pair modules, rather than
an assumption about the desired slowly varying functions. -/
theorem exists_exact_regularization (A : ℝ → ℝ) {α : ℝ}
    (hα : 0 < α) (hAbdd : BoundedFun A) (hAmeas : Measurable A)
    (hAslow : SlowlyVaryingAtTop A) (hApos : ∀ r : ℝ, 0 < A r) :
    ∃ Anew Astar : ℝ → ℝ,
      BoundedFun Anew ∧ BoundedFun Astar ∧
      Measurable Anew ∧ Measurable Astar ∧
      SlowlyVaryingAtTop Anew ∧ SlowlyVaryingAtTop Astar ∧
      (∀ r : ℝ, 0 < Anew r) ∧ (∀ n : ℝ, 0 < Astar n) ∧
      Tendsto (fun r : ℝ => scaleMap α Anew r / scaleMap α A r)
        atTop (𝓝 1) ∧
      MutuallyInverse α Anew Astar ∧
      Tendsto (invScaleMap α Astar) atTop atTop := by
  have hscaleMeas : Measurable (scaleMap α A) := hAmeas.mul (by fun_prop)
  have hscaleRV : RegularlyVaryingAtTop (scaleMap α A) (2 * α) := by
    have h := hAslow.mul (regularlyVaryingAtTop_rpow (2 * α))
    change RegularlyVaryingAtTop (fun r => A r * r ^ (2 * α)) (2 * α)
    simpa only [zero_add] using h
  have hscalePos : ∀ᶠ r in atTop, 0 < scaleMap α A r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact mul_pos (hApos r) (Real.rpow_pos_of_pos hr (2 * α))
  let D : RVPosData (scaleMap α A) (2 * α) :=
    RVPosData.of (mul_pos (by norm_num) hα) hscaleMeas hscaleRV hscalePos
  let G : ℝ ≃o ℝ := D.exactScaleOrderIso
  have hG0 : G 0 = 0 := by
    simpa only [G, RVPosData.exactScaleOrderIso_apply] using D.exactScale_zero
  have hGearly : ∀ r : ℝ, 0 < r → r ≤ 1 → G r = G 1 * r ^ (2 * α) := by
    intro r hr hr1
    simpa only [G, RVPosData.exactScaleOrderIso_apply] using
      D.exactScale_early hr hr1
  have hGf : Tendsto (fun r => G r / scaleMap α A r) atTop (𝓝 1) := by
    simpa only [G, RVPosData.exactScaleOrderIso_apply] using
      D.tendsto_exactScale_div
  obtain ⟨hNewPos, hNewBdd, hNewMeas, hNewSlow, hStarPos, hStarBdd,
      hStarMeas, hStarSlow, _hscale, _hinvscale, hinv, hratio, hg⟩ :=
    exact_bounded_pair_package G hα hApos hAbdd hAslow hG0 hGearly hGf
  exact ⟨exactForwardFactor G α, exactInverseFactor G α,
    hNewBdd, hStarBdd, hNewMeas, hStarMeas, hNewSlow, hStarSlow,
    hNewPos, hStarPos, hratio, hinv, hg⟩

end PercLib.CriticalLRP.CriticalDimension

set_option linter.hashCommand false
#print axioms PercLib.CriticalLRP.CriticalDimension.exists_exact_regularization
