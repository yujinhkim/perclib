module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I518Conditional.Core

/-!
# Conditional source assembly of Lemma I.5.18

The theorem below starts before the source asymptotic: `hRusso` identifies the
ordinary `deriv` with the actual kernel derivative times a restored Russo
bracket, while `hRestored` expands that bracket into the exact main and
trinomial components, each with its own coefficient error, plus a residual.
The remaining proof is compiled here. Neither premise is the ratio-one ODE.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Filter Finset
open scoped ENNReal NNReal BigOperators Topology

namespace PercLib.CriticalLRP.I518.ConditionalAssembly

open PercLib.CriticalLRP Orchestration I518.SourceModelData

/-- **Conditional arbitrary-order, arbitrary-nonzero-direction I.5.18.**
The source's four-way `HDplus` remains an antecedent of the resulting target.
The explicit restoration inputs are the exact I.5.21/Russo step and its finite
coefficient normalization; the residual input is the normalized mixed-window
and deferred-regime estimate. Constants in those inputs may depend on
`p,u,M`. No lower-moment asymptotic or global moment bound is assumed. -/
theorem lemma_I_5_18_of_restoredRusso (M : SourceModelData) (p : ℕ)
    (u : Fin M.d → ℝ) (raw residual e0 : ℝ → ℝ) (e : ℕ → ℕ → ℝ → ℝ)
    (hβ : 0 < (M.betaCrit : ℝ))
    (h1 : ∀ᶠ r : ℝ in atTop, M.cutMoment 1 r ≠ ⊤)
    (hRusso : ∀ᶠ r : ℝ in atTop,
      deriv (fun s => higherMoment M p s u) r =
        (M.betaCrit : ℝ) * |deriv M.K r| * raw r)
    (hRestored : ∀ᶠ r : ℝ in atTop,
      (M.betaCrit : ℝ) * |deriv M.K r| * raw r =
        mainTerm M p r u * (1 + e0 r) +
          (∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
            trinomialTerm M p a b r u * (1 + e a b r)) + residual r)
    (he0 : Tendsto e0 atTop (𝓝 0))
    (he : ∀ a b, Tendsto (e a b) atTop (𝓝 0))
    (hResidual : Tendsto (fun r => residual r / higherODERhs M p r u)
      atTop (𝓝 0)) :
    Lemma_I_5_18_statement M p u := by
  intro hp _hHD hu
  have hdecomp : ∀ᶠ r : ℝ in atTop,
      deriv (fun s => higherMoment M p s u) r =
        mainTerm M p r u * (1 + e0 r) +
          (∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
            trinomialTerm M p a b r u * (1 + e a b r)) + residual r := by
    filter_upwards [hRusso, hRestored] with r hrusso hrest
    rw [hrusso, hrest]
  have hden : ∀ᶠ r : ℝ in atTop, higherODERhs M p r u = mainTerm M p r u +
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
        trinomialTerm M p a b r u :=
    Filter.Eventually.of_forall (fun r => higherODERhs_eq_components M p r u)
  have hA0 : ∀ᶠ r : ℝ in atTop, 0 ≤ mainTerm M p r u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact mul_nonneg
      (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) M.hα.le) hr.le)
      (higherMoment_nonneg M p r u)
  have hA : ∀ᶠ r : ℝ in atTop, ∀ a b, 0 ≤ trinomialTerm M p a b r u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    intro a b
    exact trinomialTerm_nonneg M p a b hr u
  have hD : ∀ᶠ r : ℝ in atTop, 0 < higherODERhs M p r u := by
    filter_upwards [h1, eventually_gt_atTop (0 : ℝ)] with r h1r hr
    exact higherODERhs_pos M hp hr hu hβ h1r
  exact tendsto_ratio_one_of_finite_restoration p
    (fun r => deriv (fun s => higherMoment M p s u) r)
    (fun r => higherODERhs M p r u) (mainTerm M p · u) residual
    (fun a b r => trinomialTerm M p a b r u) (fun a b r => e a b r) e0
    hdecomp hden hA0 hA hD he0 he hResidual

/-- **Strict-Case-1 residual adapter.** The proved I.5.9 mixed-window packages
supply every entry of `windowProfile`. If the restored residual has the
source-required comparison with that profile, its ratio to the exact ODE
right-hand side tends to zero. The comparison is retained as a premise: the
window limits alone do not manufacture the restored Russo display. -/
theorem tendsto_residual_div_higherODERhs_caseOne (M : SourceModelData) (p : ℕ)
    (u : Fin M.d → ℝ) (residual : ℝ → ℝ) (C : ℝ)
    (h3α : 3 * M.α < (M.d : ℝ))
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hbound : ∀ᶠ r : ℝ in atTop,
      |residual r / higherODERhs M p r u| ≤ C * windowProfile M p r u) :
    Tendsto (fun r => residual r / higherODERhs M p r u) atTop (𝓝 0) := by
  have hp := tendsto_windowProfile_caseOne M p u h3α hsub htop
  have hg : Tendsto (fun r => C * windowProfile M p r u) atTop (𝓝 0) := by
    simpa using hp.const_mul C
  have habs : Tendsto (fun r => |residual r / higherODERhs M p r u|)
      atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall (fun r => abs_nonneg _)) hbound hg
  apply (tendsto_zero_iff_abs_tendsto_zero
    (fun r => residual r / higherODERhs M p r u)).2
  change Tendsto (fun r => |residual r / higherODERhs M p r u|) atTop (𝓝 0)
  exact habs

/-- Strict Case 1 with the normalized residual comparison discharged by the
actual arbitrary-order I.5.9 mixed-window limits. The critical first-moment
finiteness and positive critical intensity are derived from the named source
criticality hypotheses rather than added as mathematical assumptions. -/
theorem lemma_I_5_18_caseOne_of_restoredRusso (M : SourceModelData) (p : ℕ)
    (u : Fin M.d → ℝ) (raw residual e0 : ℝ → ℝ) (e : ℕ → ℕ → ℝ → ℝ) (C : ℝ)
    (h3α : 3 * M.α < (M.d : ℝ))
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hRusso : ∀ᶠ r : ℝ in atTop,
      deriv (fun s => higherMoment M p s u) r =
        (M.betaCrit : ℝ) * |deriv M.K r| * raw r)
    (hRestored : ∀ᶠ r : ℝ in atTop,
      (M.betaCrit : ℝ) * |deriv M.K r| * raw r =
        mainTerm M p r u * (1 + e0 r) +
          (∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
            trinomialTerm M p a b r u * (1 + e a b r)) + residual r)
    (he0 : Tendsto e0 atTop (𝓝 0))
    (he : ∀ a b, Tendsto (e a b) atTop (𝓝 0))
    (hbound : ∀ᶠ r : ℝ in atTop,
      |residual r / higherODERhs M p r u| ≤ C * windowProfile M p r u) :
    Lemma_I_5_18_statement M p u := by
  have hβ : 0 < (M.betaCrit : ℝ) :=
    PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  obtain ⟨_, hP, _⟩ := PropositionI42Source.caseOne M h3α hsub htop
  have h1 : ∀ᶠ r : ℝ in atTop, M.cutMoment 1 r ≠ ⊤ :=
    Filter.Eventually.of_forall (fun r => M.cutMoment_one_ne_top_of_asymptotic hP r)
  have hResidual := tendsto_residual_div_higherODERhs_caseOne
    M p u residual C h3α hsub htop hbound
  exact lemma_I_5_18_of_restoredRusso M p u raw residual e0 e hβ h1
    hRusso hRestored he0 he hResidual

end PercLib.CriticalLRP.I518.ConditionalAssembly
