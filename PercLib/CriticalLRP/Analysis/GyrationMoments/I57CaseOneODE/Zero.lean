module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57CaseOneODE.Capstone

/-!
# The vacuous zero direction of the Case-1 second-moment ODE
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public section

noncomputable section

open MeasureTheory Measure Finset Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I57CaseOneODE

open PercLib.CriticalLRP Orchestration
open I513.CoefficientAssembly
open PercLib.CriticalLRP.I58FluxTransport I58Covariance

namespace SourceModelData

variable (M : SourceModelData)

/-- In the vacuous zero direction, the genuine four-term derivative exists and both
the derivative and the source leading sum vanish. -/
theorem exists_caseOne_normalized_secondDisplacementMoment_ode_zero
    (h3α : 3 * M.α < (M.d : ℝ)) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) :
    ∃ R : ℝ, 1 ≤ R ∧
      ∀ {I : Set ℝ} {a b c : ℝ}, (∀ r ∈ I, R ≤ r) →
      (∀ r ∈ I, r ≤ c) → Set.uIcc a b ⊆ I →
      ∀ (A : ℕ → Finset M.V), Monotone A → (∀ x : M.V, ∃ n, x ∈ A n) →
      ∀ (S : ℕ → Finset (Sym2 M.V)), Monotone S → (∀ e : Sym2 M.V, ∃ n, e ∈ S n) →
      a ≤ b → b < c →
      ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo a b →
        HasDerivAt (fun r => (M2.displacementMoment M 1 r (0 : Fin M.d → ℝ)).toReal)
          ((M.betaCrit : ℝ) * |deriv M.K x| * fourTermBracket M (0 : Fin M.d → ℝ) x) x ∧
        deriv (fun r => (M2.displacementMoment M 1 r (0 : Fin M.d → ℝ)).toReal) x = 0 ∧
        sourceLeading M (0 : Fin M.d → ℝ) x = 0 := by
  have h3α' := h3α
  have hβR : 0 < (M.betaCrit : ℝ) := PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hβ : 0 < M.betaCrit := by exact_mod_cast hβR
  obtain ⟨R, hR1, hKneg, hreview⟩ :=
    I58FinalReview.Orchestration.SourceModelData.exists_ac_and_ae_normalized_secondDisplacementMoment_i58_of_subcritical_first
      M hβ hsub
  refine ⟨R, hR1, ?_⟩
  intro I a b c hRI hIc hsubI A hAmono hA S hSmono hS hab hbc
  rcases hreview hRI hIc hsubI A hAmono hA S hSmono hS (0 : Fin M.d → ℝ) hab hbc with
    ⟨hAC, hInt, hFTC, C, hC, hCle, hDer⟩
  filter_upwards [hDer] with x hx
  intro hxab
  have hraw := (hx hxab).2.1
  have hraw' : HasDerivAt (fun s => (M2.displacementMoment M 1 s (0 : Fin M.d → ℝ)).toReal)
      ((M.betaCrit : ℝ) * |deriv M.K x| * fourTermBracket M (0 : Fin M.d → ℝ) x) x := by
    simpa only [fourTermBracket] using hraw
  have hF (s : ℝ) :
      (M2.displacementMoment M 1 s (0 : Fin M.d → ℝ)).toReal = 0 := by
    rw [M2.displacementMoment_eq_tsum]
    simp [M2.dot]
  have hderiv : HasDerivAt (fun s => (M2.displacementMoment M 1 s (0 : Fin M.d → ℝ)).toReal)
      0 x := by
    apply (hasDerivAt_const (x := x) (c := (0 : ℝ))).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun s => hF s)
  have hzero : (M.betaCrit : ℝ) * |deriv M.K x| *
      fourTermBracket M (0 : Fin M.d → ℝ) x = 0 := by
    rw [← hraw'.deriv, hderiv.deriv]
  have hS : sourceLeading M (0 : Fin M.d → ℝ) x = 0 := by
    simp [sourceLeading, hF, M2.DirectionalCovariance.sourceBallMoment, M2.dot]
  refine ⟨by simpa only [hzero] using hraw', hderiv.deriv, hS⟩

end SourceModelData
end PercLib.CriticalLRP.I57CaseOneODE
