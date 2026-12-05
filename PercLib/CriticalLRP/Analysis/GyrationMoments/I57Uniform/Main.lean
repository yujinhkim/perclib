module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57Uniform.Tail

/-! # Uniform four-regime capstone for Lemma I.5.7

The main theorem uses the actual `HDplus` disjunction. Case 1 uses the completed
Case-1 ODE. Cases 2 and 3 use the corrected I.5.13 multiplicative-error package
and the explicit static directional lower comparison from source display
(I.5.13). Case 4 uses the Hydro volume/mixed/diagonal reduction and consumes
`DistinctSecondWindowLimit`, not a global-volume substitute. All branches share
one positive-tail compact-AC/almost-everywhere error interface.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public section

noncomputable section

open MeasureTheory Measure Finset Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I57Uniform

open PercLib.CriticalLRP Orchestration
open I513.CoefficientAssembly
open PercLib.CriticalLRP.I58FluxTransport I58Covariance
open I57CaseOneODE

/-- **Uniform corrected I.5.7 capstone, nonzero direction.**

The two proof-gap inputs are conditional on the regimes that actually use them.
`hLower` is only the static source comparison (I.5.13) for HD(2)/HD(3);
`hDistinct` is only the genuine pairwise-distinct second-window limit for the
marginal-Hydro alternative. The phase inputs are the existing named sharpness
and uncut critical-mean divergence conditions. No every-attained-corner
 derivative is asserted. -/
theorem exists_i57_exact_error_interface_of_HDplus (M : SourceModelData)
    (hreg : HDplus M) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) {u : Fin M.d → ℝ} (hu : u ≠ 0)
    (hLower : (M.Case2HD ∨ M.Case3HD) → DirectionalGyrationLower M u)
    (hDistinct : ((M.d : ℝ) = 3 * M.α ∧ (M.d : ℝ) < 6 ∧ Hydro M) →
      I54Boundary.DistinctSecondWindowLimit M u) :
    ∃ (R : ℝ) (δ f' : ℝ → ℝ), 0 < R ∧
      Measurable (fun r => (M2.displacementMoment M 1 r u).toReal) ∧
      Measurable δ ∧ Tendsto δ atTop (𝓝 0) ∧ Measurable f' ∧
      (∀ b : ℝ, R ≤ b → AbsolutelyContinuousOnInterval
        (fun r => (M2.displacementMoment M 1 r u).toReal) R b) ∧
      (∀ᵐ x ∂(volume.restrict (Set.Ici R)),
        HasDerivAt (fun r => (M2.displacementMoment M 1 r u).toReal) (f' x) x) ∧
      (∀ r : ℝ, f' r = (1 - δ r) * sourceLeading M u r) ∧
      Tendsto (fun r => f' r / sourceLeading M u r) atTop (𝓝 1) := by
  rcases hreg with hHD | hHydro
  · rcases hHD with h₁ | h₂ | h₃
    · obtain ⟨R, δ, f', hR, hFm, hδ, hf'm, hAC, hae, hode, hasym⟩ :=
        I52CaseOne.SourceModelData.exists_caseOne_exact_error_interface
          M h₁ hsub htop hu
      exact ⟨R, δ, f', hR, hFm, hδ.1.1, hδ.2, hf'm, hAC, hae, hode, hasym⟩
    · have h₂' : M.Case2HD := h₂
      obtain ⟨R, δ, f', hR, hFm, hδ, hf'm, hAC, hae, hode, hasym⟩ :=
        exists_hd_exact_error_interface M (Or.inl h₂') hsub htop hu
          (hLower (Or.inl h₂'))
      exact ⟨R, δ, f', hR, hFm, hδ.1.1, hδ.2, hf'm, hAC, hae, hode, hasym⟩
    · have h₃' : M.Case3HD := h₃
      obtain ⟨R, δ, f', hR, hFm, hδ, hf'm, hAC, hae, hode, hasym⟩ :=
        exists_hd_exact_error_interface M (Or.inr h₃') hsub htop hu
          (hLower (Or.inr h₃'))
      exact ⟨R, δ, f', hR, hFm, hδ.1.1, hδ.2, hf'm, hAC, hae, hode, hasym⟩
  · have hSecond : I54Boundary.SecondWindowLimit M u :=
      I54Boundary.secondWindowLimit_of_distinct M u hsub htop hHydro.1 hHydro.2.2
        (hDistinct hHydro)
    obtain ⟨R, δ, f', hR, hFm, hδm, hδzero, hf'm, hAC, hae, hode, hasym⟩ :=
      I54Boundary.exists_boundary_exact_error_interface M hu hsub htop
        hHydro.1 hHydro.2.2 hSecond
    exact ⟨R, δ, f', hR, hFm, hδm, hδzero, hf'm, hAC, hae, hode, hasym⟩

/-- The companion logarithmic-error capstone on the first three source regimes.
This is the `Moreover` clause of I.5.7, with the same corrected tail/a.e.
convention and only the static directional comparison passed for HD(2)/HD(3). -/
theorem exists_i57_logError_interface_of_HD (M : SourceModelData)
    (hreg : HD M) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) {u : Fin M.d → ℝ} (hu : u ≠ 0)
    (hLower : (M.Case2HD ∨ M.Case3HD) → DirectionalGyrationLower M u) :
    ∃ (R : ℝ) (δ f' : ℝ → ℝ), 0 < R ∧
      Measurable (fun r => (M2.displacementMoment M 1 r u).toReal) ∧
      Analysis.IsLogErrorFunction δ ∧ Measurable f' ∧
      (∀ b : ℝ, R ≤ b → AbsolutelyContinuousOnInterval
        (fun r => (M2.displacementMoment M 1 r u).toReal) R b) ∧
      (∀ᵐ x ∂(volume.restrict (Set.Ici R)),
        HasDerivAt (fun r => (M2.displacementMoment M 1 r u).toReal) (f' x) x) ∧
      (∀ r : ℝ, f' r = (1 - δ r) * sourceLeading M u r) ∧
      Tendsto (fun r => f' r / sourceLeading M u r) atTop (𝓝 1) := by
  rcases hreg with h₁ | h₂ | h₃
  · exact I52CaseOne.SourceModelData.exists_caseOne_exact_error_interface
      M h₁ hsub htop hu
  · have h₂' : M.Case2HD := h₂
    exact exists_hd_exact_error_interface M (Or.inl h₂') hsub htop hu
      (hLower (Or.inl h₂'))
  · have h₃' : M.Case3HD := h₃
    exact exists_hd_exact_error_interface M (Or.inr h₃') hsub htop hu
      (hLower (Or.inr h₃'))

/-- Quantifier-complete nonzero-direction form of the uniform capstone. -/
theorem forall_i57_exact_error_interface_of_HDplus (M : SourceModelData)
    (hreg : HDplus M) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤)
    (hLower : ∀ {u : Fin M.d → ℝ}, u ≠ 0 → (M.Case2HD ∨ M.Case3HD) →
      DirectionalGyrationLower M u)
    (hDistinct : ∀ {u : Fin M.d → ℝ}, u ≠ 0 →
      ((M.d : ℝ) = 3 * M.α ∧ (M.d : ℝ) < 6 ∧ Hydro M) →
        I54Boundary.DistinctSecondWindowLimit M u)
    {u : Fin M.d → ℝ} (hu : u ≠ 0) :
    ∃ (R : ℝ) (δ f' : ℝ → ℝ), 0 < R ∧
      Measurable (fun r => (M2.displacementMoment M 1 r u).toReal) ∧
      Measurable δ ∧ Tendsto δ atTop (𝓝 0) ∧ Measurable f' ∧
      (∀ b : ℝ, R ≤ b → AbsolutelyContinuousOnInterval
        (fun r => (M2.displacementMoment M 1 r u).toReal) R b) ∧
      (∀ᵐ x ∂(volume.restrict (Set.Ici R)),
        HasDerivAt (fun r => (M2.displacementMoment M 1 r u).toReal) (f' x) x) ∧
      (∀ r : ℝ, f' r = (1 - δ r) * sourceLeading M u r) ∧
      Tendsto (fun r => f' r / sourceLeading M u r) atTop (𝓝 1) :=
  exists_i57_exact_error_interface_of_HDplus M hreg hsub htop hu
    (hLower hu) (hDistinct hu)

end PercLib.CriticalLRP.I57Uniform
