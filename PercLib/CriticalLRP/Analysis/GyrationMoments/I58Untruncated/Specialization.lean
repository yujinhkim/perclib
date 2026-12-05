module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58Untruncated.Source

/-!
# Source-facing corollaries: uniform convergence, real integrability, and `p = 1`
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

open MeasureTheory Measure Filter Finset
open scoped ENNReal NNReal Topology

@[expose] public section

attribute [local instance] Classical.propDecidable

namespace PercLib.CriticalLRP.Orchestration.SourceModelData

open PercLib.CriticalLRP

variable (M : SourceModelData)

/-- Uniform convergence at the actual source law on every positive radius set with a common
right bound carrying a finite full spatial moment.  In particular, convergence is uniform on
every compact subset of that set. -/
theorem tendstoUniformlyOn_integral_sMomentTrunc_cutLaw (A : ℕ → Finset M.V)
    (hAmono : Monotone A) (hA : ∀ x : M.V, ∃ n, x ∈ A n) (q : M.V → ℝ)
    (hq : ∀ x, 0 ≤ q x) {I : Set ℝ} {c : ℝ} (hIpos : ∀ r ∈ I, 0 < r)
    (hIc : ∀ r ∈ I, r ≤ c) (hcpos : 0 < c)
    (hfull : (∫⁻ ω, spatialMomentENN q 0 ω ∂(M.cutLaw c)) ≠ ⊤) :
    TendstoUniformlyOn
      (fun n r => ∫ ω, sMomentTrunc q 0 (A n) ω ∂(M.cutLaw r))
      (fun r => (∫⁻ ω, spatialMomentENN q 0 ω ∂(M.cutLaw r)).toReal) atTop I := by
  have hpq : ∀ r ∈ I, ∀ e, M.cutProb r e ≤ M.cutProb c e := fun r hr e =>
    M.cutProb_mono (hIpos r hr) hcpos (hIc r hr) e
  have hfull' : (∫⁻ ω, spatialMomentENN q 0 ω ∂(edgeMeasure (M.cutProb c))) ≠ ⊤ := by
    simpa only [M.cutLaw_eq_edgeMeasure] using hfull
  have hlim := tendstoUniformlyOn_integral_sMomentTrunc hAmono hA hq 0 M.cutProb
    (M.cutProb c) hpq hfull'
  simpa only [M.cutLaw_eq_edgeMeasure] using hlim

/-- The same uniform limit in the source's displacement-moment notation. -/
theorem tendstoUniformlyOn_displacementMoment_cutLaw (A : ℕ → Finset M.V)
    (hAmono : Monotone A) (hA : ∀ x : M.V, ∃ n, x ∈ A n) {I : Set ℝ} {c : ℝ}
    (hIpos : ∀ r ∈ I, 0 < r) (hIc : ∀ r ∈ I, r ≤ c) (hcpos : 0 < c)
    (p : ℕ) (u : Fin M.d → ℝ) (hfull : M2.displacementMoment M p c u ≠ ⊤) :
    TendstoUniformlyOn
      (fun n r => ∫ ω, sMomentTrunc (fun z : M.V => M2.dot (toVec z) u ^ (2 * p))
        0 (A n) ω ∂(M.cutLaw r))
      (fun r => (M2.displacementMoment M p r u).toReal) atTop I := by
  have hfin : (∫⁻ ω, spatialMomentENN (fun z : M.V => M2.dot (toVec z) u ^ (2 * p))
      (0 : M.V) ω ∂(M.cutLaw c)) ≠ ⊤ := by
    rw [← M2.displacementMoment_eq_spatialMomentENN]
    exact hfull
  have hlim := M.tendstoUniformlyOn_integral_sMomentTrunc_cutLaw A hAmono hA
    (fun z : M.V => M2.dot (toVec z) u ^ (2 * p)) (fun _ => M2.pow_two_mul_nonneg p)
    hIpos hIc hcpos hfin
  simpa only [M2.displacementMoment_eq_spatialMomentENN] using hlim

/-- With a finite displacement moment, its honest real spatial observation is integrable and its
Bochner expectation is the real part of the extended displacement moment. -/
theorem integrable_integral_toReal_displacementMoment (p : ℕ) (r : ℝ) (u : Fin M.d → ℝ)
    (hfull : M2.displacementMoment M p r u ≠ ⊤) :
    Integrable (fun ω => (spatialMomentENN (fun z : M.V => M2.dot (toVec z) u ^ (2 * p))
        (0 : M.V) ω).toReal) (M.cutLaw r) ∧
      (∫ ω, (spatialMomentENN (fun z : M.V => M2.dot (toVec z) u ^ (2 * p))
        (0 : M.V) ω).toReal ∂(M.cutLaw r)) = (M2.displacementMoment M p r u).toReal := by
  rw [M2.displacementMoment_eq_spatialMomentENN] at hfull
  exact integral_toReal_spatialMomentENN (M.cutLaw r)
    (fun z : M.V => M2.dot (toVec z) u ^ (2 * p)) 0 hfull

/-- **The direct `p = 1` source handoff**: the untruncated second directional spatial moment has
an almost-everywhere Russo derivative at the actual loop-safe normalized cutoff law. -/
theorem exists_ae_hasDerivAt_secondDisplacementMoment_of_source :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {I : Set ℝ} {a b : ℝ}, (∀ r ∈ I, R ≤ r) → (∀ r ∈ I, r ≤ R + 1) →
      Set.uIcc a b ⊆ I → ∀ (A : ℕ → Finset M.V), Monotone A →
      (∀ x : M.V, ∃ n, x ∈ A n) →
      ∀ (S : ℕ → Finset (Sym2 M.V)), Monotone S → (∀ e : Sym2 M.V, ∃ n, e ∈ S n) →
      (∀ r ∈ I, r ∉ M.cornerRadii) → M.cutMoment 1 (R + 1) ≠ ⊤ →
      ∀ (u : Fin M.d → ℝ), M2.displacementMoment M 1 (R + 1) u ≠ ⊤ → a ≤ b →
      ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo a b →
        HasDerivAt (fun r => (M2.displacementMoment M 1 r u).toReal)
          (spatialFluxLimitENN A (fun z : M.V => M2.dot (toVec z) u ^ 2)
            0 M.cutProb M.cutEdgeDeriv x).toReal x := by
  obtain ⟨R, hR1, hR⟩ := M.exists_ae_hasDerivAt_displacementMoment_of_source
  refine ⟨R, hR1, ?_⟩
  intro I a b hRI hIR hsub A hAmono hA S hSmono hS hcorner htop u hdisp hab
  simpa only [mul_one] using
    (hR hRI hIR hsub A hAmono hA S hSmono hS hcorner htop 1 u hdisp hab).2.2

end PercLib.CriticalLRP.Orchestration.SourceModelData

end
