/-
Integration source:
smx9ymoo4 m1/src/PercLib/CriticalLRP/Analysis/GyrationMoments/I514Join/Main.lean.
Production base 02feb438; remaining named source inputs stay explicit.
-/

/-
Focused closure source for Proposition I.5.14, PDF pp. 68--69 and the proof
on pp. 72--76. Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480.
Only the reviewed full-I.5.18 stable and Gaussian assemblies are joined.
The a.e. higher-moment ODE, HD(2)/(3) second-moment regular variation, and
HD(2)/(3) critical second-moment scale remain explicit predecessor inputs.
-/

module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I514StableAnalytic.SourceAssembly
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I514Assembly.SourceAssembly

/-! # The joint source statement of Proposition I.5.14 -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Topology BigOperators ENNReal NNReal

namespace PercLib.CriticalLRP.I514

open PercLib.CriticalLRP
open PercLib.CriticalLRP.Analysis
open PercLib.CriticalLRP.EvenMoment
open PercLib.CriticalLRP.I518
open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.Orchestration.M2

noncomputable section

/-- **Proposition I.5.14(2), at its explicit conditional source scope.**

The positive constants are not an unattached existential sequence: they are
exactly `stableCoeff M.α (sourceBallPow M u)`. The same sequence occurs in
all moment limits and in the full even sum. On a genuine positive-radius
neighbourhood, that full sum is the reciprocal of one minus the integrated
source sum from the paper. The analytic summands are also exported. -/
theorem stable_source_proposition_ac_of_HDplus (M : SourceModelData)
    (hreg : HDplus M) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) {u : Fin M.d → ℝ} (hu : u ≠ 0)
    (hα2 : M.α < 2) {f' : ℕ → ℝ → ℝ} (hf'meas : ∀ p, Measurable (f' p))
    {R : ℝ} (hR : 1 ≤ R)
    (hODE : ∀ p, 1 ≤ p → ∀ᵐ r ∂(volume.restrict (Ici R)),
      HasDerivAt (fun s => SourceModelData.higherMoment M p s u) (f' p r) r)
    (hratio : ∀ p, 1 ≤ p → Tendsto (fun r => f' p r /
      SourceModelData.higherODERhs M p r u) atTop (𝓝 1)) :
    (∀ p, 0 < stableCoeff M.α (SourceModelData.sourceBallPow M u) p) ∧
    (∀ p, Tendsto (fun r => SourceModelData.higherMoment M p r u /
      (stableCoeff M.α (SourceModelData.sourceBallPow M u) p * r ^ (2 * p) *
        (M.cutMoment 1 r).toReal)) atTop (𝓝 1)) ∧
    ∃ ρ : ℝ, 0 < ρ ∧
      AnalyticAt ℝ (fun t : ℝ => ∑' n,
        (remainderSeq (stableCoeff M.α (SourceModelData.sourceBallPow M u)) n /
          ((2 * n).factorial : ℝ)) * (t ^ 2) ^ n) 0 ∧
      AnalyticAt ℝ (fun t : ℝ => ∑' n,
        (integratedSourceSeq M.α (SourceModelData.sourceBallPow M u) n /
          ((2 * n).factorial : ℝ)) * (t ^ 2) ^ n) 0 ∧
      ∀ t : ℝ, |t ^ 2| < ρ →
        (∑' n, (stableCoeff M.α (SourceModelData.sourceBallPow M u) n /
          ((2 * n).factorial : ℝ)) * (t ^ 2) ^ n) =
        (1 - ∑' n, (integratedSourceSeq M.α
          (SourceModelData.sourceBallPow M u) n /
            ((2 * n).factorial : ℝ)) * (t ^ 2) ^ n)⁻¹ := by
  have hA : ∀ p, 0 < stableCoeff M.α (SourceModelData.sourceBallPow M u) p :=
    stableCoeff_pos M.hα hα2 (fun c => SourceModelData.sourceBallPow_pos M hu c)
  have hmom := stable_moments_ac_of_HDplus M hreg hsub htop hu hα2
    hf'meas hR hODE hratio
  have hmom' : ∀ p, Tendsto (fun r => SourceModelData.higherMoment M p r u /
      (stableCoeff M.α (SourceModelData.sourceBallPow M u) p * r ^ (2 * p) *
        (M.cutMoment 1 r).toReal)) atTop (𝓝 1) := by
    intro p
    simpa only [stableScale] using hmom p
  obtain ⟨ρa, hρa, hAa, hCa, _⟩ := stable_source_even_analytic_package M u hα2
  obtain ⟨ρi, hρi, hinv⟩ := stable_source_even_full_inverse M u hα2
  refine ⟨hA, hmom', min ρa ρi, lt_min hρa hρi, hAa, hCa, ?_⟩
  intro t ht
  exact hinv t (lt_of_lt_of_le ht (min_le_right _ _))

/-- **Proposition I.5.14(1), at its explicit conditional source scope.**
For a nonzero direction every order, including `p = 0`, has limit one in the
paper's literal `(F₁/G)^p G` normalization. In the zero direction the
positive-order moments vanish identically; order zero remains the volume
moment and has ratio one. -/
theorem gaussian_source_proposition_ac_of_HDplus (M : SourceModelData)
    (hreg : HDplus M) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) (u : Fin M.d → ℝ)
    (hα2 : 2 ≤ M.α)
    (hSecond : (M.Case2HD ∨ M.Case3HD) →
      RegularlyVaryingAtTop
        (fun r => (displacementMoment M 1 r u).toReal) (2 * M.α))
    (hqCritical : (M.Case2HD ∨ M.Case3HD) → M.α = 2 →
      Tendsto (fun r : ℝ => r ^ 2 * (M.cutMoment 1 r).toReal /
        (displacementMoment M 1 r u).toReal) atTop (𝓝 0))
    {f' : ℕ → ℝ → ℝ} (hf'meas : ∀ p, Measurable (f' p))
    {R : ℝ} (hR : 1 ≤ R)
    (hODE : ∀ p, 1 ≤ p → ∀ᵐ r ∂(volume.restrict (Ici R)),
      HasDerivAt (fun s => SourceModelData.higherMoment M p s u) (f' p r) r)
    (hratio : ∀ p, 1 ≤ p → Tendsto (fun r => f' p r /
      SourceModelData.higherODERhs M p r u) atTop (𝓝 1)) :
    ((u ≠ 0) → ∀ p, Tendsto (fun r => SourceModelData.higherMoment M p r u /
      (dispCoeff p * ((SourceModelData.higherMoment M 1 r u /
        (M.cutMoment 1 r).toReal) ^ p * (M.cutMoment 1 r).toReal)))
      atTop (𝓝 1)) ∧
    ((u = 0) → ∀ p, Tendsto (fun r => SourceModelData.higherMoment M p r u /
      (dispCoeff p * ((SourceModelData.higherMoment M 1 r u /
        (M.cutMoment 1 r).toReal) ^ p * (M.cutMoment 1 r).toReal)))
      atTop (𝓝 (if p = 0 then 1 else 0))) := by
  constructor
  · intro hu
    exact gaussian_source_normalized_ac_of_full_HDplus_of_critical_scale
      M hreg hsub htop hu hα2 hSecond hqCritical hf'meas hR
      (fun p hp => hODE p (by omega)) (fun p hp => hratio p (by omega))
  · intro hu
    subst u
    exact zero_direction_gaussian_source_normalized_of_HDplus M hreg hsub htop

/-- **Joint conditional Proposition I.5.14 on the actual normalized source.**

This is the combined proposition, not a conjunction of unrelated capstones:
its stable conclusion uses the same explicit coefficient family for positivity,
all moment asymptotics, and the local reciprocal EGF; its Gaussian conclusion
covers every direction and every order. `hODE` and `hratio` are the actual
full-I.5.18 `higherODERhs` inputs for every positive order. -/
theorem proposition_I_5_14_ac_of_HDplus (M : SourceModelData)
    (hreg : HDplus M) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) (u : Fin M.d → ℝ)
    (hSecond : (M.Case2HD ∨ M.Case3HD) →
      RegularlyVaryingAtTop
        (fun r => (displacementMoment M 1 r u).toReal) (2 * M.α))
    (hqCritical : (M.Case2HD ∨ M.Case3HD) → M.α = 2 →
      Tendsto (fun r : ℝ => r ^ 2 * (M.cutMoment 1 r).toReal /
        (displacementMoment M 1 r u).toReal) atTop (𝓝 0))
    {f' : ℕ → ℝ → ℝ} (hf'meas : ∀ p, Measurable (f' p))
    {R : ℝ} (hR : 1 ≤ R)
    (hODE : ∀ p, 1 ≤ p → ∀ᵐ r ∂(volume.restrict (Ici R)),
      HasDerivAt (fun s => SourceModelData.higherMoment M p s u) (f' p r) r)
    (hratio : ∀ p, 1 ≤ p → Tendsto (fun r => f' p r /
      SourceModelData.higherODERhs M p r u) atTop (𝓝 1)) :
    (M.α < 2 → (u ≠ 0) →
      (∀ p, 0 < stableCoeff M.α (SourceModelData.sourceBallPow M u) p) ∧
      (∀ p, Tendsto (fun r => SourceModelData.higherMoment M p r u /
        (stableCoeff M.α (SourceModelData.sourceBallPow M u) p * r ^ (2 * p) *
          (M.cutMoment 1 r).toReal)) atTop (𝓝 1)) ∧
      ∃ ρ : ℝ, 0 < ρ ∧
        AnalyticAt ℝ (fun t : ℝ => ∑' n,
          (remainderSeq (stableCoeff M.α (SourceModelData.sourceBallPow M u)) n /
            ((2 * n).factorial : ℝ)) * (t ^ 2) ^ n) 0 ∧
        AnalyticAt ℝ (fun t : ℝ => ∑' n,
          (integratedSourceSeq M.α (SourceModelData.sourceBallPow M u) n /
            ((2 * n).factorial : ℝ)) * (t ^ 2) ^ n) 0 ∧
        ∀ t : ℝ, |t ^ 2| < ρ →
          (∑' n, (stableCoeff M.α (SourceModelData.sourceBallPow M u) n /
            ((2 * n).factorial : ℝ)) * (t ^ 2) ^ n) =
          (1 - ∑' n, (integratedSourceSeq M.α
            (SourceModelData.sourceBallPow M u) n /
              ((2 * n).factorial : ℝ)) * (t ^ 2) ^ n)⁻¹) ∧
    (2 ≤ M.α →
      (((u ≠ 0) → ∀ p, Tendsto (fun r => SourceModelData.higherMoment M p r u /
        (dispCoeff p * ((SourceModelData.higherMoment M 1 r u /
          (M.cutMoment 1 r).toReal) ^ p * (M.cutMoment 1 r).toReal)))
        atTop (𝓝 1)) ∧
      ((u = 0) → ∀ p, Tendsto (fun r => SourceModelData.higherMoment M p r u /
        (dispCoeff p * ((SourceModelData.higherMoment M 1 r u /
          (M.cutMoment 1 r).toReal) ^ p * (M.cutMoment 1 r).toReal)))
        atTop (𝓝 (if p = 0 then 1 else 0))))) := by
  constructor
  · intro hα2 hu
    exact stable_source_proposition_ac_of_HDplus M hreg hsub htop hu hα2
      hf'meas hR hODE hratio
  · intro hα2
    exact gaussian_source_proposition_ac_of_HDplus M hreg hsub htop u hα2
      hSecond hqCritical hf'meas hR hODE hratio

end
end PercLib.CriticalLRP.I514

#print axioms PercLib.CriticalLRP.I514.stable_source_proposition_ac_of_HDplus
#print axioms PercLib.CriticalLRP.I514.gaussian_source_proposition_ac_of_HDplus
#print axioms PercLib.CriticalLRP.I514.proposition_I_5_14_ac_of_HDplus
#print axioms PercLib.CriticalLRP.EvenMoment.stable_source_even_analytic_package
#print axioms PercLib.CriticalLRP.EvenMoment.stable_source_even_full_inverse
#print axioms
  PercLib.CriticalLRP.I514.gaussian_source_normalized_ac_of_full_HDplus_of_critical_scale
