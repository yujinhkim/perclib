module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I514Conditional.SourceMoments
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57Uniform.Main

/-! # HD+ assemblies for Proposition I.5.14 -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false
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

/-- The source first-moment asymptotic in every HD+ alternative. -/
theorem firstMoment_ratio_of_HDplus (M : SourceModelData) (hreg : HDplus M)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤) :
    Tendsto (fun r : ℝ => (M.cutMoment 1 r).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) := by
  rcases hreg with hHD | hHydro
  · rcases hHD with h₁ | h₂ | h₃
    · simpa only [SourceModelData.cutMassReal, M.cutMassAt_zero_eq_cutMoment] using
        (PropositionI42Source.caseOne M h₁ hsub htop).2.1
    · simpa only [SourceModelData.cutMassReal, M.cutMassAt_zero_eq_cutMoment] using
        I512.tendsto_cutMassReal_ratio_of_HD23 M (Or.inl h₂) hsub htop
    · simpa only [SourceModelData.cutMassReal, M.cutMassAt_zero_eq_cutMoment] using
        I512.tendsto_cutMassReal_ratio_of_HD23 M (Or.inr h₃) hsub htop
  · simpa only [SourceModelData.cutMassReal, M.cutMassAt_zero_eq_cutMoment] using
      (PropositionI42Source.caseTwo M hsub htop hHydro.1 hHydro.2.2).2.2

/-- First-moment regular variation, positivity and the exact normalization used
by the stable coefficient induction. -/
theorem firstMoment_inputs_of_HDplus (M : SourceModelData) (hreg : HDplus M)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤) :
    RegularlyVaryingAtTop (fun r : ℝ => (M.cutMoment 1 r).toReal) M.α ∧
      (∀ᶠ r in atTop, 0 < (M.cutMoment 1 r).toReal) ∧
      Tendsto (fun r : ℝ => (M.betaCrit : ℝ) * r ^ (-M.α) *
        (M.cutMoment 1 r).toReal) atTop (𝓝 M.α) := by
  have hP := firstMoment_ratio_of_HDplus M hreg hsub htop
  have hβR : 0 < (M.betaCrit : ℝ) := PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hP' : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) := by
    simpa only [SourceModelData.cutMassReal, M.cutMassAt_zero_eq_cutMoment] using hP
  have hRV : RegularlyVaryingAtTop (fun r : ℝ => (M.cutMoment 1 r).toReal) M.α := by
    simpa only [SourceModelData.cutMassReal, M.cutMassAt_zero_eq_cutMoment] using
      M.cutMassReal_regularlyVarying M.hα hβR.ne' hP' 
  have hpos : ∀ᶠ r in atTop, 0 < (M.cutMoment 1 r).toReal := by
    filter_upwards [hRV.1] with r hr
    exact lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hr)
  refine ⟨hRV, hpos, ?_⟩
  have hscaled := hP.const_mul M.α
  rw [mul_one] at hscaled
  apply hscaled.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hpow : 0 < r ^ M.α := Real.rpow_pos_of_pos hr _
  rw [show r ^ (-M.α) = (r ^ M.α)⁻¹ by exact Real.rpow_neg hr.le M.α]
  field_simp [M.hα.ne', hβR.ne', hpow.ne']

/-- A single common positive tail for compact AC of every directional spatial
moment, including the order-zero first moment. -/
theorem exists_higherMoment_ac_tail (M : SourceModelData)
    (htop : M.uncutMean M.betaCrit = ⊤)
    (hsub : M.SubcriticalFiniteMean) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (u : Fin M.d → ℝ) (p : ℕ) (b : ℝ), R ≤ b →
      AbsolutelyContinuousOnInterval
        (fun s => I518.SourceModelData.higherMoment M p s u) R b := by
  have hβR : 0 < (M.betaCrit : ℝ) :=
    PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hβ : 0 < M.betaCrit := by exact_mod_cast hβR
  obtain ⟨R, hR, hpack⟩ :=
    I518.exists_higherDisplacementMoment_ac_flux_of_subcritical_first M hβ hsub
  refine ⟨R, hR, fun u p b hb => ?_⟩
  let I : Set ℝ := Icc R b
  let c : ℝ := b + 1
  have hRI : ∀ r ∈ I, R ≤ r := fun r hr => hr.1
  have hIc : ∀ r ∈ I, r ≤ c := fun r hr => by dsimp [c]; linarith [hr.2]
  have hsubI : uIcc R b ⊆ I := by rw [uIcc_of_le hb]
  have hmain := hpack (I := I) (a := R) (b := b) (c := c) hRI hIc hsubI
    M.vertexExhaustion M.monotone_vertexExhaustion M.exists_mem_vertexExhaustion
    M.edgeExhaustion M.monotone_edgeExhaustion M.exists_mem_edgeExhaustion
    p u hb (by dsimp [c]; exact lt_add_one b)
  exact hmain.1

/-- All four HD+ alternatives force the fourth alternative into `α < 2`.
No axiom about the dimension/phase relation is introduced. -/
theorem alpha_lt_two_of_marginal_hydro {M : SourceModelData}
    (h : (M.d : ℝ) = 3 * M.α ∧ (M.d : ℝ) < 6 ∧ Hydro M) : M.α < 2 := by
  linarith [h.2.1]

/-- The remaining Gaussian second-moment clause is needed only in HD(2)/(3).
Case 1 is proved by the accepted I.5.2 package; the marginal-Hydro alternative
is incompatible with `2 ≤ α`. -/
theorem secondMoment_rv_gaussian_of_HDplus (M : SourceModelData)
    (hreg : HDplus M) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) {u : Fin M.d → ℝ} (hu : u ≠ 0)
    (hα2 : 2 ≤ M.α)
    (hSecond : (M.Case2HD ∨ M.Case3HD) →
      RegularlyVaryingAtTop (fun r => (displacementMoment M 1 r u).toReal) (2 * M.α)) :
    RegularlyVaryingAtTop (fun r => (displacementMoment M 1 r u).toReal) (2 * M.α) := by
  rcases hreg with hHD | hHydro
  · rcases hHD with h₁ | h₂ | h₃
    · have hrv := I52CaseOne.SourceModelData.caseOne_directional_regularlyVarying
        M h₁ hsub htop hu
      have hmax : max (2 * M.α) (2 + M.α) = 2 * M.α := by
        apply max_eq_left
        linarith
      rwa [hmax] at hrv
    · exact hSecond (Or.inl h₂)
    · exact hSecond (Or.inr h₃)
  · have := alpha_lt_two_of_marginal_hydro hHydro
    linarith

/-- Eventual positivity follows from RV and nonnegativity; zero is not called
regularly varying. -/
theorem eventually_secondMoment_pos_of_rv {M : SourceModelData} {u : Fin M.d → ℝ}
    {ρ : ℝ} (h : RegularlyVaryingAtTop
      (fun r => (displacementMoment M 1 r u).toReal) ρ) :
    ∀ᶠ r in atTop, 0 < (displacementMoment M 1 r u).toReal := by
  filter_upwards [h.1] with r hr
  exact lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hr)

/-- Stable I.5.14 moment asymptotics on the actual four-way HD+ disjunction.
The only higher-moment input is the corrected, representative-valued full
I.5.18 ODE. -/
theorem stable_moments_of_HDplus (M : SourceModelData)
    (hreg : HDplus M) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) {u : Fin M.d → ℝ} (hu : u ≠ 0)
    (hα2 : M.α < 2) {r₀ : ℝ} (hr₀ : 1 ≤ r₀)
    (hAC : ∀ p, ∀ R, r₀ ≤ R → AbsolutelyContinuousOnInterval
      (fun s => I518.SourceModelData.higherMoment M p s u) r₀ R)
    {f' : ℕ → ℝ → ℝ} (hf'meas : ∀ p, Measurable (f' p))
    (hODE : ∀ p, 1 ≤ p → ∀ᵐ r ∂(volume.restrict (Ici r₀)),
      HasDerivAt (fun s => I518.SourceModelData.higherMoment M p s u) (f' p r) r)
    (hratio : ∀ p, 1 ≤ p → Tendsto (fun r => f' p r /
      I518.SourceModelData.higherODERhs M p r u) atTop (𝓝 1)) :
    ∀ p, Tendsto (fun r => I518.SourceModelData.higherMoment M p r u /
      stableScale (stableCoeff M.α (I518.SourceModelData.sourceBallPow M u))
        (fun s => (M.cutMoment 1 s).toReal) p r) atTop (𝓝 1) := by
  obtain ⟨hGrv, hGpos, hGnorm⟩ := firstMoment_inputs_of_HDplus M hreg hsub htop
  exact source_stableMoment_induction_of_ratio M u hu M.hα hα2 hr₀
    hGrv hGpos hGnorm hf'meas hAC hODE hratio

/-- Gaussian positive-order I.5.14 moment asymptotics.  The input is the
simplified I.5.22 ODE, and `hSecond` is used only for HD(2)/(3). -/
theorem gaussian_moments_of_HDplus (M : SourceModelData)
    (hreg : HDplus M) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) {u : Fin M.d → ℝ} (hu : u ≠ 0)
    (hα2 : 2 ≤ M.α)
    (hSecond : (M.Case2HD ∨ M.Case3HD) →
      RegularlyVaryingAtTop (fun r => (displacementMoment M 1 r u).toReal) (2 * M.α))
    {r₀ : ℝ} (hr₀ : 1 ≤ r₀)
    (hAC : ∀ p, 1 ≤ p → ∀ R, r₀ ≤ R → AbsolutelyContinuousOnInterval
      (fun s => I518.SourceModelData.higherMoment M p s u) r₀ R)
    {f' : ℕ → ℝ → ℝ} (hf'meas : ∀ p, Measurable (f' p))
    (hODE : ∀ p, 2 ≤ p → ∀ᵐ r ∂(volume.restrict (Ici r₀)),
      HasDerivAt (fun s => I518.SourceModelData.higherMoment M p s u) (f' p r) r)
    (hratio : ∀ p, 2 ≤ p → Tendsto (fun r => f' p r /
      ((2 * M.α * I518.SourceModelData.higherMoment M p r u +
        (M.α / (M.cutMoment 1 r).toReal) *
          (∑ a ∈ Finset.Icc 1 (p - 1), ((2 * p).choose (2 * a) : ℝ) *
            I518.SourceModelData.higherMoment M a r u *
            I518.SourceModelData.higherMoment M (p - a) r u)) / r)) atTop (𝓝 1)) :
    ∀ p, 1 ≤ p → Tendsto (fun r => I518.SourceModelData.higherMoment M p r u /
      (dispCoeff p * evenScale
        (fun s => I518.SourceModelData.higherMoment M 1 s u)
        (fun s => (M.cutMoment 1 s).toReal) p r)) atTop (𝓝 1) := by
  have hGrv := (firstMoment_inputs_of_HDplus M hreg hsub htop).1
  have hGpos := (firstMoment_inputs_of_HDplus M hreg hsub htop).2.1
  have hF1rv := secondMoment_rv_gaussian_of_HDplus M hreg hsub htop hu hα2 hSecond
  have hF1pos := eventually_secondMoment_pos_of_rv hF1rv
  exact source_evenMoment_induction_of_ratio M u M.hα hr₀ hGrv hF1rv hGpos hF1pos
    hf'meas hAC hODE hratio

end
end PercLib.CriticalLRP.I514

#print axioms PercLib.CriticalLRP.I514.firstMoment_ratio_of_HDplus
#print axioms PercLib.CriticalLRP.I514.firstMoment_inputs_of_HDplus
#print axioms PercLib.CriticalLRP.I514.exists_higherMoment_ac_tail
#print axioms PercLib.CriticalLRP.I514.alpha_lt_two_of_marginal_hydro
#print axioms PercLib.CriticalLRP.I514.secondMoment_rv_gaussian_of_HDplus
#print axioms PercLib.CriticalLRP.I514.eventually_secondMoment_pos_of_rv
#print axioms PercLib.CriticalLRP.I514.stable_moments_of_HDplus
#print axioms PercLib.CriticalLRP.I514.gaussian_moments_of_HDplus
