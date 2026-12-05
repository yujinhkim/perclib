/-
Theorem I.1.6 assembly from the completed source-moment propositions.

The raw second-moment constant is converted to the size-biased constant before
using the I.1.7 transport. The theorem also exposes Remark I.1.7's normalized
size-biased chi-squared weak limit; it is not a separate promotion of I.1.7.
-/
module

public import PercLib.CriticalLRP.Analysis.ClusterVolumeTail.I16Assembly.Capstone
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I415.Main
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I420.Alternatives.Main
public import PercLib.CriticalLRP.Analysis.OpenTriangle.Case23
public import PercLib.CriticalLRP.Analysis.Cutoff.PowerLawCase2.Main
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.TriangleFromHD.Main

/-! # Moment and chi-square assembly for Theorem I.1.6 -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.TheoremI16

open PercLib.CriticalLRP Orchestration
open PercLib.CriticalLRP.VolumeMoments.HigherMoments

/-- A positive raw power-law limit is the ratio-one input used by the existing
I.1.6 assembly. -/
theorem normalized_secondMoment_of_limit (M : SourceModelData) {A : ℝ}
    (hA : 0 < A)
    (h : Tendsto (fun r : ℝ => (M.cutMoment 2 r).toReal / r ^ (3 * M.α))
      atTop (𝓝 A)) :
    Tendsto (fun r : ℝ => SmxM7.mom M 2 r / (A * r ^ (3 * M.α)))
      atTop (𝓝 1) := by
  have hdiv := h.div_const A
  rw [div_self hA.ne'] at hdiv
  refine hdiv.congr' (Eventually.of_forall fun r => ?_)
  simp only [SmxM7.mom]
  field_simp

/-- The all-order output of the accepted I.4.20 alternatives in the exact
`mixedMoment` spelling of the downstream I.1.6 assembly. -/
theorem h420_of_three_alternatives (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hphase : 3 * M.α < (M.d : ℝ) ∨
      ((M.d : ℝ) = 3 * M.α ∧ Hydro M) ∨
      (TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤ ∧
        Tendsto (fun r : ℝ => (M.nablaTail r).toReal) atTop (𝓝 0) ∧
        ∃ C : ℝ, 0 ≤ C ∧ M.CriticalVolumeTail C)) :
    ∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ => SmxM7.mom M p r /
      mixedMoment p (SmxM7.mom M) r) atTop (𝓝 1) := by
  intro p hp
  have h := (PropositionI420.propositionI420_of_three_alternatives
    M hsub htop hphase p hp).1
  refine h.congr' (Eventually.of_forall fun r => ?_)
  simp only [mixedMoment, momentRatio, SmxM7.mom, dblFact]
  ring

/-- **Theorem I.1.6, with the sharp source-proposition outputs visible.**

The Hydro-only marginal alternative is deliberately absent: Proposition I.4.15
there supplies regular variation, not the positive constant limit required by
(I.1.6). In the triangle branch `hlogH` is the second, logarithmic-error
conclusion of Proposition I.4.2 and `CriticalVolumeTail` is the cited uncut
critical `n⁻¹ᐟ²` envelope, not the desired first-order tail asymptotic.

The result includes both displays of Theorem I.1.6 and the chi-squared weak
limit of Remark I.1.7. Critical-cluster finiteness is an explicit source-law
input. Restoration is proved inside `I16Assembly.Capstone` from I.3.1. -/
theorem theorem_I_1_6_of_sharp_alternatives (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hfin : ∀ᵐ ω ∂M.criticalLaw, clusterVol ω (0 : M.V) ≠ ⊤)
    (hphase : 3 * M.α < (M.d : ℝ) ∨
      (TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤ ∧
        Analysis.IsLogErrorFunction (fun r : ℝ => (M.nablaTail r).toReal) ∧
        Analysis.LogarithmicallyIntegrable M.p2H ∧
        ∃ C : ℝ, 0 ≤ C ∧ M.CriticalVolumeTail C)) :
    ∃ A : ℝ, 0 < A ∧
      (∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ => (M.cutMoment p r).toReal /
        I16rhs M A p r) atTop (𝓝 1)) ∧
      (∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ => M.cutMoment p r /
        ENNReal.ofReal (I16rhs M A p r)) atTop (𝓝 1)) ∧
      Tendsto (fun n : ℕ => M.tailProb n /
        (M.α / (M.betaCrit : ℝ) * Real.sqrt (2 / (Real.pi * A)) *
          (1 / Real.sqrt (n : ℝ)))) atTop (𝓝 1) ∧
      Tendsto (SwarmM1.modelSB M
        (SmxM7.momentFinite_of_subcritical M
          (PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop) hsub)) atTop
        (𝓝 (Measure.toProbabilityMeasure PercLib.CriticalLRP.Anchor.Qinf)) := by
  have hβR : 0 < (M.betaCrit : ℝ) :=
    PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hβ : 0 < M.betaCrit := by exact_mod_cast hβR
  have h1 : Tendsto (fun r : ℝ => SmxM7.mom M 1 r /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) := by
    rcases hphase with hcase1 | hcase3
    · have h := (PropositionI42Source.caseOne M hcase1 hsub htop).2.1
      simpa only [SmxM7.mom, SourceModelData.cutMassReal,
        M.cutMassAt_zero_eq_cutMoment] using h
    · have h := (PropositionI42Source.caseThree M hsub htop
        hcase3.1 hcase3.2.1.2).2
      simpa only [SmxM7.mom, SourceModelData.cutMassReal,
        M.cutMassAt_zero_eq_cutMoment] using h
  have h420 : ∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ => SmxM7.mom M p r /
      mixedMoment p (SmxM7.mom M) r) atTop (𝓝 1) := by
    apply h420_of_three_alternatives M hsub htop
    rcases hphase with hcase1 | hcase3
    · exact Or.inl hcase1
    · obtain ⟨hTri, hlogNabla, _hlogH, C, hC, hVolTail⟩ := hcase3
      exact Or.inr (Or.inr ⟨hTri, hlogNabla.2, C, hC, hVolTail⟩)
  obtain ⟨A₂, hA₂, hlim₂⟩ :=
    PropositionI415.secondMoment_asymptotic_of_sharp_alternatives
      M hsub htop hphase
  have h2 := normalized_secondMoment_of_limit M hA₂ hlim₂
  have hc : 0 < M.α / (M.betaCrit : ℝ) := div_pos M.hα hβR
  let A : ℝ := A₂ / (M.α / (M.betaCrit : ℝ))
  have hA : 0 < A := div_pos hA₂ hc
  have hρ : Tendsto (fun r : ℝ => SmxM7.meanRatio M r /
      (A * r ^ (2 * M.α))) atTop (𝓝 1) := by
    exact SmxM7.tendsto_meanRatio_of_printed M hA₂ hc M.hα h1 h2
  have hnePow := SmxM7.momentFinite_of_subcritical M hβ hsub
  have hmom := SmxM7.theorem_I_1_6_of_moment_propositions M hA hβR hsub hfin h1 hρ h420
  have hreal := SmxM7.real_asymptotic_of_source_propositions
    M hA hβR hnePow h1 hρ h420
  have h16 := SmxM7.I16_of_moment_asymptotics M hnePow hreal
  have hweak := SwarmM1.model_tendsto_Qinf_of_I16 M hA hβR hnePow h16
  have hreal' : ∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ =>
      (M.cutMoment p r).toReal / I16rhs M A p r) atTop (𝓝 1) := by
    simpa only [I16rhs, dblFact, SmxM7.mom] using hreal
  exact ⟨A, hA, hreal', hmom.1, hmom.2, hweak⟩

end PercLib.CriticalLRP.TheoremI16

set_option linter.hashCommand false
#print axioms PercLib.CriticalLRP.TheoremI16.normalized_secondMoment_of_limit
#print axioms PercLib.CriticalLRP.TheoremI16.h420_of_three_alternatives
#print axioms PercLib.CriticalLRP.TheoremI16.theorem_I_1_6_of_sharp_alternatives
