/- Model assembly for the marginal I.4.10 bootstrap. -/
module

public import PercLib.CriticalLRP.Analysis.Cutoff.AllSubcritical.Basic
public import PercLib.CriticalLRP.VolumeMoments.I410.Arbitrary
public import PercLib.CriticalLRP.VolumeMoments.I410.AdditiveBootstrap
public import PercLib.CriticalLRP.VolumeMoments.I410.CornerAssembly

/-!
# Hutchcroft Lemma I.4.10: supporting analysis in Capstone.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology Asymptotics

namespace PercLib.CriticalLRP.LemmaI410Assembly

open Orchestration

/-- Critical first-moment bound from the actual variable-intensity compact AC
and standardized a.e. ODE.  The normalized error input is proved, not assumed. -/
theorem critical_bound_of_add_delta_source_of_ac_ae (M : SourceModelData)
    (hβc : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M)
    (hac : ∀ β r R, (M.betaCrit : ℝ) / 2 ≤ β → β ≤ (M.betaCrit : ℝ) → 1 ≤ r → r ≤ R →
      AbsolutelyContinuousOnInterval
        (fun s => (M.cutMassAtBeta β.toNNReal s 0).toReal) r R)
    (hae : ∀ β r, (M.betaCrit : ℝ) / 2 ≤ β → β ≤ (M.betaCrit : ℝ) → 0 < r →
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ici r)),
        HasDerivAt (fun s => (M.cutMassAtBeta β.toNNReal s 0).toReal)
          ((1 - PivotFlux.cutErrorAt M β.toNNReal t) * β * t ^ (-M.α - 1) *
            ((M.cutMassAtBeta β.toNNReal t 0).toReal) ^ 2) t) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r, R ≤ r →
      (M.cutMoment 1 r).toReal ≤ 2 * M.α / (M.betaCrit : ℝ) * r ^ M.α := by
  have hβcR : (0 : ℝ) < (M.betaCrit : ℝ) := by exact_mod_cast hβc
  obtain ⟨δ₀, δ₁, hδ₀, hδ₁, herr⟩ :=
    LemmaI410Model.exists_uniform_cutErrorAt_add_delta M hβcR hsub hd hH
  have hthreshold : ∀ β : ℝ, (M.betaCrit : ℝ) / 2 ≤ β → β < (M.betaCrit : ℝ) →
      ∃ r₀ : ℝ, 1 ≤ r₀ ∧
        (∀ r, r₀ ≤ r → (M.cutMassAtBeta β.toNNReal r 0).toReal ≤
          2 * M.α / β * r ^ M.α) ∧
        (∀ b : ℝ, 1 ≤ b → (∀ r, b ≤ r →
          (M.cutMassAtBeta β.toNNReal r 0).toReal ≤ 2 * M.α / β * r ^ M.α) →
            r₀ ≤ b) := by
    intro β hβlo hβhi
    have hβ0 : 0 < β := by linarith
    have hlt : β.toNNReal < M.betaCrit := by
      simpa using (Real.toNNReal_lt_toNNReal_iff hβcR).2 hβhi
    have hF : ∀ r : ℝ, M.cutMassAtBeta β.toNNReal r 0 ≤ M.uncutMean β.toNNReal := by
      intro r
      by_cases hr : 0 ≤ r
      · exact M.cutMassAtBeta_le_law hr 0
      · exact (M.cutMassAtBeta_mono_radius β.toNNReal (le_of_not_ge hr)).trans
          (M.cutMassAtBeta_le_law (r := 0) le_rfl 0)
    exact exists_minimal_eventual_rpow_bound M.hα hβ0 (hsub _ hlt) hF
      (fun _ _ h => M.cutMassAtBeta_mono_radius β.toNNReal h)
  have hthresholdTotal : ∀ β : ℝ, ∃ r₀ : ℝ,
      (((M.betaCrit : ℝ) / 2 ≤ β ∧ β < (M.betaCrit : ℝ)) → 1 ≤ r₀) ∧
      (((M.betaCrit : ℝ) / 2 ≤ β ∧ β < (M.betaCrit : ℝ)) → ∀ r, r₀ ≤ r →
        (M.cutMassAtBeta β.toNNReal r 0).toReal ≤ 2 * M.α / β * r ^ M.α) ∧
      (((M.betaCrit : ℝ) / 2 ≤ β ∧ β < (M.betaCrit : ℝ)) → ∀ b : ℝ, 1 ≤ b →
        (∀ r, b ≤ r → (M.cutMassAtBeta β.toNNReal r 0).toReal ≤
          2 * M.α / β * r ^ M.α) → r₀ ≤ b) := by
    intro β
    by_cases h : (M.betaCrit : ℝ) / 2 ≤ β ∧ β < (M.betaCrit : ℝ)
    · obtain ⟨r₀, h1, hb, hm⟩ := hthreshold β h.1 h.2
      exact ⟨r₀, fun _ => h1, fun _ => hb, fun _ => hm⟩
    · exact ⟨1, fun hc => (h hc).elim, fun hc => (h hc).elim, fun hc => (h hc).elim⟩
  let r₀ : ℝ → ℝ := fun β => Classical.choose (hthresholdTotal β)
  have hr₀1 : ∀ β : ℝ, (M.betaCrit : ℝ) / 2 ≤ β → β < (M.betaCrit : ℝ) →
      1 ≤ r₀ β := by
    intro β hβlo hβhi
    exact (Classical.choose_spec (hthresholdTotal β)).1 ⟨hβlo, hβhi⟩
  have hbdd : ∀ β r : ℝ, (M.betaCrit : ℝ) / 2 ≤ β → β < (M.betaCrit : ℝ) →
      r₀ β ≤ r → (M.cutMassAtBeta β.toNNReal r 0).toReal ≤
        2 * M.α / β * r ^ M.α := by
    intro β r hβlo hβhi hr
    exact (Classical.choose_spec (hthresholdTotal β)).2.1 ⟨hβlo, hβhi⟩ r hr
  have hmin : ∀ β b : ℝ, (M.betaCrit : ℝ) / 2 ≤ β → β < (M.betaCrit : ℝ) →
      1 ≤ b → (∀ r, b ≤ r → (M.cutMassAtBeta β.toNNReal r 0).toReal ≤
        2 * M.α / β * r ^ M.α) → r₀ β ≤ b := by
    intro β b hβlo hβhi hb hbound
    exact (Classical.choose_spec (hthresholdTotal β)).2.2 ⟨hβlo, hβhi⟩ b hb hbound
  let F : ℝ → ℝ → ℝ := fun β r => (M.cutMassAtBeta β.toNNReal r 0).toReal
  have hpos : ∀ β r : ℝ, (M.betaCrit : ℝ) / 2 ≤ β → β ≤ (M.betaCrit : ℝ) →
      1 ≤ r → 0 < F β r := by
    intro β r hβlo hβhi hr
    exact cutMassAtBeta_toReal_pos M hβc hsub hβlo hβhi (by linarith)
  have hmono : ∀ β r s : ℝ, (M.betaCrit : ℝ) / 2 ≤ β → β ≤ (M.betaCrit : ℝ) →
      1 ≤ r → r ≤ s → F β r ≤ F β s := by
    intro β r s hβlo hβhi _hr hrs
    exact cutMassAtBeta_toReal_mono_radius M hβc hsub hβlo hβhi hrs (by linarith)
  have hmeet : ∀ r : ℝ, 1 ≤ r →
      Tendsto (fun β => F β r) (𝓝[<] (M.betaCrit : ℝ))
        (𝓝 (F (M.betaCrit : ℝ) r)) := by
    intro r hr
    simpa only [F, Real.toNNReal_coe] using
      tendsto_cutMassAtBeta_toReal_left M hβc hsub (by linarith : 0 < r)
  have hemeas : ∀ β : ℝ, Measurable (fun r => PivotFlux.cutErrorAt M β.toNNReal r) := by
    intro β
    exact I49AllSubcritical.measurable_cutErrorAt M β.toNNReal
  have hc := VolumeMoments.LemmaI410.critical_bound_of_add_delta_ae
    (F := F) (e := fun β r => PivotFlux.cutErrorAt M β.toNNReal r) (r₀ := r₀)
    (q := (2 : ℝ)) M.hα hβcR (by norm_num) hδ₀ hδ₁
    (fun β r R hlo hhi hr hR => hac β r R hlo hhi hr hR)
    (fun β r hlo hhi hr => hae β r hlo hhi hr)
    (fun β => hemeas β) hpos hmono
    (fun β r hlo hhi hr => herr β r hlo hhi hr) hr₀1 hbdd hmin hmeet
  obtain ⟨R, hR, hbound⟩ := hc
  refine ⟨R, hR, fun r hr => ?_⟩
  have h := hbound r hr
  simpa only [F, Real.toNNReal_coe, M.cutMassAtBeta_betaCrit,
    M.cutMoment_one_eq_cutMassAt] using h

/-- Actual model conclusion from the remaining analytic interface. -/
theorem tendsto_cutE1_of_add_delta_source_of_ac_ae (M : SourceModelData)
    (hβc : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M)
    (hac : ∀ β r R, (M.betaCrit : ℝ) / 2 ≤ β → β ≤ (M.betaCrit : ℝ) → 1 ≤ r → r ≤ R →
      AbsolutelyContinuousOnInterval
        (fun s => (M.cutMassAtBeta β.toNNReal s 0).toReal) r R)
    (hae : ∀ β r, (M.betaCrit : ℝ) / 2 ≤ β → β ≤ (M.betaCrit : ℝ) → 0 < r →
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ici r)),
        HasDerivAt (fun s => (M.cutMassAtBeta β.toNNReal s 0).toReal)
          ((1 - PivotFlux.cutErrorAt M β.toNNReal t) * β * t ^ (-M.α - 1) *
            ((M.cutMassAtBeta β.toNNReal t 0).toReal) ^ 2) t) :
    Tendsto (PivotFlux.cutE1 M) atTop (𝓝 0) := by
  obtain ⟨R, hR, hbound⟩ := critical_bound_of_add_delta_source_of_ac_ae
    M hβc hsub hd hH hac hae
  have hβcR : (0 : ℝ) < (M.betaCrit : ℝ) := by exact_mod_cast hβc
  have hA : 0 < 2 * M.α / (M.betaCrit : ℝ) :=
    div_pos (mul_pos (by norm_num) M.hα) hβcR
  exact LemmaI410Model.tendsto_cutE1_of_critical_bound M hβc hsub hd hH
    (A := 2 * M.α / (M.betaCrit : ℝ)) (R := R) hA hR hbound

end PercLib.CriticalLRP.LemmaI410Assembly
