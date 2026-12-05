/-
Conditional model assembly for Lemma I.4.10.  This file discharges cutoff
finiteness, positivity, monotonicity, sharpness thresholds, and left limits from
`SubcriticalFiniteMean`.  Only the source ODE and normalized error majorant
remain premises of its conditional critical-bound theorem.
-/
module

public import PercLib.CriticalLRP.VolumeMoments.I410.Scalar
public import PercLib.CriticalLRP.VolumeMoments.I410.Model
public import PercLib.CriticalLRP.SharpnessInput

/-!
# Hutchcroft Lemma I.4.10: supporting analysis in Assembly.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology Asymptotics

namespace PercLib.CriticalLRP.LemmaI410Assembly

open Orchestration

/-- Finite cutoff means on the source intensity interval `[β_c/2, β_c]`, for
use in real-valued bootstrap comparisons. -/
theorem cutMassAtBeta_toReal_ne_top (M : SourceModelData)
    (hβc : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean)
    {β : ℝ} (_hβlo : (M.betaCrit : ℝ) / 2 ≤ β) (hβhi : β ≤ (M.betaCrit : ℝ))
    {r : ℝ} (hr : 0 < r) : M.cutMassAtBeta β.toNNReal r 0 ≠ ⊤ := by
  by_cases hβlt : β < (M.betaCrit : ℝ)
  · have hlt : β.toNNReal < M.betaCrit := by
      simpa using (Real.toNNReal_lt_toNNReal_iff (by exact_mod_cast hβc)).2 hβlt
    exact ne_top_of_le_ne_top (hsub _ hlt) (M.cutMassAtBeta_le_law hr.le 0)
  · have heq : β = (M.betaCrit : ℝ) := le_antisymm hβhi (le_of_not_gt hβlt)
    rw [heq, Real.toNNReal_coe, M.cutMassAtBeta_betaCrit, M.cutMassAt_zero_eq_cutMoment]
    exact LemmaI410Model.cutMoment_one_ne_top_of_sharpness M hβc hsub hr

/-- Positivity of the real cutoff mean on the source intensity interval. -/
theorem cutMassAtBeta_toReal_pos (M : SourceModelData)
    (hβc : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean)
    {β : ℝ} (hβlo : (M.betaCrit : ℝ) / 2 ≤ β) (hβhi : β ≤ (M.betaCrit : ℝ))
    {r : ℝ} (hr : 0 < r) : 0 < (M.cutMassAtBeta β.toNNReal r 0).toReal := by
  have hfin := cutMassAtBeta_toReal_ne_top M hβc hsub hβlo hβhi hr
  have h := ENNReal.toReal_mono hfin (M.one_le_cutMassAtBeta β.toNNReal r 0)
  exact lt_of_lt_of_le zero_lt_one h

/-- Radius monotonicity of the real cutoff mean on the source interval. -/
theorem cutMassAtBeta_toReal_mono_radius (M : SourceModelData)
    (hβc : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean)
    {β : ℝ} (hβlo : (M.betaCrit : ℝ) / 2 ≤ β) (hβhi : β ≤ (M.betaCrit : ℝ))
    {r s : ℝ} (hrs : r ≤ s) (hs : 0 < s) :
    (M.cutMassAtBeta β.toNNReal r 0).toReal ≤
      (M.cutMassAtBeta β.toNNReal s 0).toReal := by
  have hfin := cutMassAtBeta_toReal_ne_top M hβc hsub hβlo hβhi hs
  exact ENNReal.toReal_mono hfin (M.cutMassAtBeta_mono_radius β.toNNReal hrs)

/-- Real-valued left continuity of the cutoff mean at `β_c`, using
sharpness only for the endpoint finiteness required by `toReal`. -/
theorem tendsto_cutMassAtBeta_toReal_left (M : SourceModelData)
    (hβc : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun β : ℝ => (M.cutMassAtBeta β.toNNReal r 0).toReal)
      (𝓝[<] (M.betaCrit : ℝ))
      (𝓝 ((M.cutMassAtBeta M.betaCrit r 0).toReal)) := by
  have hNN : Tendsto Real.toNNReal (𝓝[<] (M.betaCrit : ℝ)) (𝓝[<] M.betaCrit) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (continuous_real_toNNReal.tendsto (M.betaCrit : ℝ)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with β hβ
      simpa using (Real.toNNReal_lt_toNNReal_iff (by exact_mod_cast hβc)).2 hβ
  have hfin : M.cutMassAtBeta M.betaCrit r 0 ≠ ⊤ := by
    have h := cutMassAtBeta_toReal_ne_top M hβc hsub
      (β := (M.betaCrit : ℝ)) (by linarith) le_rfl hr
    simpa only [Real.toNNReal_coe] using h
  have hlim := M.tendsto_toReal_cutMassAtBeta hβc r 0 hfin
  have hcomp := hlim.comp hNN
  exact hcomp

/-- The model's conditional critical first-moment bound.  The only
analytic premises left are the source ODE and the normalized error bound on
`[β_c/2, β_c]`; sharpness supplies every threshold and finiteness requirement. -/
theorem critical_bound_of_source_ODE_error (M : SourceModelData)
    (hβc : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean)
    {q : ℝ} (hq : 0 < q) {η : ℝ → ℝ} {F' e : ℝ → ℝ → ℝ}
    (hηpos : ∀ r, 1 ≤ r → 0 < η r)
    (hηanti : ∀ r s, 1 ≤ r → r ≤ s → η s ≤ η r)
    (hη0 : Tendsto η atTop (𝓝 0))
    (hderiv : ∀ β r, (M.betaCrit : ℝ) / 2 ≤ β → β ≤ (M.betaCrit : ℝ) → 1 ≤ r →
      HasDerivAt (fun s => (M.cutMassAtBeta β.toNNReal s 0).toReal) (F' β r) r)
    (hODE : ∀ β r, (M.betaCrit : ℝ) / 2 ≤ β → β ≤ (M.betaCrit : ℝ) → 1 ≤ r →
      F' β r = (1 - e β r) * β * r ^ (-M.α - 1) *
        ((M.cutMassAtBeta β.toNNReal r 0).toReal) ^ 2)
    (herr : ∀ β r, (M.betaCrit : ℝ) / 2 ≤ β → β ≤ (M.betaCrit : ℝ) → 1 ≤ r →
      |e β r| ≤ (η r * r ^ (-(M.α * q))) *
        ((M.cutMassAtBeta β.toNNReal r 0).toReal /
          ((M.α / β) * r ^ M.α)) ^ q) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r, R ≤ r →
      (M.cutMoment 1 r).toReal ≤ 2 * M.α / (M.betaCrit : ℝ) * r ^ M.α := by
  have hβcR : (0 : ℝ) < (M.betaCrit : ℝ) := by exact_mod_cast hβc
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
      r₀ β ≤ r →
      (M.cutMassAtBeta β.toNNReal r 0).toReal ≤ 2 * M.α / β * r ^ M.α := by
    intro β r hβlo hβhi hr
    exact (Classical.choose_spec (hthresholdTotal β)).2.1 ⟨hβlo, hβhi⟩ r hr
  have hmin : ∀ β b : ℝ, (M.betaCrit : ℝ) / 2 ≤ β → β < (M.betaCrit : ℝ) →
      1 ≤ b →
      (∀ r, b ≤ r → (M.cutMassAtBeta β.toNNReal r 0).toReal ≤
        2 * M.α / β * r ^ M.α) → r₀ β ≤ b := by
    intro β b hβlo hβhi hb hbound
    exact (Classical.choose_spec (hthresholdTotal β)).2.2 ⟨hβlo, hβhi⟩ b hb hbound
  let F : ℝ → ℝ → ℝ := fun β r => (M.cutMassAtBeta β.toNNReal r 0).toReal
  have hpos : ∀ β r : ℝ, (M.betaCrit : ℝ) / 2 ≤ β → β ≤ (M.betaCrit : ℝ) →
      1 ≤ r →
      0 < F β r := by
    intro β r hβlo hβhi hr
    exact cutMassAtBeta_toReal_pos M hβc hsub hβlo hβhi (by linarith)
  have hmono : ∀ β r s : ℝ, (M.betaCrit : ℝ) / 2 ≤ β → β ≤ (M.betaCrit : ℝ) →
      1 ≤ r →
      r ≤ s → F β r ≤ F β s := by
    intro β r s hβlo hβhi _hr hrs
    exact cutMassAtBeta_toReal_mono_radius M hβc hsub hβlo hβhi hrs (by linarith)
  have hmeet : ∀ r : ℝ, 1 ≤ r →
      Tendsto (fun β => F β r) (𝓝[<] (M.betaCrit : ℝ)) (𝓝 (F (M.betaCrit : ℝ) r)) := by
    intro r hr
    simpa only [F, Real.toNNReal_coe] using tendsto_cutMassAtBeta_toReal_left M hβc hsub
      (by linarith : 0 < r)
  have hc := VolumeMoments.LemmaI410.critical_bound_of_eta
    (F := F) (F' := F') (e := e) (r₀ := r₀) M.hα hβcR hq hηpos hηanti hη0
    (fun β r hlo hhi hr => hderiv β r hlo hhi hr)
    (fun β r hlo hhi hr => hODE β r hlo hhi hr) hpos hmono herr hr₀1 hbdd hmin hmeet
  obtain ⟨R, hR, hbound⟩ := hc
  refine ⟨R, hR, fun r hr => ?_⟩
  have h := hbound r hr
  simpa only [F, Real.toNNReal_coe, M.cutMassAtBeta_betaCrit,
    M.cutMoment_one_eq_cutMassAt] using h

/-- Conditional model capstone.  Once the actual source ODE and normalized
marginal error are supplied, the existing uniform bootstrap and the proved
cutoff moment/tightness estimates give `𝓔₁,r → 0`. -/
theorem tendsto_cutE1_of_source_ODE_error (M : SourceModelData)
    (hβc : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M)
    {q : ℝ} (hq : 0 < q) {η : ℝ → ℝ} {F' e : ℝ → ℝ → ℝ}
    (hηpos : ∀ r, 1 ≤ r → 0 < η r)
    (hηanti : ∀ r s, 1 ≤ r → r ≤ s → η s ≤ η r)
    (hη0 : Tendsto η atTop (𝓝 0))
    (hderiv : ∀ β r, (M.betaCrit : ℝ) / 2 ≤ β → β ≤ (M.betaCrit : ℝ) → 1 ≤ r →
      HasDerivAt (fun s => (M.cutMassAtBeta β.toNNReal s 0).toReal) (F' β r) r)
    (hODE : ∀ β r, (M.betaCrit : ℝ) / 2 ≤ β → β ≤ (M.betaCrit : ℝ) → 1 ≤ r →
      F' β r = (1 - e β r) * β * r ^ (-M.α - 1) *
        ((M.cutMassAtBeta β.toNNReal r 0).toReal) ^ 2)
    (herr : ∀ β r, (M.betaCrit : ℝ) / 2 ≤ β → β ≤ (M.betaCrit : ℝ) → 1 ≤ r →
      |e β r| ≤ (η r * r ^ (-(M.α * q))) *
        ((M.cutMassAtBeta β.toNNReal r 0).toReal /
          ((M.α / β) * r ^ M.α)) ^ q) :
    Tendsto (PivotFlux.cutE1 M) atTop (𝓝 0) := by
  obtain ⟨R, hR, hbound⟩ := critical_bound_of_source_ODE_error M hβc hsub hq hηpos
    hηanti hη0 hderiv hODE herr
  have hβcR : (0 : ℝ) < (M.betaCrit : ℝ) := by exact_mod_cast hβc
  have hA : 0 < 2 * M.α / (M.betaCrit : ℝ) :=
    div_pos (mul_pos (by norm_num) M.hα) hβcR
  exact LemmaI410Model.tendsto_cutE1_of_critical_bound M hβc hsub hd hH
    (A := 2 * M.α / (M.betaCrit : ℝ)) (R := R) hA hR hbound

end PercLib.CriticalLRP.LemmaI410Assembly
