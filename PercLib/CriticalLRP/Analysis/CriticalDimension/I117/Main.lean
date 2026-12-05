/-
Conditional scale and diagonal-limit assembly for Theorem I.1.17.
-/
module

public import PercLib.CriticalLRP.Analysis.CriticalDimension.I117.Defs
public import PercLib.CriticalLRP.Analysis.CriticalDimension.RVFacts
public import PercLib.CriticalLRP.Analysis.I32Endpoint

/-!
# Scale asymptotics and the fixed-scale diagonal argument for I.1.17

The main model theorem below consumes exactly the existing named
`SubcriticalFiniteMean` and uncut critical-mean-divergence gap inputs, together
with `d = 3α < 6` and `Hydro`.  It proves the source's scale identities,
regular variation and radial limits.  It does not assert the spatial
superprocess limit or construct its canonical excursion measure.

The final theorem is the standalone fixed-`s` diagonal argument used to pass
from a cutoff iterated limit to an uncut limit under the added-mass error
quantifier.  It deliberately does not hide that error bound in a global axiom.
-/

set_option linter.hashCommand false

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.I117

open PercLib.CriticalLRP Orchestration Analysis
open PercLib.CriticalLRP.LevyAnalysis

/-- The first cutoff moment is strictly positive whenever the normalized first
moment asymptotic is available. -/
theorem zeta_pos_of_firstMoment (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) (r : ℝ) :
    0 < zeta M r := by
  have h1 := TheoremI115.mom_one_pos_of_firstMoment M hP r
  have h2 := TheoremI115.mom_two_pos_of_firstMoment M hP r
  rw [TheoremI115.mom_eq_toReal] at h1 h2
  unfold zeta
  exact mul_pos (by norm_num) (div_pos h2 h1)

/-- The inverse intensity scale is strictly positive under the same input. -/
theorem eta_pos_of_firstMoment (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) (r : ℝ) :
    0 < eta M r := by
  have h1 := TheoremI115.mom_one_pos_of_firstMoment M hP r
  have h2 := TheoremI115.mom_two_pos_of_firstMoment M hP r
  rw [TheoremI115.mom_eq_toReal] at h1 h2
  unfold eta
  exact mul_pos (by norm_num) (div_pos (sq_pos_of_pos h1) h2)

/-- The scales are measurable functions of the cutoff radius. -/
theorem zeta_measurable_of_firstMoment (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) :
    Measurable (zeta M) := by
  have hm1 := M.measurable_cutMoment_toReal 1
    (TheoremI115.moment_ne_top_of_firstMoment M hP 1)
  have hm2 := M.measurable_cutMoment_toReal 2
    (TheoremI115.moment_ne_top_of_firstMoment M hP 2)
  unfold zeta
  fun_prop

/-- The inverse intensity scale is measurable. -/
theorem eta_measurable_of_firstMoment (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) :
    Measurable (eta M) := by
  have hm1 := M.measurable_cutMoment_toReal 1
    (TheoremI115.moment_ne_top_of_firstMoment M hP 1)
  have hm2 := M.measurable_cutMoment_toReal 2
    (TheoremI115.moment_ne_top_of_firstMoment M hP 2)
  unfold eta
  fun_prop

/-- Exact normalization identity `η(r) ζ(r) = E_r|K|`. -/
theorem eta_mul_zeta_of_firstMoment (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) (r : ℝ) :
    eta M r * zeta M r = (M.cutMoment 1 r).toReal := by
  have h1 := TheoremI115.mom_one_pos_of_firstMoment M hP r
  have h2 := TheoremI115.mom_two_pos_of_firstMoment M hP r
  rw [TheoremI115.mom_eq_toReal] at h1 h2
  unfold eta zeta
  field_simp [h1.ne', h2.ne']

/-- The alternative intensity-scale formula `η(r) = E_r|K| / ζ(r)`. -/
theorem eta_eq_moment_div_zeta_of_firstMoment (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) (r : ℝ) :
    eta M r = (M.cutMoment 1 r).toReal / zeta M r := by
  apply (eq_div_iff (zeta_pos_of_firstMoment M hP r).ne').2
  exact eta_mul_zeta_of_firstMoment M hP r

/-- The source regime `d = 3α < 6` is entirely in the stable branch. -/
theorem alpha_lt_two_of_regime (M : SourceModelData)
    (hd : (M.d : ℝ) = 3 * M.α) (hd6 : (M.d : ℝ) < 6) : M.α < 2 := by
  linarith [M.hα]

/-- Exact regular-variation clause of Theorem I.1.17, using only its named
moment inputs and the critical-dimension `Hydro` regime. -/
theorem zeta_eta_regularlyVarying_of_regime (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (hd6 : (M.d : ℝ) < 6) (hH : Hydro M) :
    RegularlyVaryingAtTop (zeta M) (2 * M.α) ∧
      RegularlyVaryingAtTop (eta M) (-M.α) := by
  have _hα2 : M.α < 2 := alpha_lt_two_of_regime M hd hd6
  change RegularlyVaryingAtTop
      (fun r : ℝ => (1 / 4) * ((M.cutMoment 2 r).toReal / (M.cutMoment 1 r).toReal))
      (2 * M.α) ∧
    RegularlyVaryingAtTop
      (fun r : ℝ => 4 * ((M.cutMoment 1 r).toReal ^ 2 / (M.cutMoment 2 r).toReal))
      (-M.α)
  exact Orchestration.HDRegime.zeta_eta_regularlyVarying_of_caseTwo M hsub htop hd hH

/-- The volume scale tends to infinity in the critical-dimension regime. -/
theorem tendsto_zeta_atTop_of_regime (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (hd6 : (M.d : ℝ) < 6) (hH : Hydro M) :
    Tendsto (zeta M) atTop atTop := by
  have hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) :=
    (PropositionI42Source.caseTwo M hsub htop hd hH).2.2
  have hrv := (zeta_eta_regularlyVarying_of_regime M hsub htop hd hd6 hH).1
  have hm := zeta_measurable_of_firstMoment M hP
  have hzero0 := I32Endpoint.tendsto_div_rpow_zero_of_regularlyVarying
    (f := fun r => (zeta M r)⁻¹) (ρ := -(2 * M.α)) (σ := 0)
    hm.inv hrv.inv (by linarith [M.hα])
  have hzero : Tendsto (fun r => (zeta M r)⁻¹) atTop (𝓝 0) := by
    simpa only [Real.rpow_zero, div_one] using hzero0
  have hgt : Tendsto (fun r => (zeta M r)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hzero, Eventually.of_forall fun r =>
      inv_pos.mpr (zeta_pos_of_firstMoment M hP r)⟩
  have heq : (fun r => ((zeta M r)⁻¹)⁻¹) = zeta M := by
    funext r
    exact inv_inv _
  rw [← heq]
  exact hgt.inv_tendsto_nhdsGT_zero

/-- The inverse intensity scale tends to zero in the same regime. -/
theorem tendsto_eta_zero_of_regime (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (hd6 : (M.d : ℝ) < 6) (hH : Hydro M) :
    Tendsto (eta M) atTop (𝓝 0) := by
  have hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) :=
    (PropositionI42Source.caseTwo M hsub htop hd hH).2.2
  have hrv := (zeta_eta_regularlyVarying_of_regime M hsub htop hd hd6 hH).2
  have hzero := I32Endpoint.tendsto_div_rpow_zero_of_regularlyVarying
    (f := eta M) (ρ := -M.α) (σ := 0)
    (eta_measurable_of_firstMoment M hP) hrv (by linarith [M.hα])
  simpa only [Real.rpow_zero, div_one] using hzero

/-- **The complete scale/normalization clause of Theorem I.1.17.** This is the
part of the numbered theorem available from the current cutoff-moment
library. It deliberately stops before the random-measure weak limit. -/
theorem theorem_I_1_17_scale_package (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (hd6 : (M.d : ℝ) < 6) (hH : Hydro M) :
    RegularlyVaryingAtTop (zeta M) (2 * M.α) ∧
      RegularlyVaryingAtTop (eta M) (-M.α) ∧
      Tendsto (zeta M) atTop atTop ∧ Tendsto (eta M) atTop (𝓝 0) ∧
      (∀ r : ℝ, eta M r * zeta M r = (M.cutMoment 1 r).toReal) := by
  have hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) :=
    (PropositionI42Source.caseTwo M hsub htop hd hH).2.2
  have hrv := zeta_eta_regularlyVarying_of_regime M hsub htop hd hd6 hH
  exact ⟨hrv.1, hrv.2, tendsto_zeta_atTop_of_regime M hsub htop hd hd6 hH,
    tendsto_eta_zero_of_regime M hsub htop hd hd6 hH,
    eta_mul_zeta_of_firstMoment M hP⟩

/-- **Fixed-scale diagonal transfer.** If every cutoff family has an internal
radius limit, those limits have an outer limit `c`, and the uncut/cutoff error
is eventually at most `ε` at a fixed sufficiently large scale, then the uncut
family itself converges to `c`.

The quantifier order is exactly the one needed to avoid substituting a
radius-dependent sequence `s_R` for the source's fixed `s`. -/
theorem tendsto_uncut_of_iterated_tendsto_of_eventually_error
    {X : Type*} [PseudoMetricSpace X] {Ucut : ℝ → ℝ → X} {Uuncut : ℝ → X}
    {L : ℝ → X} {c : X}
    (hinner : ∀ s : ℝ, Tendsto (Ucut s) atTop (𝓝 (L s)))
    (houter : Tendsto L atTop (𝓝 c))
    (herror : ∀ ε : ℝ, 0 < ε → ∃ s₀ : ℝ, ∀ s : ℝ, s₀ ≤ s →
      ∀ᶠ R : ℝ in atTop, dist (Uuncut R) (Ucut s R) ≤ ε) :
    Tendsto Uuncut atTop (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨s₀, hs₀⟩ := herror (ε / 3) (by positivity)
  have hc_event : ∀ᶠ s : ℝ in atTop, dist (L s) c < ε / 3 :=
    houter.eventually (Metric.ball_mem_nhds (ε := ε / 3) c (by positivity))
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 hc_event
  let s := max s₀ s₁
  have hs0 : s₀ ≤ s := le_max_left _ _
  have hs1 : s₁ ≤ s := le_max_right _ _
  have hsc : dist (L s) c < ε / 3 := hs₁ s hs1
  have he := hs₀ s hs0
  have hi := (hinner s).eventually (Metric.ball_mem_nhds (ε := ε / 3) (L s) (by positivity))
  filter_upwards [he, hi] with R hRe hRi
  calc
    dist (Uuncut R) c ≤ dist (Uuncut R) (Ucut s R) + dist (Ucut s R) c :=
      dist_triangle _ _ _
    _ ≤ dist (Uuncut R) (Ucut s R) +
        (dist (Ucut s R) (L s) + dist (L s) c) := by
      gcongr
      exact dist_triangle _ _ _
    _ < ε / 3 + (ε / 3 + ε / 3) := by
      linarith
    _ = ε := by ring

end PercLib.CriticalLRP.I117

#print axioms PercLib.CriticalLRP.I117.zeta_pos_of_firstMoment
#print axioms PercLib.CriticalLRP.I117.eta_pos_of_firstMoment
#print axioms PercLib.CriticalLRP.I117.zeta_measurable_of_firstMoment
#print axioms PercLib.CriticalLRP.I117.eta_measurable_of_firstMoment
#print axioms PercLib.CriticalLRP.I117.eta_mul_zeta_of_firstMoment
#print axioms PercLib.CriticalLRP.I117.eta_eq_moment_div_zeta_of_firstMoment
#print axioms PercLib.CriticalLRP.I117.alpha_lt_two_of_regime
#print axioms PercLib.CriticalLRP.I117.zeta_eta_regularlyVarying_of_regime
#print axioms PercLib.CriticalLRP.I117.tendsto_zeta_atTop_of_regime
#print axioms PercLib.CriticalLRP.I117.tendsto_eta_zero_of_regime
#print axioms PercLib.CriticalLRP.I117.theorem_I_1_17_scale_package
#print axioms PercLib.CriticalLRP.I117.tendsto_uncut_of_iterated_tendsto_of_eventually_error
