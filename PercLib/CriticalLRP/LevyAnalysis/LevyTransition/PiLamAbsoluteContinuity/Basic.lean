/-
Integrated from Ultramath `smx57g043`, member `m6`, direction D.
Member production source revision `aede80a19b766338aed92a30e2ae13c91edf967c`;
member evidence revision `b56e2c8f51c01699db9fc84218e96eda518fb256`.
Source: Hutchcroft, arXiv:2508.18807v1, Lemma I.5.17 and Section I.5.2.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.LevyTransition.FourierInversion.Basic

/-!
# Positive-time absolute continuity of the cutoff-stable family

The fixed-time Fourier result for the literal `PiOne` law discharges the old
positive-time absolute-continuity premise for every explicitly dilated `PiLam` law.
The time-zero Dirac boundary is retained separately.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex
open scoped ENNReal NNReal Topology Pointwise BigOperators

namespace PercLib.CriticalLRP.LevyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The explicit transported density is a genuine density at every positive real time.
The former arbitrary positive-time absolute-continuity input is supplied by Fourier inversion. -/
theorem withDensity_piLamDensity_of_pos_fourier (μ : Measure E) [μ.IsAddHaarMeasure]
    {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam)
    {t : ℝ} (ht : 0 < t) :
    μ.withDensity (fun x => ENNReal.ofReal (piLamDensity μ hα hα2 lam t x)) =
      (piLamTransition μ hα hα2 lam t.toNNReal : Measure E) := by
  apply withDensity_piLamDensity_of_pos μ hα hα2 hlam ?_ ht
  intro s hs
  exact piOneTransition_absolutelyContinuous_of_pos μ hα hα2 (pos_iff_ne_zero.mpr hs)

/-- Every positive-time law in the explicit cutoff-stable family is absolutely continuous
with respect to the same arbitrary additive Haar reference measure as its Lévy density. -/
theorem piLamTransition_absolutelyContinuous_of_pos_fourier
    (μ : Measure E) [μ.IsAddHaarMeasure] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) {t : ℝ≥0} (ht : 0 < t) :
    (piLamTransition μ hα hα2 lam t : Measure E) ≪ μ := by
  have hreal : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have h := withDensity_piLamDensity_of_pos_fourier μ hα hα2 hlam hreal
  rw [Real.toNNReal_coe] at h
  rw [← h]
  exact withDensity_absolutelyContinuous _ _

/-- Exact evaluation of the transported density on every measurable set. -/
theorem setLIntegral_piLamDensity_of_pos_fourier
    (μ : Measure E) [μ.IsAddHaarMeasure] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) {t : ℝ} (ht : 0 < t)
    {s : Set E} (hs : MeasurableSet s) :
    (∫⁻ x in s, ENNReal.ofReal (piLamDensity μ hα hα2 lam t x) ∂μ) =
      (piLamTransition μ hα hα2 lam t.toNNReal : Measure E) s := by
  rw [← withDensity_apply _ hs,
    withDensity_piLamDensity_of_pos_fourier μ hα hα2 hlam ht]

/-- The transported representative is measurable in space at each fixed cutoff and time. -/
theorem measurable_piLamDensity (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (lam t : ℝ) :
    Measurable (piLamDensity μ hα hα2 lam t) := by
  unfold piLamDensity
  exact measurable_const.mul
    ((Measure.measurable_rnDeriv _ _).ennreal_toReal.comp (measurable_const_smul _))

/-- Total mass of the positive-time transported density is exactly one. -/
theorem lintegral_piLamDensity_of_pos_fourier
    (μ : Measure E) [μ.IsAddHaarMeasure] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) {t : ℝ} (ht : 0 < t) :
    (∫⁻ x, ENNReal.ofReal (piLamDensity μ hα hα2 lam t x) ∂μ) = 1 := by
  have h := setLIntegral_piLamDensity_of_pos_fourier μ hα hα2 hlam ht
    (s := Set.univ) MeasurableSet.univ
  simpa only [Measure.restrict_univ, measure_univ] using h

/-- Hence the real-valued positive-time representative is integrable, not merely an RN
formalism whose `toReal` could conceal an infinite value. -/
theorem integrable_piLamDensity_of_pos_fourier
    (μ : Measure E) [μ.IsAddHaarMeasure] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) {t : ℝ} (ht : 0 < t) :
    Integrable (piLamDensity μ hα hα2 lam t) μ := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    (measurable_piLamDensity μ hα hα2 lam t).aestronglyMeasurable
    (ae_of_all _ fun x => piLamDensity_nonneg μ hα hα2 hlam t x)).mp
  rw [lintegral_piLamDensity_of_pos_fourier μ hα hα2 hlam ht]
  exact ENNReal.one_ne_top

/-- The ordinary Bochner integral of the real transported density is also exactly one. -/
theorem integral_piLamDensity_of_pos_fourier
    (μ : Measure E) [μ.IsAddHaarMeasure] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) {t : ℝ} (ht : 0 < t) :
    (∫ x, piLamDensity μ hα hα2 lam t x ∂μ) = 1 := by
  apply ENNReal.ofReal_eq_one.mp
  rw [ofReal_integral_eq_lintegral_ofReal
    (integrable_piLamDensity_of_pos_fourier μ hα hα2 hlam ht)
    (ae_of_all _ fun x => piLamDensity_nonneg μ hα hα2 hlam t x)]
  exact lintegral_piLamDensity_of_pos_fourier μ hα hα2 hlam ht

/-- A law with the exact `PiLam` characteristic function inherits positive-time absolute
continuity.  This is measure equality by characteristic-function uniqueness, not a chosen-law
substitution or an additional absolute-continuity premise. -/
theorem absolutelyContinuous_of_charFun_piLam_fourier
    (μ : Measure E) [μ.IsAddHaarMeasure] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) {t : ℝ≥0} (ht : 0 < t)
    (ν : ProbabilityMeasure E)
    (hν : ∀ u : E, charFun (ν : Measure E) u =
      Complex.exp (-(t : ℂ) * (levyPsi (PiLam α lam μ) u : ℂ))) :
    (ν : Measure E) ≪ μ := by
  rw [eq_piLamTransition_of_charFun μ hα hα2 hlam t ν hν]
  exact piLamTransition_absolutelyContinuous_of_pos_fourier μ hα hα2 hlam ht

/-- The transported RN representative also reconstructs every law having the exact positive-time
`PiLam` characteristic function. -/
theorem withDensity_piLamDensity_eq_of_charFun_fourier
    (μ : Measure E) [μ.IsAddHaarMeasure] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) {t : ℝ} (ht : 0 < t)
    (ν : ProbabilityMeasure E)
    (hν : ∀ u : E, charFun (ν : Measure E) u =
      Complex.exp (-(t.toNNReal : ℂ) * (levyPsi (PiLam α lam μ) u : ℂ))) :
    μ.withDensity (fun x => ENNReal.ofReal (piLamDensity μ hα hα2 lam t x)) =
      (ν : Measure E) := by
  have heq := eq_piLamTransition_of_charFun μ hα hα2 hlam t.toNNReal ν hν
  rw [heq]
  exact withDensity_piLamDensity_of_pos_fourier μ hα hα2 hlam ht

/-- At time zero the explicit cutoff-stable marginal remains a Dirac law for every cutoff.
No absolute continuity is asserted at this boundary. -/
theorem piLamTransition_zero (μ : Measure E) [μ.IsAddHaarMeasure]
    {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    (piLamTransition μ hα hα2 lam 0 : Measure E) = Measure.dirac 0 := by
  rw [piLamTransition, ProbabilityMeasure.toMeasure_map]
  have htime : levyRescaleTime α lam ((0 : ℝ≥0) : ℝ) = 0 := by
    simp [levyRescaleTime]
  rw [htime, piOneTransition_zero μ hα hα2]
  simp

/-- In particular, an all-times absolute-continuity assertion for the cutoff-stable family is
false: it would give positive Dirac mass to the Haar-null origin at time zero. -/
theorem not_forall_piLamTransition_absolutelyContinuous
    (μ : Measure E) [μ.IsAddHaarMeasure] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) :
    ¬ (∀ t : ℝ≥0, (piLamTransition μ hα hα2 lam t : Measure E) ≪ μ) := by
  intro h
  have h0 := h 0 (measure_singleton (0 : E))
  rw [piLamTransition_zero μ hα hα2] at h0
  simp at h0

#print axioms withDensity_piLamDensity_of_pos_fourier
#print axioms piLamTransition_absolutelyContinuous_of_pos_fourier
#print axioms setLIntegral_piLamDensity_of_pos_fourier
#print axioms measurable_piLamDensity
#print axioms lintegral_piLamDensity_of_pos_fourier
#print axioms integrable_piLamDensity_of_pos_fourier
#print axioms integral_piLamDensity_of_pos_fourier
#print axioms absolutelyContinuous_of_charFun_piLam_fourier
#print axioms withDensity_piLamDensity_eq_of_charFun_fourier
#print axioms piLamTransition_zero
#print axioms not_forall_piLamTransition_absolutelyContinuous

end PercLib.CriticalLRP.LevyAnalysis
