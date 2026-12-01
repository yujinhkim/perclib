/-
Bounded support step for Lemma I.5.17 of T. Hutchcroft,
"Critical long-range percolation I: High effective dimension", arXiv:2508.18807v1.

The explicit exponential--Gaussian mixture is absolutely continuous whenever its Gaussian base
is absolutely continuous with respect to the ambient additive Haar measure.  Nonzero spatial
rescalings preserve null sets, and the exponential law is supported on positive times.  The
nondegenerate real Gaussian supplies a concrete instance.  The stable-jump case of I.5.17 is not
addressed here.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.GaussianMGF
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Absolute continuity and a density for the exponential--Gaussian mixture

This module proves the Gaussian/Laplace support step within I.5.17. Positive exponential times
ensure that the spatial rescaling is nonzero almost everywhere, so absolute continuity passes from
the Gaussian base to the actual mixture carrier. The Dirac-base boundary is kept separate.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology Pointwise

namespace PercLib.CriticalLRP.LevyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The exponential law constructed in `Dispersion.lean` is supported on positive times. -/
theorem ae_pos_expOne : ∀ᵐ t : ℝ ∂expOne, 0 < t := by
  have hac : expOne ≪ volume.restrict (Ioi (0 : ℝ)) :=
    withDensity_absolutelyContinuous _ _
  exact hac.ae_le (ae_restrict_mem measurableSet_Ioi)

/-- A nonzero scalar rescaling of a measure absolutely continuous with respect to additive Haar
measure remains absolutely continuous with respect to that Haar measure. -/
theorem absolutelyContinuous_map_smul_of_ne_zero (μ : Measure E) [μ.IsAddHaarMeasure]
    (γ : Measure E) (hγ : γ ≪ μ) {c : ℝ} (hc : c ≠ 0) :
    Measure.map (c • ·) γ ≪ μ :=
  ((Measure.quasiMeasurePreserving_smul μ hc).mono_left hγ).absolutelyContinuous

/-- **Gaussian/Laplace support step for Lemma I.5.17.**  If the Gaussian base `γ` is absolutely
continuous with respect to additive Haar measure `μ`, then its actual exponential-time mixture
`expGaussianMixture γ` is also absolutely continuous with respect to `μ`. -/
theorem expGaussianMixture_absolutelyContinuous (μ : Measure E) [μ.IsAddHaarMeasure]
    (γ : Measure E) [SFinite γ] (hγ : γ ≪ μ) : expGaussianMixture γ ≪ μ := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hμs => ?_
  rw [expGaussianMixture, Measure.map_apply measurable_expGaussianMixture_map hs,
    Measure.prod_apply (measurable_expGaussianMixture_map hs)]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_pos_expOne] with t ht
  change γ ((fun z : E => Real.sqrt t • z) ⁻¹' s) = 0
  rw [← Measure.map_apply (measurable_const_smul (Real.sqrt t)) hs]
  exact absolutelyContinuous_map_smul_of_ne_zero μ γ hγ (Real.sqrt_ne_zero'.mpr ht) hμs

/-- The density `κ` used after Lemma I.5.17 exists for the actual exponential--Gaussian mixture:
its Radon--Nikodym derivative with respect to the ambient additive Haar measure is measurable and
reconstructs the mixture by `withDensity`. -/
theorem expGaussianMixture_exists_density (μ : Measure E) [μ.IsAddHaarMeasure]
    (γ : Measure E) [SFinite γ] (hγ : γ ≪ μ) :
    ∃ κ : E → ℝ≥0∞, Measurable κ ∧ μ.withDensity κ = expGaussianMixture γ := by
  let _ : SFinite (expGaussianMixture γ) := by
    unfold expGaussianMixture
    infer_instance
  refine ⟨(expGaussianMixture γ).rnDeriv μ, Measure.measurable_rnDeriv _ _, ?_⟩
  exact Measure.withDensity_rnDeriv_eq _ _ (expGaussianMixture_absolutelyContinuous μ γ hγ)

/-- Non-vacuous one-dimensional Gaussian/Laplace instance of I.5.17: every nondegenerate real
Gaussian has an absolutely continuous exponential-time mixture with respect to Lebesgue measure. -/
theorem expGaussianMixture_gaussianReal_absolutelyContinuous (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    expGaussianMixture (gaussianReal m v) ≪ volume :=
  expGaussianMixture_absolutelyContinuous volume (gaussianReal m v)
    (gaussianReal_absolutelyContinuous m hv)

/-- Compiled non-vacuity check at the source's centred unit Gaussian covariance. -/
example : expGaussianMixture (gaussianReal 0 1) ≪ volume :=
  expGaussianMixture_gaussianReal_absolutelyContinuous 0 one_ne_zero

/-- At the other boundary, the degenerate Gaussian carrier is exactly the Dirac measure at zero.
In particular, absolute continuity cannot be asserted for an arbitrary Gaussian base without a
nondegeneracy or absolute-continuity hypothesis. -/
theorem expGaussianMixture_dirac_zero :
    expGaussianMixture (Measure.dirac (0 : E)) = Measure.dirac 0 := by
  rw [expGaussianMixture, Measure.prod_dirac,
    Measure.map_map measurable_expGaussianMixture_map measurable_prodMk_right]
  have hfun : ((fun p : ℝ × E => Real.sqrt p.1 • p.2) ∘
      fun x : ℝ => (x, (0 : E))) = fun _ : ℝ => (0 : E) := by
    funext x
    simp
  rw [hfun, Measure.map_const, expOne_univ, one_smul]

/-- The one-dimensional degenerate Gaussian mixture is singular, not absolutely continuous, with
respect to Lebesgue measure. -/
theorem not_expGaussianMixture_dirac_zero_absolutelyContinuous_real :
    ¬ expGaussianMixture (Measure.dirac (0 : ℝ)) ≪ volume := by
  rw [expGaussianMixture_dirac_zero]
  intro h
  have hnull : volume ({0} : Set ℝ) = 0 := by simp
  have := h hnull
  simp at this

set_option linter.hashCommand false

#print axioms ae_pos_expOne
#print axioms absolutelyContinuous_map_smul_of_ne_zero
#print axioms expGaussianMixture_absolutelyContinuous
#print axioms expGaussianMixture_exists_density
#print axioms expGaussianMixture_gaussianReal_absolutelyContinuous
#print axioms expGaussianMixture_dirac_zero
#print axioms not_expGaussianMixture_dirac_zero_absolutelyContinuous_real

end PercLib.CriticalLRP.LevyAnalysis
