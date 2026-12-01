/-
New packet for Ultramath `smx57g043`, member `m7`.
Production review base `b56e2c8f51c01699db9fc84218e96eda518fb256`.
Source: T. Hutchcroft, arXiv:2508.18807v1, Lemma I.5.17 and its proof.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.LevyTransition.FourierInversion.Basic
public import PercLib.CriticalLRP.LevyAnalysis.GaussianMixtureSupport
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.WithDensity

/-!
# Integral mixtures of spatial laws

This module isolates the measure-theoretic mixture step in the proof of Lemma I.5.17.
An almost-everywhere domination hypothesis gives absolute continuity of a genuine measure
bind. A jointly measurable sectionwise density gives the pointwise time-integrated density
by Tonelli's theorem. Neither result infers joint measurability from separate densities.

For the stable branch, an actual Markov kernel agreeing with the positive-time PiOne laws
has the expected exponential-time characteristic function and is Haar absolutely continuous.
The kernel realization is an explicit premise: this file does not assert that the classically
chosen `levyTransition` family is a kernel, and does not claim all of Lemma I.5.17.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex
open scoped ENNReal NNReal Topology Pointwise BigOperators ProbabilityTheory

namespace PercLib.CriticalLRP.LevyAnalysis

section DominatedBind

variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]

/-- A mixture of measurable families of measures is dominated when almost every component is
 dominated. No joint density, spatial moment, or positivity hypothesis is needed. -/
theorem absolutelyContinuous_bind_of_ae (ρ : Measure T) (ν : T → Measure X) (μ : Measure X)
    (hν : AEMeasurable ν ρ) (hdom : ∀ᵐ t ∂ρ, ν t ≪ μ) :
    ρ.bind ν ≪ μ := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hμs => ?_
  rw [Measure.bind_apply hs hν]
  exact lintegral_eq_zero_of_ae_eq_zero (hdom.mono fun _t ht => ht hμs)

/-- Kernel form of `absolutelyContinuous_bind_of_ae`. -/
theorem absolutelyContinuous_comp_of_ae (ρ : Measure T) (κ : Kernel T X) (μ : Measure X)
    (hdom : ∀ᵐ t ∂ρ, κ t ≪ μ) : κ ∘ₘ ρ ≪ μ :=
  absolutelyContinuous_bind_of_ae ρ κ μ κ.measurable.aemeasurable hdom

/-- The spatial density of an integral mixture, for a jointly measurable sectionwise density. -/
noncomputable def mixtureDensity (ρ : Measure T) (f : T → X → ℝ≥0∞)
    (x : X) : ℝ≥0∞ :=
  ∫⁻ t, f t x ∂ρ

/-- Tonelli makes the time integral of a jointly measurable density spatially measurable. -/
theorem measurable_mixtureDensity (ρ : Measure T) [SFinite ρ] (f : T → X → ℝ≥0∞)
    (hf : Measurable (Function.uncurry f)) : Measurable (mixtureDensity ρ f) := by
  unfold mixtureDensity
  apply Measurable.lintegral_prod_right
  exact hf.comp measurable_swap

/-- Exact density of a measure bind under a genuine joint-measurability premise. -/
theorem withDensity_mixtureDensity_eq_bind (ρ : Measure T) [SFinite ρ]
    (μ : Measure X) [SFinite μ] (ν : T → Measure X) (hν : AEMeasurable ν ρ)
    (f : T → X → ℝ≥0∞) (hf : Measurable (Function.uncurry f))
    (hrepr : ∀ᵐ t ∂ρ, μ.withDensity (f t) = ν t) :
    μ.withDensity (mixtureDensity ρ f) = ρ.bind ν := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.bind_apply hs hν]
  calc
    (∫⁻ x in s, mixtureDensity ρ f x ∂μ) = ∫⁻ t, ∫⁻ x in s, f t x ∂μ ∂ρ := by
      simpa only [mixtureDensity, Function.uncurry] using
        (lintegral_lintegral_swap (μ := ρ) (ν := μ.restrict s)
          (f := fun t x => f t x) hf.aemeasurable).symm
    _ = ∫⁻ t, μ.withDensity (f t) s ∂ρ := by
      apply lintegral_congr
      intro t
      rw [withDensity_apply _ hs]
    _ = ∫⁻ t, ν t s ∂ρ := by
      exact lintegral_congr_ae (hrepr.mono fun _t ht =>
        congrArg (fun m : Measure X => m s) ht)

/-- The abstract RN representative of a finite dominated mixture. The domination theorem above
is what supplies the hypothesis; no time--space joint RN choice is made. -/
theorem exists_density_bind_of_ae (ρ : Measure T) (ν : T → Measure X) (μ : Measure X)
    [SFinite (ρ.bind ν)] [SigmaFinite μ]
    (hν : AEMeasurable ν ρ) (hdom : ∀ᵐ t ∂ρ, ν t ≪ μ) :
    ∃ f : X → ℝ≥0∞, Measurable f ∧ μ.withDensity f = ρ.bind ν := by
  refine ⟨(ρ.bind ν).rnDeriv μ, Measure.measurable_rnDeriv _ _, ?_⟩
  exact Measure.withDensity_rnDeriv_eq _ _ (absolutelyContinuous_bind_of_ae ρ ν μ hν hdom)

end DominatedBind

section KernelCharacteristicFunction

variable {T E : Type*} [MeasurableSpace T]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Characteristic functions integrate through a Markov-kernel probability mixture. -/
theorem charFun_comp_probability (ρ : Measure T) [IsProbabilityMeasure ρ]
    (κ : Kernel T E) [IsMarkovKernel κ] (u : E) :
    charFun (κ ∘ₘ ρ) u = ∫ t, charFun (κ t) u ∂ρ := by
  rw [charFun_apply]
  have hf : Integrable (fun x : E => Complex.exp (↑(inner ℝ x u) * Complex.I))
      (κ ∘ₘ ρ) := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards with x
    rw [Complex.norm_exp]
    simp
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  rw [Kernel.integral_comp hf]
  rfl

end KernelCharacteristicFunction

section PiOneStoppedKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Positive exponential times make a PiOne transition kernel Haar dominated. -/
theorem expOne_comp_absolutelyContinuous_piOne
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (κ : Kernel ℝ E) [IsMarkovKernel κ]
    (hκ : ∀ t : ℝ, 0 < t → κ t = (piOneTransition μ hα hα2 t.toNNReal : Measure E)) :
    κ ∘ₘ expOne ≪ μ := by
  apply absolutelyContinuous_comp_of_ae
  filter_upwards [ae_pos_expOne] with t ht
  rw [hκ t ht]
  exact piOneTransition_absolutelyContinuous_of_pos μ hα hα2
    (Real.toNNReal_pos.mpr ht)

/-- The same positive-time PiOne kernel mixture has a measurable spatial RN representative.
This is not a jointly measurable time--space representative; that stronger statement is kept
separate in `withDensity_mixtureDensity_eq_bind`. -/
theorem exists_density_expOne_comp_piOne
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (κ : Kernel ℝ E) [IsMarkovKernel κ]
    (hκ : ∀ t : ℝ, 0 < t → κ t = (piOneTransition μ hα hα2 t.toNNReal : Measure E)) :
    ∃ f : E → ℝ≥0∞, Measurable f ∧ μ.withDensity f = κ ∘ₘ expOne := by
  refine ⟨(κ ∘ₘ expOne).rnDeriv μ, Measure.measurable_rnDeriv _ _, ?_⟩
  exact Measure.withDensity_rnDeriv_eq _ _
    (expOne_comp_absolutelyContinuous_piOne μ hα hα2 κ hκ)

/-- The exponential-time mixture of PiOne transition marginals has characteristic function
`(1 + ψ)⁻¹`. This is the analytic identity needed at the stable-stopped-law interface. -/
theorem charFun_expOne_comp_piOne
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (κ : Kernel ℝ E) [IsMarkovKernel κ]
    (hκ : ∀ t : ℝ, 0 < t → κ t = (piOneTransition μ hα hα2 t.toNNReal : Measure E))
    (u : E) :
    charFun (κ ∘ₘ expOne) u = ((1 + levyPsi (PiOne α μ) u : ℝ) : ℂ)⁻¹ := by
  rw [charFun_comp_probability, integral_expOne]
  have hcongr : ∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * charFun (κ t) u =
      ∫ t in Ioi (0 : ℝ),
        (Real.exp (-t) : ℂ) *
          Complex.exp (-(t : ℂ) * (levyPsi (PiOne α μ) u : ℂ)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change (Real.exp (-t) : ℂ) * charFun (κ t) u = _
    rw [hκ t ht, charFun_piOneTransition]
    congr 3
    simp [Real.coe_toNNReal t ht.le]
  rw [hcongr]
  let a : ℝ := levyPsi (PiOne α μ) u
  have hexp : ∀ t ∈ Ioi (0 : ℝ),
      (Real.exp (-t) : ℂ) * Complex.exp (-(t : ℂ) * (a : ℂ)) =
        ((Real.exp (-((1 + a) * t)) : ℝ) : ℂ) := by
    intro t _ht
    have h2 : Complex.exp (-(t : ℂ) * (a : ℂ)) =
        ((Real.exp (-(t * a)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring_nf
    rw [h2, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 1
    ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi hexp]
  have ha : 0 ≤ a := levyPsi_nonneg _ _
  have hreal : ∫ t in Ioi (0 : ℝ), Real.exp (-((1 + a) * t)) = (1 + a)⁻¹ := by
    rw [show (fun t : ℝ => Real.exp (-((1 + a) * t))) =
        fun t : ℝ => Real.exp ((-(1 + a)) * t) from by
      funext t
      rw [neg_mul]]
    rw [integral_exp_mul_Ioi (a := -(1 + a)) (by linarith) 0, mul_zero, Real.exp_zero]
    field_simp
  change (∫ t in Ioi (0 : ℝ), ((Real.exp (-((1 + a) * t)) : ℝ) : ℂ)) =
    (((1 + a : ℝ) : ℂ))⁻¹
  calc
    (∫ t in Ioi (0 : ℝ), ((Real.exp (-((1 + a) * t)) : ℝ) : ℂ)) =
        ((∫ t in Ioi (0 : ℝ), Real.exp (-((1 + a) * t)) : ℝ) : ℂ) := integral_ofReal
    _ = (((1 + a)⁻¹ : ℝ) : ℂ) := by rw [hreal]
    _ = (((1 + a : ℝ) : ℂ))⁻¹ := Complex.ofReal_inv _

end PiOneStoppedKernel

#print axioms absolutelyContinuous_bind_of_ae
#print axioms absolutelyContinuous_comp_of_ae
#print axioms measurable_mixtureDensity
#print axioms withDensity_mixtureDensity_eq_bind
#print axioms exists_density_bind_of_ae
#print axioms charFun_comp_probability
#print axioms expOne_comp_absolutelyContinuous_piOne
#print axioms exists_density_expOne_comp_piOne
#print axioms charFun_expOne_comp_piOne

end PercLib.CriticalLRP.LevyAnalysis
