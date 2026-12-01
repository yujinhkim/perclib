/-
New packet for Ultramath `smx58k2i8`, member `m1`, direction D.
Read-only production base: `371f2ac671d4397ff3dc6f47be97d824a3a6fe57`.
Source: T. Hutchcroft, arXiv:2508.18807v1, Lemma I.5.17.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.LevyTransition.StoppedDensity.Basic
public import PercLib.CriticalLRP.LevyAnalysis.LevyTransition.StoppedKernel.Basic
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.Probability.Kernel.RadonNikodym

/-!
# A jointly measurable positive-time stable transition density

The kernel Radon--Nikodym derivative supplies joint measurability, rather than mere
spatial measurability of independently chosen derivatives. Since Haar measure need not be
finite, we first differentiate against the mutually absolutely continuous finite measure
`μ.toFinite`, and then multiply by the fixed density of `μ.toFinite` with respect to `μ`.

For the literal `PiOne` family this gives a Haar density at every positive real time. Tonelli
then identifies its exponential-time integral as a density of the old stopped-law carrier.
Negative times remain clipped to the time-zero Dirac law and are null for `expOne`.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex
open scoped ENNReal NNReal Topology Pointwise BigOperators ProbabilityTheory

namespace PercLib.CriticalLRP.LevyAnalysis

section FiniteReference

variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
  [MeasurableSpace.CountableOrCountablyGenerated T X]

/-- A jointly measurable density of a finite kernel with respect to an s-finite measure.
The first factor changes the finite reference `μ.toFinite` back to `μ`; the second is the
canonical kernel Radon--Nikodym derivative. -/
noncomputable def finiteReferenceJointDensity (κ : Kernel T X) (μ : Measure X) [SFinite μ]
    (t : T) (x : X) : ℝ≥0∞ :=
  μ.toFinite.rnDeriv μ x * κ.rnDeriv (Kernel.const T μ.toFinite) t x

/-- The finite-reference construction is jointly measurable in time and space. -/
theorem measurable_finiteReferenceJointDensity (κ : Kernel T X) (μ : Measure X) [SFinite μ] :
    Measurable (Function.uncurry (finiteReferenceJointDensity κ μ)) := by
  exact ((Measure.measurable_rnDeriv _ _).comp measurable_snd).mul
    (Kernel.measurable_rnDeriv κ (Kernel.const T μ.toFinite))

/-- At every absolutely continuous fibre, the joint construction is a density with respect to
original measure `μ`, not merely with respect to the auxiliary finite reference. -/
theorem withDensity_finiteReferenceJointDensity (κ : Kernel T X) [IsFiniteKernel κ]
    (μ : Measure X) [SigmaFinite μ] {t : T} (ht : κ t ≪ μ) :
    μ.withDensity (finiteReferenceJointDensity κ μ t) = κ t := by
  change μ.withDensity (μ.toFinite.rnDeriv μ *
    κ.rnDeriv (Kernel.const T μ.toFinite) t) = κ t
  rw [withDensity_mul μ (Measure.measurable_rnDeriv _ _)
    (Kernel.measurable_rnDeriv_right κ (Kernel.const T μ.toFinite) t)]
  rw [Measure.withDensity_rnDeriv_eq _ _ (toFinite_absolutelyContinuous μ)]
  have ht' : κ t ≪ (Kernel.const T μ.toFinite) t := by
    rw [Kernel.const_apply]
    exact ht.trans (absolutelyContinuous_toFinite μ)
  exact (Kernel.withDensity_apply (Kernel.const T μ.toFinite)
    (Kernel.measurable_rnDeriv κ (Kernel.const T μ.toFinite)) t).symm.trans
      (Kernel.withDensity_rnDeriv_eq ht')

/-- Tonelli converts the joint fibre densities into an explicit density of the measure
mixture. Absolute continuity is required only almost everywhere in the mixing measure. -/
theorem withDensity_mixtureDensity_finiteReferenceJointDensity
    (ρ : Measure T) [SFinite ρ] (κ : Kernel T X) [IsFiniteKernel κ]
    (μ : Measure X) [SigmaFinite μ] (hdom : ∀ᵐ t ∂ρ, κ t ≪ μ) :
    μ.withDensity (mixtureDensity ρ (finiteReferenceJointDensity κ μ)) = κ ∘ₘ ρ := by
  apply withDensity_mixtureDensity_eq_bind ρ μ κ κ.measurable.aemeasurable
    (finiteReferenceJointDensity κ μ) (measurable_finiteReferenceJointDensity κ μ)
  filter_upwards [hdom] with t ht
  exact withDensity_finiteReferenceJointDensity κ μ ht

end FiniteReference

section PiOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The literal `PiOne` transition marginals as a Markov kernel on real time. Negative times
are clipped to the time-zero marginal; no path-space or cadlag construction is involved. -/
noncomputable def piOneKernel (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) : Kernel ℝ E :=
  ⟨fun t => (piOneTransition μ hα hα2 t.toNNReal : Measure E),
    measurable_levyTransition_toNNReal (PiOne α μ)
      (PiOne_levy_measure μ hα hα2) (PiOne_symm μ α)⟩

/-- The real-time `PiOne` kernel is Markov, including at its clipped negative-time fibres. -/
instance piOneKernel_isMarkovKernel (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) : IsMarkovKernel (piOneKernel μ hα hα2) :=
  ⟨fun _t => (piOneTransition μ hα hα2 _).2⟩

@[simp] theorem piOneKernel_apply (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (t : ℝ) :
    piOneKernel μ hα hα2 t = (piOneTransition μ hα hα2 t.toNNReal : Measure E) :=
  rfl

/-- The zero-time fibre is Dirac, so it is deliberately excluded from the density theorem. -/
@[simp] theorem piOneKernel_zero (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) :
    piOneKernel μ hα hα2 0 = Measure.dirac 0 := by
  rw [piOneKernel_apply, Real.toNNReal_zero]
  exact piOneTransition_zero μ hα hα2

/-- The canonical jointly measurable real-time/space candidate for the unit-cutoff stable law.
Only positive times are asserted to be represented by this candidate. -/
noncomputable def piOneJointDensity (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) : ℝ → E → ℝ≥0∞ :=
  finiteReferenceJointDensity (piOneKernel μ hα hα2) μ

/-- Joint measurability of the actual unit-cutoff stable time-space representative. -/
theorem measurable_piOneJointDensity (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) :
    Measurable (Function.uncurry (piOneJointDensity μ hα hα2)) := by
  exact measurable_finiteReferenceJointDensity (piOneKernel μ hα hα2) μ

/-- At each strictly positive time, the joint representative is an exact Haar density of the
literal `PiOne` transition marginal. -/
theorem withDensity_piOneJointDensity_of_pos (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {t : ℝ} (ht : 0 < t) :
    μ.withDensity (piOneJointDensity μ hα hα2 t) =
      (piOneTransition μ hα hα2 t.toNNReal : Measure E) := by
  rw [← piOneKernel_apply μ hα hα2 t]
  apply withDensity_finiteReferenceJointDensity
  rw [piOneKernel_apply]
  exact piOneTransition_absolutelyContinuous_of_pos μ hα hα2
    (Real.toNNReal_pos.mpr ht)

/-- The time-integrated stopped representative is spatially measurable by Tonelli. -/
theorem measurable_mixtureDensity_expOne_piOneJointDensity
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    Measurable (mixtureDensity expOne (piOneJointDensity μ hα hα2)) := by
  exact measurable_mixtureDensity expOne (piOneJointDensity μ hα hα2)
    (measurable_piOneJointDensity μ hα hα2)

/-- **Explicit stopped density.** Tonelli integrates the jointly measurable positive-time
`PiOne` densities to a Haar density of the original exponential-time stopped law. -/
theorem withDensity_mixtureDensity_expOne_piOneJointDensity
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    μ.withDensity (mixtureDensity expOne (piOneJointDensity μ hα hα2)) =
      expOne.bind (fun t : ℝ => (piOneTransition μ hα hα2 t.toNNReal : Measure E)) := by
  change μ.withDensity (mixtureDensity expOne (piOneJointDensity μ hα hα2)) =
    (piOneKernel μ hα hα2) ∘ₘ expOne
  apply withDensity_mixtureDensity_finiteReferenceJointDensity
  filter_upwards [ae_pos_expOne] with t ht
  rw [piOneKernel_apply]
  exact piOneTransition_absolutelyContinuous_of_pos μ hα hα2
    (Real.toNNReal_pos.mpr ht)

end PiOne

#print axioms measurable_finiteReferenceJointDensity
#print axioms withDensity_finiteReferenceJointDensity
#print axioms withDensity_mixtureDensity_finiteReferenceJointDensity
#print axioms piOneKernel_zero
#print axioms measurable_piOneJointDensity
#print axioms withDensity_piOneJointDensity_of_pos
#print axioms measurable_mixtureDensity_expOne_piOneJointDensity
#print axioms withDensity_mixtureDensity_expOne_piOneJointDensity

end PercLib.CriticalLRP.LevyAnalysis
