/-
Conditional I.5.22 development for Ultramath smx9q905o, member m3.
Source: Hutchcroft, *Critical long-range percolation I*, PDF p.81.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.I522.MomentMeasures.Main

/-!
# Source-facing conditional assembly for Corollary I.5.22

The target laws live on finite spatial measures. The hypotheses remain visible separately: outer
carrier regularity, tightness, moment determinacy, all-moment integrability, and convergence of all
bounded-continuous mixed moments. No hypothesis asserts weak convergence of the approximating laws.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace PercLib.CriticalLRP.I522

open PercLib.CriticalLRP.MomentProblem

/-- **Conditional Corollary I.5.22 on the finite-random-measure carrier.** The candidate limit `K`
is arbitrary; its identification with the chi-squared-mass CRT-integrated superprocess is supplied
through the exactly corresponding moment-determinacy and moment-convergence premises. The theorem
proves the weak limit from those moments, rather than assuming that weak limit.

The explicit outer-space typeclass premises are real obligations: the standard `MeasurableSpace`
on `FiniteMeasure E` must be its weak Borel structure, and the outer weak topology must support the
sequential Prokhorov argument. They are not inferred here for a general `E`. -/
theorem corollary_I_5_22_of_moment_measure_inputs
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [BorelSpace E] [HasOuterApproxClosed E]
    [PseudoMetrizableSpace (FiniteMeasure E)] [BorelSpace (FiniteMeasure E)]
    [FirstCountableTopology (ProbabilityMeasure (FiniteMeasure E))]
    (ν : ℝ → ProbabilityMeasure (FiniteMeasure E))
    (K : ProbabilityMeasure (FiniteMeasure E))
    (hI524_moment_determinacy : ∀ ν' : ProbabilityMeasure (FiniteMeasure E),
      (∀ (n : ℕ) (f : Fin n → (E →ᵇ ℝ)),
        ∫ μ, monomial randomMeasureEvaluation f μ ∂(ν' : Measure (FiniteMeasure E)) =
          ∫ μ, monomial randomMeasureEvaluation f μ ∂(K : Measure (FiniteMeasure E))) →
      ν' = K)
    (hMomentTightness : IsTightMeasureSet
      {ρ : Measure (FiniteMeasure E) | ∃ r, (ν r : Measure (FiniteMeasure E)) = ρ})
    (hI521_integrability : ∀ (r : ℝ) (n : ℕ) (f : Fin n → (E →ᵇ ℝ)),
      Integrable (fun μ => monomial randomMeasureEvaluation f μ)
        (ν r : Measure (FiniteMeasure E)))
    (hI521_moment_convergence : ∀ (n : ℕ) (f : Fin n → (E →ᵇ ℝ)),
      Tendsto (fun r =>
          ∫ μ, monomial randomMeasureEvaluation f μ ∂(ν r : Measure (FiniteMeasure E))) atTop
        (𝓝 (∫ μ, monomial randomMeasureEvaluation f μ ∂(K : Measure (FiniteMeasure E))))) :
    Tendsto ν atTop (𝓝 K) := by
  exact tendsto_real_of_tight_of_continuous_moment_tendsto
    randomMeasureEvaluation hI524_moment_determinacy hMomentTightness
    hI521_integrability hI521_moment_convergence

/-- The chi-squared mass component is proved directly from its moments. This is the
one-degree-of-freedom chi-square law (the square of a standard Gaussian), not a scalar length
identity and not an assumption that a random-measure limit exists. -/
theorem map_mass_eq_chiSquare_of_moments
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [OpensMeasurableSpace (FiniteMeasure E)]
    (K : ProbabilityMeasure (FiniteMeasure E))
    (hMassMoments : ∀ n : ℕ,
      ∫ μ, ((μ.mass : ℝ≥0) : ℝ) ^ n ∂(K : Measure (FiniteMeasure E)) = (oddFact n : ℝ)) :
    (K : Measure (FiniteMeasure E)).map (fun μ => ((μ.mass : ℝ≥0) : ℝ)) =
      gammaMeasure (1 / 2) (1 / 2) := by
  have hmcont : Continuous (fun μ : FiniteMeasure E => ((μ.mass : ℝ≥0) : ℝ)) := by
    fun_prop
  have hm : AEMeasurable (fun μ : FiniteMeasure E => ((μ.mass : ℝ≥0) : ℝ))
      (K : Measure (FiniteMeasure E)) := hmcont.measurable.aemeasurable
  apply eq_gammaMeasure_of_forall_moment_eq
  · rw [ae_map_iff hm measurableSet_Ici]
    exact Eventually.of_forall fun μ => by positivity
  · intro n
    rw [integral_map hm (by fun_prop)]
    rw [hMassMoments n, integral_pow_gammaMeasure_one_half]

#print axioms PercLib.CriticalLRP.I522.monomial_append_self
#print axioms PercLib.CriticalLRP.I522.integrable_and_integral_eq_of_tendsto_of_sq_bound
#print axioms PercLib.CriticalLRP.I522.tendsto_of_tight_of_continuous_moment_tendsto
#print axioms PercLib.CriticalLRP.I522.tendsto_real_of_tight_of_continuous_moment_tendsto
#print axioms PercLib.CriticalLRP.I522.corollary_I_5_22_of_moment_measure_inputs
#print axioms PercLib.CriticalLRP.I522.map_mass_eq_chiSquare_of_moments

end PercLib.CriticalLRP.I522
