/-
Integrated from
`.ultramath/smx9u3mr3/m8/PercLib/CriticalLRP/LevyAnalysis/I522/SourceAssembly/Source.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Imported from the reviewed smx9u3mr3 packet; remaining source inputs stay explicit.
-/

module
public import PercLib.CriticalLRP.LevyAnalysis.I522.SourceAssembly.Basic

/-! Conditional weak convergence of the actual size-biased empirical law. -/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

set_option autoImplicit false
set_option linter.style.longLine false

namespace PercLib.CriticalLRP.I522

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.LevyAnalysis.I533
open UltraM6
open PercLib.CriticalLRP.MomentProblem

/-- **Conditional I.5.22 for the actual cutoff size-biased empirical laws.**

The finite realization `e` is only an a.e. carrier/measurability adapter: its
coercion is identified with the literal normalized empirical measure under the
size-biased cutoff law.  Weak convergence is proved from tightness, all mixed
moment limits and moment determinacy by the existing noncompact moment method;
none of those inputs asserts the target weak limit. -/
theorem corollary_I_5_22_actual_empirical_of_moment_inputs
    (M : SourceModelData) (σ : ℝ → ℝ)
    (K : ProbabilityMeasure (FiniteMeasure (Ec M.d)))
    [HasOuterApproxClosed (Ec M.d)]
    [PseudoMetrizableSpace (FiniteMeasure (Ec M.d))]
    [BorelSpace (FiniteMeasure (Ec M.d))]
    [FirstCountableTopology (ProbabilityMeasure (FiniteMeasure (Ec M.d)))]
    (hfin : ∀ r, ∫⁻ ω, clusterVol ω (0 : M.V) ∂M.cutLaw r ≠ ∞)
    (_hnonzero : ∀ r, sizeBiasedCutoffFiniteMeasure M r (hfin r) ≠ 0)
    (e : ℝ → Config M.V → FiniteMeasure (Ec M.d))
    (_he : ∀ r, Measurable (e r))
    (_heq : ∀ r, ∀ᵐ ω ∂(sizeBiasedCutoffLaw M r (hfin r) : Measure (Config M.V)),
      (e r ω : Measure (Ec M.d)) = normalizedSizeBiasedEmpiricalMeasure M σ r ω)
    (hI524_moment_determinacy : ∀ ν' : ProbabilityMeasure (FiniteMeasure (Ec M.d)),
      (∀ (n : ℕ) (f : Fin n → (Ec M.d →ᵇ ℝ)),
        ∫ μ, monomial randomMeasureEvaluation f μ ∂(ν' : Measure (FiniteMeasure (Ec M.d))) =
          ∫ μ, monomial randomMeasureEvaluation f μ ∂(K : Measure (FiniteMeasure (Ec M.d)))) →
      ν' = K)
    (hMomentTightness : IsTightMeasureSet
      {ρ : Measure (FiniteMeasure (Ec M.d)) |
        ∃ r, (sizeBiasedEmpiricalLaw M σ hfin e r :
          Measure (FiniteMeasure (Ec M.d))) = ρ})
    (hI521_integrability : ∀ (r : ℝ) (n : ℕ) (f : Fin n → (Ec M.d →ᵇ ℝ)),
      Integrable (fun μ => monomial randomMeasureEvaluation f μ)
        (sizeBiasedEmpiricalLaw M σ hfin e r : Measure (FiniteMeasure (Ec M.d))))
    (hI521_moment_convergence : ∀ (n : ℕ) (f : Fin n → (Ec M.d →ᵇ ℝ)),
      Tendsto (fun r =>
        ∫ μ, monomial randomMeasureEvaluation f μ
          ∂(sizeBiasedEmpiricalLaw M σ hfin e r : Measure (FiniteMeasure (Ec M.d)))) atTop
        (𝓝 (∫ μ, monomial randomMeasureEvaluation f μ
          ∂(K : Measure (FiniteMeasure (Ec M.d)))))) :
    Tendsto (sizeBiasedEmpiricalLaw M σ hfin e) atTop (𝓝 K) := by
  exact corollary_I_5_22_of_moment_measure_inputs
    (sizeBiasedEmpiricalLaw M σ hfin e) K hI524_moment_determinacy hMomentTightness
    hI521_integrability hI521_moment_convergence

end PercLib.CriticalLRP.I522
