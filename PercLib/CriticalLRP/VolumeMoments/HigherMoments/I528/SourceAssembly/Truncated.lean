/-
Integrated from `.ultramath/smx9u3mr3/m4/src/I528M4/Truncated.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Imported from the reviewed smx9u3mr3 packet; remaining source inputs stay explicit.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I528.SourceAssembly.Defs

/-! # Infinite-volume Russo exchange for truncated ordered monomials -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Measure Filter Finset
open scoped BigOperators ENNReal NNReal Topology

namespace PercLib.CriticalLRP.I528

open PercLib.CriticalLRP

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Countable V] {n : ℕ}

/-- The common finite vertex truncation has the exact product envelope, with no
positivity or pairwise-distinctness assumption on the weights. -/
theorem abs_clusterWeightTrunc_le (q : Fin n → V → ℝ) (o : V) (A : Finset V)
    (ω : Config V) : |clusterWeightTrunc q o A ω| ≤ clusterWeightBound q A := by
  unfold clusterWeightTrunc clusterWeightBound
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
    (fun i _ => abs_sMomentTrunc_le (q i) o A ω)

/-- The domination envelope is nonnegative, including at order zero. -/
theorem clusterWeightBound_nonneg (q : Fin n → V → ℝ) (A : Finset V) :
    0 ≤ clusterWeightBound q A := by
  unfold clusterWeightBound
  exact Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun x _ => abs_nonneg (q i x)

/-- Truncated ordered weights are measurable in the product Bernoulli
configuration. -/
theorem measurable_clusterWeightTrunc (q : Fin n → V → ℝ) (o : V) (A : Finset V) :
    Measurable (clusterWeightTrunc q o A) := by
  unfold clusterWeightTrunc
  apply Finset.measurable_prod
  intro i _
  exact measurable_sMomentTrunc (q i) o A

/-- Truncated ordered weights depend only on the cluster of the root. -/
theorem clusterWeightTrunc_dep (q : Fin n → V → ℝ) (o : V) (A : Finset V) :
    ∀ ω η : Config V, cluster ω o = cluster η o →
      clusterWeightTrunc q o A ω = clusterWeightTrunc q o A η := by
  intro ω η h
  unfold clusterWeightTrunc
  apply Finset.prod_congr rfl
  intro i _
  exact sMomentTrunc_dep (q i) o A ω η h

/-- Edge-exhausting windows converge pointwise for every ordered weight and
every finite vertex truncation. -/
theorem tendsto_clusterWeightTrunc_cutConfig (S : ℕ → Finset (Sym2 V))
    (hSmono : Monotone S) (hS : ∀ e : Sym2 V, ∃ k, e ∈ S k)
    (q : Fin n → V → ℝ) (o : V) (A : Finset V) (ω : Config V) :
    Tendsto (fun k => clusterWeightTrunc q o A (cutConfig (S k) ω)) atTop
      (𝓝 (clusterWeightTrunc q o A ω)) := by
  unfold clusterWeightTrunc
  simpa using tendsto_finsetProd Finset.univ (fun i _ =>
    tendsto_sMomentTrunc_cutConfig S hSmono hS (q i) o A ω)

/-- **Infinite-volume Russo exchange for an arbitrary ordered signed cluster
weight, truncated in space.**  The only exchange input is local uniform
convergence of the finite-edge-window pivotal fluxes; the bounded-observable
convergence and edge derivatives are supplied by the general production
exchange theorem.  The conclusion differentiates an integral against the
actual infinite product law in a fixed spatial truncation. -/
theorem hasDerivAt_integral_clusterWeightTrunc (o : V) (A : Finset V)
    (q : Fin n → V → ℝ) (S : ℕ → Finset (Sym2 V))
    (hSmono : Monotone S) (hS : ∀ e : Sym2 V, ∃ k, e ∈ S k)
    (π : ℝ → Sym2 V → unitInterval) (c : ℝ → Sym2 V → ℝ)
    {I : Set ℝ} (hI : IsOpen I) {r0 : ℝ} (hr0 : r0 ∈ I)
    (hderiv : ∀ e : Sym2 V, ∀ r ∈ I,
      HasDerivAt (fun r' => ((π r' e : unitInterval) : ℝ)) (c r e) r)
    (hdom : ∀ r ∈ I, Summable fun e : Sym2 V =>
      |c r e| * (2 * max (clusterWeightBound q A) 0 *
        (edgeMeasure (π r)).real {ω : Config V | e ∈ touchSet ω o}))
    (Φ : ℝ → ℝ)
    (hunif : TendstoLocallyUniformlyOn
      (fun k r => ∑ e ∈ S k, c r e *
        pivotalFlux (edgeMeasure (π r))
          (cutFun (S k) (clusterWeightTrunc q o A)) e) Φ atTop I) :
    HasDerivAt (fun r => ∫ ω : Config V, clusterWeightTrunc q o A ω
      ∂(edgeMeasure (π r))) (Φ r0) r0 := by
  refine hasDerivAt_integral_clusterFun o S hSmono hS π c
    (abs_clusterWeightTrunc_le q o A) (measurable_clusterWeightTrunc q o A)
    (clusterWeightTrunc_dep q o A) (fun ω => ?_) hI hr0 hderiv hdom Φ hunif
  simpa only [cutFun] using tendsto_clusterWeightTrunc_cutConfig S hSmono hS q o A ω

end PercLib.CriticalLRP.I528

#print axioms PercLib.CriticalLRP.I528.abs_clusterWeightTrunc_le
#print axioms PercLib.CriticalLRP.I528.clusterWeightBound_nonneg
#print axioms PercLib.CriticalLRP.I528.measurable_clusterWeightTrunc
#print axioms PercLib.CriticalLRP.I528.tendsto_clusterWeightTrunc_cutConfig
#print axioms PercLib.CriticalLRP.I528.hasDerivAt_integral_clusterWeightTrunc
