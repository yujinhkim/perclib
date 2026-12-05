/-
Integrated from `.ultramath/smx9u3mr3/m4/src/I528M4/Exchange.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Imported from the reviewed smx9u3mr3 packet; remaining source inputs stay explicit.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I528.SourceAssembly.Real

/-! # Two-window differentiation of the honest untruncated ordered product -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

@[expose] public section

open MeasureTheory Measure Filter Finset
open scoped BigOperators ENNReal NNReal Topology

namespace PercLib.CriticalLRP.I528

open PercLib.CriticalLRP

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Countable V] {n : ℕ}

/-- **Two-window infinite Russo derivative.**  First the finite edge windows
converge to the pivotal series for every fixed spatial truncation; then the
spatial truncations converge, locally uniformly in the radius, to a candidate
restored flux `Ψ`.  The moment side is discharged by genuine finite-cluster
support and an integrable uniform spatial majorant, not by assuming the target
derivative. -/
theorem hasDerivAt_integral_clusterProductReal_of_two_sided_window
    (o : V) (A : ℕ → Finset V) (hAmono : Monotone A)
    (hA : ∀ x : V, ∃ k, x ∈ A k) (q : Fin n → V → ℝ)
    (S : ℕ → Finset (Sym2 V)) (hSmono : Monotone S)
    (hS : ∀ e : Sym2 V, ∃ k, e ∈ S k)
    (π : ℝ → Sym2 V → unitInterval) (c : ℝ → Sym2 V → ℝ)
    {I : Set ℝ} (hI : IsOpen I) {r0 : ℝ} (hr0 : r0 ∈ I)
    (hderiv : ∀ e : Sym2 V, ∀ r ∈ I,
      HasDerivAt (fun r' => ((π r' e : unitInterval) : ℝ)) (c r e) r)
    (hfluxDom : ∀ k r, r ∈ I → Summable fun e : Sym2 V =>
      |c r e| * (2 * max (clusterWeightBound q (A k)) 0 *
        (edgeMeasure (π r)).real {ω : Config V | e ∈ touchSet ω o}))
    (hwindow : ∀ k, TendstoLocallyUniformlyOn
      (fun j r => ∑ e ∈ S j, c r e *
        pivotalFlux (edgeMeasure (π r))
          (cutFun (S j) (clusterWeightTrunc q o (A k))) e)
      (fun r => ∑' e : Sym2 V, c r e *
        pivotalFlux (edgeMeasure (π r)) (clusterWeightTrunc q o (A k)) e)
      atTop I)
    (hfinite : ∀ r ∈ I, ∀ᵐ ω ∂(edgeMeasure (π r)), (cluster ω o).Finite)
    (hmomentDom : ∀ r ∈ I, ∃ G : Config V → ℝ,
      Integrable G (edgeMeasure (π r)) ∧
        ∀ k ω, ‖clusterWeightTrunc q o (A k) ω‖ ≤ G ω)
    (Ψ : ℝ → ℝ)
    (hrestored : TendstoLocallyUniformlyOn
      (fun k r => ∑' e : Sym2 V, c r e *
        pivotalFlux (edgeMeasure (π r)) (clusterWeightTrunc q o (A k)) e)
      Ψ atTop I) :
    HasDerivAt (fun r => ∫ ω : Config V, clusterProductReal q o ω
      ∂(edgeMeasure (π r))) (Ψ r0) r0 := by
  have htrunc : ∀ k r, r ∈ I → HasDerivAt
      (fun r' => ∫ ω : Config V, clusterWeightTrunc q o (A k) ω
        ∂(edgeMeasure (π r')))
      (∑' e : Sym2 V, c r e *
        pivotalFlux (edgeMeasure (π r)) (clusterWeightTrunc q o (A k)) e) r := by
    intro k r hr
    exact hasDerivAt_integral_clusterWeightTrunc o (A k) q S hSmono hS π c
      hI hr hderiv (hfluxDom k) _ (hwindow k)
  have hconv : ∀ r ∈ I, Tendsto
      (fun k => ∫ ω : Config V, clusterWeightTrunc q o (A k) ω
        ∂(edgeMeasure (π r))) atTop
      (𝓝 (∫ ω : Config V, clusterProductReal q o ω ∂(edgeMeasure (π r)))) := by
    intro r hr
    obtain ⟨G, hG, hbound⟩ := hmomentDom r hr
    exact tendsto_integral_clusterWeightTrunc (edgeMeasure (π r)) A hAmono hA q o
      (hfinite r hr) hG hbound
  exact hasDerivAt_of_tendstoLocallyUniformlyOn hI hrestored
    (Filter.Eventually.of_forall htrunc) hconv hr0

end PercLib.CriticalLRP.I528

#print axioms PercLib.CriticalLRP.I528.hasDerivAt_integral_clusterProductReal_of_two_sided_window
