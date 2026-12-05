/-
Integrated from `.ultramath/smx9u3mr3/m4/src/I528M4/Cutoff.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Imported from the reviewed smx9u3mr3 packet; remaining source inputs stay explicit.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I528.SourceAssembly.Rate
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I528.SourceAssembly.Exchange

/-! # Actual normalized-cutoff two-window Russo assembly -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

@[expose] public section

open MeasureTheory Measure Filter Finset
open scoped BigOperators ENNReal NNReal Topology

namespace PercLib.CriticalLRP.I528.SourceModelData

open PercLib.CriticalLRP
open PercLib.CriticalLRP.Orchestration

attribute [local instance] Classical.propDecidable

variable {n : ℕ}

/-- **Actual arbitrary-normalized-source infinite-volume derivative.**  The two
limits are kept distinct: finite edge windows converge locally uniformly for
each fixed spatial truncation, and spatial truncations then converge locally
uniformly to the candidate restored flux.  Finite-cluster support and a genuine
integrable spatial majorant discharge the moment side.  No finite-volume formula
is relabelled as an infinite-volume result, and no attained-radius derivative is
claimed on the exceptional corner set. -/
theorem hasDerivAt_integral_clusterProductReal_of_two_sided_window
    (M : SourceModelData) (A : ℕ → Finset M.V) (hAmono : Monotone A)
    (hA : ∀ x : M.V, ∃ k, x ∈ A k) (q : Fin n → M.V → ℝ)
    (S : ℕ → Finset (Sym2 M.V)) (hSmono : Monotone S)
    (hS : ∀ e : Sym2 M.V, ∃ k, e ∈ S k)
    {I : Set ℝ} (hI : IsOpen I) (hIpos : ∀ r ∈ I, 0 < r)
    (hIcorner : ∀ r ∈ I, r ∉ M.cornerRadii) {r0 : ℝ} (hr0 : r0 ∈ I)
    (hfluxDom : ∀ k r, r ∈ I → Summable fun e : Sym2 M.V =>
      |M.cutEdgeDeriv r e| * (2 * max (clusterWeightBound q (A k)) 0 *
        (M.cutLaw r).real {ω : Config M.V | e ∈ touchSet ω (0 : M.V)}))
    (hwindow : ∀ k, TendstoLocallyUniformlyOn
      (fun j r => ∑ e ∈ S j, M.cutEdgeDeriv r e *
        pivotalFlux (M.cutLaw r)
          (cutFun (S j) (clusterWeightTrunc q (0 : M.V) (A k))) e)
      (fun r => ∑' e : Sym2 M.V, M.cutEdgeDeriv r e *
        pivotalFlux (M.cutLaw r) (clusterWeightTrunc q (0 : M.V) (A k)) e)
      atTop I)
    (hfinite : ∀ r ∈ I, ∀ᵐ ω ∂(M.cutLaw r), (cluster ω (0 : M.V)).Finite)
    (hmomentDom : ∀ r ∈ I, ∃ G : Config M.V → ℝ,
      Integrable G (M.cutLaw r) ∧
        ∀ k ω, ‖clusterWeightTrunc q (0 : M.V) (A k) ω‖ ≤ G ω)
    (Ψ : ℝ → ℝ)
    (hrestored : TendstoLocallyUniformlyOn
      (fun k r => ∑' e : Sym2 M.V, M.cutEdgeDeriv r e *
        pivotalFlux (M.cutLaw r) (clusterWeightTrunc q (0 : M.V) (A k)) e)
      Ψ atTop I) :
    HasDerivAt (fun r => ∫ ω : Config M.V, clusterProductReal q (0 : M.V) ω
      ∂(M.cutLaw r)) (Ψ r0) r0 := by
  have hderiv : ∀ e : Sym2 M.V, ∀ r ∈ I,
      HasDerivAt (fun r' => ((M.cutProb r' e : unitInterval) : ℝ))
        (M.cutEdgeDeriv r e) r := by
    intro e r hr
    exact M.hasDerivAt_cutProb_off_of_pos (hIpos r hr) (hIcorner r hr) e
  have h := PercLib.CriticalLRP.I528.hasDerivAt_integral_clusterProductReal_of_two_sided_window
    (V := M.V) (o := (0 : M.V)) A hAmono hA q S hSmono hS
      M.cutProb M.cutEdgeDeriv hI hr0 hderiv hfluxDom hwindow hfinite
      hmomentDom Ψ hrestored
  simpa only [M.cutLaw_eq_edgeMeasure] using h

end PercLib.CriticalLRP.I528.SourceModelData

#print axioms
  PercLib.CriticalLRP.I528.SourceModelData.hasDerivAt_integral_clusterProductReal_of_two_sided_window
