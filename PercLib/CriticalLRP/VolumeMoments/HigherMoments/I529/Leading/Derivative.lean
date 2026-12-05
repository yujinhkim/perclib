/-
Reviewed conditional normalized leading assembly from smx9ymoo4/m2.
Restored/mixed-cluster and common moment inputs remain explicit.
-/

/-
I.5.28 derivative identified with the actual I.5.29 splitting family.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I529.Leading.Algebra

/-! # Off-corner derivative at the complete restored splitting sum -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Measure Filter Finset
open scoped BigOperators ENNReal NNReal Topology

namespace PercLib.CriticalLRP.I529.SourceModelData

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I527
open PercLib.CriticalLRP.I528
open PercLib.CriticalLRP.I529
open PercLib.CriticalLRP.Orchestration

attribute [local instance] Classical.propDecidable

variable {n : ℕ}

/-- **Actual monomial derivative in restored-splitting form.**  This is the
left/input identity of I.5.29, not its asymptotic leading assertion.  Besides
the accepted conditional I.5.28 predecessors, it uses only the two genuine
interchange inputs needed to split the infinite signed restored flux. -/
theorem hasDerivAt_sourceMonomial_eq_sum_splittingContribution
    (M : SourceModelData) (_hn : 1 ≤ n) (A : ℕ → Finset M.V)
    (hAmono : Monotone A) (hA : ∀ x : M.V, ∃ k, x ∈ A k)
    (P : Fin n → SourceMonomial M.d)
    (S : ℕ → Finset (Sym2 M.V)) (hSmono : Monotone S)
    (hS : ∀ e : Sym2 M.V, ∃ k, e ∈ S k)
    {I : Set ℝ} (hI : IsOpen I) (hIpos : ∀ r ∈ I, 0 < r)
    (hIcorner : ∀ r ∈ I, r ∉ M.cornerRadii) {r0 : ℝ} (hr0 : r0 ∈ I)
    (hfluxDom : ∀ k r, r ∈ I → Summable fun e : Sym2 M.V =>
      |M.cutEdgeDeriv r e| *
        (2 * max (I528.clusterWeightBound
          (fun i => I528.orderedEval (fun u x => I59.latticeDot x u) (P i)) (A k)) 0 *
          (M.cutLaw r).real {ω : Config M.V | e ∈ touchSet ω (0 : M.V)}))
    (hwindow : ∀ k, TendstoLocallyUniformlyOn
      (fun j r => ∑ e ∈ S j, M.cutEdgeDeriv r e *
        pivotalFlux (M.cutLaw r)
          (cutFun (S j) (I528.clusterWeightTrunc
            (fun i => I528.orderedEval (fun u x => I59.latticeDot x u) (P i))
            (0 : M.V) (A k))) e)
      (fun r => ∑' e : Sym2 M.V, M.cutEdgeDeriv r e *
        pivotalFlux (M.cutLaw r) (I528.clusterWeightTrunc
          (fun i => I528.orderedEval (fun u x => I59.latticeDot x u) (P i))
          (0 : M.V) (A k)) e) atTop I)
    (hfinite : ∀ r ∈ I, ∀ᵐ ω ∂(M.cutLaw r), (cluster ω (0 : M.V)).Finite)
    (hmomentDom : ∀ r ∈ I, ∃ G : Config M.V → ℝ,
      Integrable G (M.cutLaw r) ∧
        ∀ k ω, ‖I528.clusterWeightTrunc
          (fun i => I528.orderedEval (fun u x => I59.latticeDot x u) (P i))
          (0 : M.V) (A k) ω‖ ≤ G ω)
    (hrestored : TendstoLocallyUniformlyOn
      (fun k r => (M.betaCrit : ℝ) * (-(deriv M.K r)) *
        ∑' e : Sym2 M.V, ∫ ω, I528.sourceClosedRestoredIncrement M r
          (fun u x => I59.latticeDot x u) P (A k) e ω ∂(M.cutLaw r))
      (fun r => (M.betaCrit : ℝ) * (-(deriv M.K r)) *
        ∑' e : Sym2 M.V, ∫ ω, I528.sourceClosedRestoredIncrementReal M r
          (fun u x => I59.latticeDot x u) P e ω ∂(M.cutLaw r)) atTop I)
    (hSplitInt : ∀ e : Sym2 M.V, ∀ i ∈ splittingFinset P,
      Integrable (sourceClosedRestoredSplitReal M r0 P i.1 i.2 e) (M.cutLaw r0))
    (hSplitSum : ∀ i ∈ splittingFinset P, Summable fun e : Sym2 M.V =>
      ∫ ω, sourceClosedRestoredSplitReal M r0 P i.1 i.2 e ω ∂(M.cutLaw r0)) :
    HasDerivAt
      (fun r => ∫ ω : Config M.V,
        I528.clusterProductReal (fun i => (P i).eval) (0 : M.V) ω ∂(M.cutLaw r))
      ((M.betaCrit : ℝ) * |deriv M.K r0| *
        ∑ i ∈ splittingFinset P, splittingContribution M r0 P i) r0 := by
  have h := I528.SourceModelData.hasDerivAt_sourceMonomial_of_two_sided_window
    M _hn A hAmono hA P S hSmono hS hI hIpos hIcorner hr0 hfluxDom hwindow
      hfinite hmomentDom hrestored
  rw [tsum_sourceClosedRestoredIncrementReal_eq_sum_splittingFlux
    M r0 P hSplitInt hSplitSum] at h
  exact h

end PercLib.CriticalLRP.I529.SourceModelData

#print axioms
  PercLib.CriticalLRP.I529.SourceModelData.hasDerivAt_sourceMonomial_eq_sum_splittingContribution
