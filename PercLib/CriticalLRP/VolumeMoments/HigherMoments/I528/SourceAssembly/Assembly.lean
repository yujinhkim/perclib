/-
Integrated from `.ultramath/smx9u3mr3/m4/src/I528M4/Assembly.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Imported from the reviewed smx9u3mr3 packet; remaining source inputs stay explicit.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I528.SourceAssembly.Restored

/-! # Conditional I.5.28 assembly on the actual arbitrary source -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

@[expose] public section

open MeasureTheory Measure Filter Finset
open scoped BigOperators ENNReal NNReal Topology

namespace PercLib.CriticalLRP.I528.SourceModelData

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I527
open PercLib.CriticalLRP.Orchestration

attribute [local instance] Classical.propDecidable

variable {n : ℕ}

/-- **Conditional I.5.28: actual infinite ordered-monomial Russo derivative.**
The carrier is the arbitrary normalized `SourceModelData`, with its own norm,
critical intensity and loop-safe cutoff.  The hypotheses are precisely the
three missing predecessors: countable Russo exchange for every spatial window,
finite-cluster/moment domination, and locally uniform restored-flux convergence
to the actual untruncated old/restored clusters.  The exact oriented closed-edge
conversion is proved internally, not included as another assumption.

The off-corner positive interval replaces the source's too-strong unqualified
all-radius differentiability reading.  The conclusion retains both orientations,
the genuine exclusion indicators, every ordered splitting multiplicity and the
literal `β_c |J'(r₀)|` coefficient. -/
theorem hasDerivAt_sourceMonomial_of_two_sided_window
    (M : SourceModelData) (_hn : 1 ≤ n) (A : ℕ → Finset M.V)
    (hAmono : Monotone A) (hA : ∀ x : M.V, ∃ k, x ∈ A k)
    (P : Fin n → SourceMonomial M.d)
    (S : ℕ → Finset (Sym2 M.V)) (hSmono : Monotone S)
    (hS : ∀ e : Sym2 M.V, ∃ k, e ∈ S k)
    {I : Set ℝ} (hI : IsOpen I) (hIpos : ∀ r ∈ I, 0 < r)
    (hIcorner : ∀ r ∈ I, r ∉ M.cornerRadii) {r0 : ℝ} (hr0 : r0 ∈ I)
    (hfluxDom : ∀ k r, r ∈ I → Summable fun e : Sym2 M.V =>
      |M.cutEdgeDeriv r e| *
        (2 * max (clusterWeightBound
          (fun i => orderedEval (fun u x => I59.latticeDot x u) (P i)) (A k)) 0 *
          (M.cutLaw r).real {ω : Config M.V | e ∈ touchSet ω (0 : M.V)}))
    (hwindow : ∀ k, TendstoLocallyUniformlyOn
      (fun j r => ∑ e ∈ S j, M.cutEdgeDeriv r e *
        pivotalFlux (M.cutLaw r)
          (cutFun (S j) (clusterWeightTrunc
            (fun i => orderedEval (fun u x => I59.latticeDot x u) (P i))
            (0 : M.V) (A k))) e)
      (fun r => ∑' e : Sym2 M.V, M.cutEdgeDeriv r e *
        pivotalFlux (M.cutLaw r) (clusterWeightTrunc
          (fun i => orderedEval (fun u x => I59.latticeDot x u) (P i))
          (0 : M.V) (A k)) e) atTop I)
    (hfinite : ∀ r ∈ I, ∀ᵐ ω ∂(M.cutLaw r), (cluster ω (0 : M.V)).Finite)
    (hmomentDom : ∀ r ∈ I, ∃ G : Config M.V → ℝ,
      Integrable G (M.cutLaw r) ∧
        ∀ k ω, ‖clusterWeightTrunc
          (fun i => orderedEval (fun u x => I59.latticeDot x u) (P i))
          (0 : M.V) (A k) ω‖ ≤ G ω)
    (hrestored : TendstoLocallyUniformlyOn
      (fun k r => (M.betaCrit : ℝ) * (-(deriv M.K r)) *
        ∑' e : Sym2 M.V, ∫ ω, sourceClosedRestoredIncrement M r
          (fun u x => I59.latticeDot x u) P (A k) e ω ∂(M.cutLaw r))
      (fun r => (M.betaCrit : ℝ) * (-(deriv M.K r)) *
        ∑' e : Sym2 M.V, ∫ ω, sourceClosedRestoredIncrementReal M r
          (fun u x => I59.latticeDot x u) P e ω ∂(M.cutLaw r)) atTop I) :
    HasDerivAt
      (fun r => ∫ ω : Config M.V,
        clusterProductReal (fun i => (P i).eval) (0 : M.V) ω ∂(M.cutLaw r))
      ((M.betaCrit : ℝ) * |deriv M.K r0| *
        ∑' e : Sym2 M.V, ∫ ω, sourceClosedRestoredIncrementReal M r0
          (fun u x => I59.latticeDot x u) P e ω ∂(M.cutLaw r0)) r0 := by
  let ell : (Fin M.d → ℝ) → M.V → ℝ := fun u x => I59.latticeDot x u
  have hadd : ∀ u a b, ell u (a + b) = ell u a + ell u b := by
    intro u a b
    exact I59.latticeDot_add a b u
  have hraw : TendstoLocallyUniformlyOn
      (fun k r => ∑' e : Sym2 M.V, M.cutEdgeDeriv r e *
        pivotalFlux (M.cutLaw r) (clusterWeightTrunc
          (fun i => orderedEval ell (P i)) (0 : M.V) (A k)) e)
      (fun r => (M.betaCrit : ℝ) * (-(deriv M.K r)) *
        ∑' e : Sym2 M.V, ∫ ω, sourceClosedRestoredIncrementReal M r ell P e ω
          ∂(M.cutLaw r)) atTop I := by
    have heq :
        (fun k r => ∑' e : Sym2 M.V, M.cutEdgeDeriv r e *
          pivotalFlux (M.cutLaw r) (clusterWeightTrunc
            (fun i => orderedEval ell (P i)) (0 : M.V) (A k)) e) =
        (fun k r => (M.betaCrit : ℝ) * (-(deriv M.K r)) *
          ∑' e : Sym2 M.V, ∫ ω, sourceClosedRestoredIncrement M r ell P (A k) e ω
            ∂(M.cutLaw r)) := by
      funext k r
      exact tsum_cutEdgeDeriv_mul_pivotalFlux_eq_sourceClosed M ell hadd P (A k) r
    rw [heq]
    exact hrestored
  have h := hasDerivAt_integral_clusterProductReal_of_two_sided_window
    M A hAmono hA (fun i => orderedEval ell (P i)) S hSmono hS hI hIpos hIcorner
      hr0 hfluxDom hwindow hfinite hmomentDom _ hraw
  have hneg : deriv M.K r0 ≤ 0 := M.deriv_K_nonpos (hIpos r0 hr0)
  rw [abs_of_nonpos hneg]
  have heval : (fun i => orderedEval ell (P i)) = (fun i => (P i).eval) := by
    funext i x
    rfl
  rw [← heval]
  exact h

end PercLib.CriticalLRP.I528.SourceModelData

#print axioms
  PercLib.CriticalLRP.I528.SourceModelData.hasDerivAt_sourceMonomial_of_two_sided_window
