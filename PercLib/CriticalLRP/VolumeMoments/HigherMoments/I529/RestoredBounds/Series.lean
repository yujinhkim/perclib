/-
Reviewed completed partial package from smx9ymoo4; named inputs remain explicit.
No FULL-row promotion is claimed by this migration comment.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I529.RestoredBounds.Dominated

/-! # Summable-envelope convergence for the complete restored edge series -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false
set_option linter.unusedSimpArgs false

@[expose] public section

open MeasureTheory Measure Filter Finset
open scoped BigOperators ENNReal NNReal Topology

namespace PercLib.CriticalLRP.I529

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I528
open PercLib.CriticalLRP.I527
open PercLib.CriticalLRP.Orchestration

attribute [local instance] Classical.propDecidable

variable {n : ℕ}

/-- **Dominated convergence for the entire source edge series.**  The outer
majorant is the edge-wise expectation of the exact source-restricted
old/new/mixed envelope.  Its integrability under counting measure is precisely
an absolute summability predecessor, not an asymptotic error assumption. -/
theorem tendsto_tsum_integral_sourceClosedRestoredIncrement
    (M : SourceModelData) (r : ℝ) (A : ℕ → Finset M.V)
    (hAmono : Monotone A) (hA : ∀ z : M.V, ∃ k, z ∈ A k)
    (ell : (Fin M.d → ℝ) → M.V → ℝ) (P : Fin n → SourceMonomial M.d)
    (hfinite : ∀ x y : M.V, ∀ᵐ ω ∂(M.cutLaw r),
      (cluster ω (0 : M.V)).Finite ∧ (cluster ω y).Finite ∧ (cluster ω x).Finite)
    (hmajorant : ∀ e : Sym2 M.V, Integrable (fun ω =>
      if inSupport M r e then closedRestoredWindowMajorant ell P (0 : M.V) e ω else 0)
      (M.cutLaw r))
    (hsum : Summable (fun e : Sym2 M.V => ∫ ω,
      (if inSupport M r e then closedRestoredWindowMajorant ell P (0 : M.V) e ω else 0)
      ∂(M.cutLaw r))) :
    Tendsto (fun k => ∑' e : Sym2 M.V,
      ∫ ω, sourceClosedRestoredIncrement M r ell P (A k) e ω ∂(M.cutLaw r)) atTop
      (𝓝 (∑' e : Sym2 M.V,
        ∫ ω, sourceClosedRestoredIncrementReal M r ell P e ω ∂(M.cutLaw r))) := by
  let G : Sym2 M.V → Config M.V → ℝ := fun e ω =>
    if inSupport M r e then closedRestoredWindowMajorant ell P (0 : M.V) e ω else 0
  have hpoint (k : ℕ) (e : Sym2 M.V) :
      ‖∫ ω, sourceClosedRestoredIncrement M r ell P (A k) e ω ∂(M.cutLaw r)‖ ≤
        ∫ ω, G e ω ∂(M.cutLaw r) := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      by_cases hs : inSupport M r s(x, y)
      · have hG : Integrable (closedRestoredWindowMajorant ell P (0 : M.V) s(x, y))
            (M.cutLaw r) := by simpa only [G, hs, ite_true] using hmajorant s(x, y)
        simp only [sourceClosedRestoredIncrement, G, hs, ite_true]
        apply norm_integral_le_of_norm_le
          (f := closedRestoredIncrement ell P (0 : M.V) (A k) s(x, y)) hG
        filter_upwards [hfinite x y] with ω hω
        simpa only [Real.norm_eq_abs] using
          abs_closedRestoredIncrement_le_majorant_of_finite_mk ell P (0 : M.V) x y (A k)
            hω.1 hω.2.2 hω.2.1
      · simp [sourceClosedRestoredIncrement, G, hs]
  have hpointReal (e : Sym2 M.V) :
      ‖∫ ω, sourceClosedRestoredIncrementReal M r ell P e ω ∂(M.cutLaw r)‖ ≤
        ∫ ω, G e ω ∂(M.cutLaw r) := by
    apply norm_integral_le_of_norm_le
      (f := sourceClosedRestoredIncrementReal M r ell P e) (hmajorant e)
    exact Filter.Eventually.of_forall fun ω => by
      simpa only [Real.norm_eq_abs, G] using
        abs_sourceClosedRestoredIncrementReal_le_majorant M r ell P e ω
  have hsumG : Summable (fun e : Sym2 M.V => ∫ ω, G e ω ∂(M.cutLaw r)) := by
    simpa only [G] using hsum
  refine tendsto_tsum_of_dominated_convergence (bound := fun e : Sym2 M.V =>
    ∫ ω, G e ω ∂(M.cutLaw r)) hsumG ?_ ?_
  · intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      exact tendsto_integral_sourceClosedRestoredIncrement_mk M r A hAmono hA ell P x y
        (hfinite x y) (hmajorant s(x, y))
  · exact Filter.Eventually.of_forall fun k e => hpoint k e

/-- The complete source edge-series limit with the literal percolation rate. -/
theorem tendsto_scaled_tsum_integral_sourceClosedRestoredIncrement
    (M : SourceModelData) (r : ℝ) (A : ℕ → Finset M.V)
    (hAmono : Monotone A) (hA : ∀ z : M.V, ∃ k, z ∈ A k)
    (ell : (Fin M.d → ℝ) → M.V → ℝ) (P : Fin n → SourceMonomial M.d)
    (hfinite : ∀ x y : M.V, ∀ᵐ ω ∂(M.cutLaw r),
      (cluster ω (0 : M.V)).Finite ∧ (cluster ω y).Finite ∧ (cluster ω x).Finite)
    (hmajorant : ∀ e : Sym2 M.V, Integrable (fun ω =>
      if inSupport M r e then closedRestoredWindowMajorant ell P (0 : M.V) e ω else 0)
      (M.cutLaw r))
    (hsum : Summable (fun e : Sym2 M.V => ∫ ω,
      (if inSupport M r e then closedRestoredWindowMajorant ell P (0 : M.V) e ω else 0)
      ∂(M.cutLaw r))) :
    Tendsto (fun k => (M.betaCrit : ℝ) * (-(deriv M.K r)) * ∑' e : Sym2 M.V,
      ∫ ω, sourceClosedRestoredIncrement M r ell P (A k) e ω ∂(M.cutLaw r)) atTop
      (𝓝 ((M.betaCrit : ℝ) * (-(deriv M.K r)) * ∑' e : Sym2 M.V,
        ∫ ω, sourceClosedRestoredIncrementReal M r ell P e ω ∂(M.cutLaw r))) := by
  exact (tendsto_tsum_integral_sourceClosedRestoredIncrement M r A hAmono hA ell P
    hfinite hmajorant hsum).const_mul ((M.betaCrit : ℝ) * (-(deriv M.K r)))

/-- **Finite-to-infinite spatial-window limit of the whole Russo edge series.**
This composes the new series DCT with the reviewed exact conversion of
`cutEdgeDeriv * pivotalFlux`; no derivative or infinite-sum exchange is hidden. -/
theorem tendsto_tsum_cutEdgeDeriv_mul_pivotalFlux
    (M : SourceModelData) (r : ℝ) (A : ℕ → Finset M.V)
    (hAmono : Monotone A) (hA : ∀ z : M.V, ∃ k, z ∈ A k)
    (ell : (Fin M.d → ℝ) → M.V → ℝ)
    (hadd : ∀ u a b, ell u (a + b) = ell u a + ell u b)
    (P : Fin n → SourceMonomial M.d)
    (hfinite : ∀ x y : M.V, ∀ᵐ ω ∂(M.cutLaw r),
      (cluster ω (0 : M.V)).Finite ∧ (cluster ω y).Finite ∧ (cluster ω x).Finite)
    (hmajorant : ∀ e : Sym2 M.V, Integrable (fun ω =>
      if inSupport M r e then closedRestoredWindowMajorant ell P (0 : M.V) e ω else 0)
      (M.cutLaw r))
    (hsum : Summable (fun e : Sym2 M.V => ∫ ω,
      (if inSupport M r e then closedRestoredWindowMajorant ell P (0 : M.V) e ω else 0)
      ∂(M.cutLaw r))) :
    Tendsto (fun k => ∑' e : Sym2 M.V, M.cutEdgeDeriv r e *
      pivotalFlux (M.cutLaw r)
        (clusterWeightTrunc (fun i => orderedEval ell (P i)) (0 : M.V) (A k)) e) atTop
      (𝓝 ((M.betaCrit : ℝ) * (-(deriv M.K r)) * ∑' e : Sym2 M.V,
        ∫ ω, sourceClosedRestoredIncrementReal M r ell P e ω ∂(M.cutLaw r))) := by
  rw [show (fun k => ∑' e : Sym2 M.V, M.cutEdgeDeriv r e *
      pivotalFlux (M.cutLaw r)
        (clusterWeightTrunc (fun i => orderedEval ell (P i)) (0 : M.V) (A k)) e) =
      (fun k => (M.betaCrit : ℝ) * (-(deriv M.K r)) * ∑' e : Sym2 M.V,
        ∫ ω, sourceClosedRestoredIncrement M r ell P (A k) e ω ∂(M.cutLaw r)) by
    funext k
    exact tsum_cutEdgeDeriv_mul_pivotalFlux_eq_sourceClosed M ell hadd P (A k) r]
  exact tendsto_scaled_tsum_integral_sourceClosedRestoredIncrement M r A hAmono hA ell P
    hfinite hmajorant hsum

end PercLib.CriticalLRP.I529
