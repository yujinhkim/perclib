/-
Integrated from `.ultramath/smx9fpg1a/m8/I115FinalCapstone.lean` after
independent strict coordinator compilation of the full dependency chain at
base 02feb43807cc159ad3ae2fb37bae8b8dfab7a480.
-/
/-
Final independent capstone for Theorem I.1.15 of T. Hutchcroft,
*Critical long-range percolation I: High effective dimension*,
arXiv:2508.18807v1.

The actual homeomorphic exact regularization is applied to the cutoff-moment
factor produced by Propositions I.4.2 and I.4.20.  Thus the joint bounded
slowly varying pair, its literal mutual-inversion law, all real and `ENNReal`
moments, and the uncut critical-volume tail are conclusions.  Critical
extinction remains an explicit genuine hypothesis used by the tail transport.
-/
module

public import PercLib.CriticalLRP.Analysis.CriticalDimension.Final
public import PercLib.CriticalLRP.Analysis.CriticalDimension.Regularization

/-!
# The audited exact capstone for Theorem I.1.15

All analytic clauses are discharged by the exact homeomorphic
regularization and the actual source moment packages.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.I115Final

open PercLib.CriticalLRP Orchestration Analysis
open PercLib.CriticalLRP.I17
open PercLib.CriticalLRP.VolumeMoments.HigherMoments

set_option autoImplicit false

/-- **Theorem I.1.15 with the exact pair constructed.** The regularizer input
of `exists_exact_pair_moments_tail_caseTwo_of_regularization` is discharged by
the full-range sublinear homeomorphism, not by a hypothetical wrapper or an
additional assumption `1 < 2α`. -/
theorem exists_exact_pair_moments_tail_caseTwo
    (M : Orchestration.SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hfin : ∀ᵐ ω ∂M.criticalLaw, clusterVol ω (0 : M.V) ≠ ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) :
    ∃ A Astar : ℝ → ℝ,
      BoundedFun A ∧ BoundedFun Astar ∧
      Measurable A ∧ Measurable Astar ∧
      SlowlyVaryingAtTop A ∧ SlowlyVaryingAtTop Astar ∧
      (∀ r : ℝ, 0 < A r) ∧ (∀ n : ℝ, 0 < Astar n) ∧
      MutuallyInverse M.α A Astar ∧
      (∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ => (M.cutMoment p r).toReal /
        I116rhs M A p r) atTop (𝓝 1)) ∧
      (∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ => M.cutMoment p r /
        ENNReal.ofReal (I116rhs M A p r)) atTop (𝓝 1)) ∧
      Tendsto (fun n : ℕ => M.tailProb n /
        (I17const (M.α / (M.betaCrit : ℝ)) (Astar n) *
          (1 / Real.sqrt (n : ℝ)))) atTop (𝓝 1) := by
  apply exists_exact_pair_moments_tail_caseTwo_of_regularization
    M hsub htop hfin hd hH
  intro A₀ hA₀bounded hA₀measurable hA₀slow hA₀pos
  exact CriticalDimension.exists_exact_regularization
    A₀ M.hα hA₀bounded hA₀measurable hA₀slow hA₀pos

end PercLib.CriticalLRP.I115Final

set_option linter.hashCommand false
#print axioms PercLib.CriticalLRP.I115Final.exists_exact_pair_moments_tail_caseTwo
