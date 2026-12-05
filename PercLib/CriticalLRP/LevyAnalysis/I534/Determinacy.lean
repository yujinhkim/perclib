/-
# Lemma I.5.34 as used in the source: the factorial bound determines the moments

Hutchcroft, *Critical long-range percolation I* (arXiv:2508.18807v1), p. 93, immediately after
Lemma I.5.34:

  "We will also require one further lemma, which shows in light of Carleman's condition ... that the
   canonical measure is determined by the moments `N[(μ[ϕ])^n]` for compactly supported non-negative
   `ϕ`."

The estimate of Lemma I.5.34 (`N[|μ[φ]|^p] ≤ C(φ)^p p!`) is used in the source **only** through
moment determinacy.  This file supplies that deduction with no appeal to Carleman's criterion:
a factorial moment bound makes the moment series converge in a neighbourhood of `0`, hence the
(exponential) moment generating function is analytic there, and the production theorem
`Measure.eq_of_forall_moment_eq_of_summable`
(`PercLib.CriticalLRP.MomentProblem.Moments`) converts that into equality of measures.

The factorial bound itself (Lemma I.5.34) is *not* proved here; it enters as the explicit
hypothesis `hfac`, so this is an honest assembly of the source's use of I.5.34.
-/
module
public import Mathlib
public import PercLib.CriticalLRP.MomentProblem.Moments

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Real
open scoped ENNReal NNReal Topology

namespace FactorialDeterminacy

/-- A factorial bound on the moments makes the exponential moment series converge. -/
theorem summable_div_factorial_mul_of_le_factorial {m : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (hm : ∀ n, 0 ≤ m n) (h : ∀ n, m n ≤ C ^ n * (n.factorial : ℝ)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 1 / C) :
    Summable (fun n : ℕ => r ^ n / (n.factorial : ℝ) * m n) := by
  have hbound : ∀ n : ℕ, r ^ n / (n.factorial : ℝ) * m n ≤ (r * C) ^ n := by
    intro n
    have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
    have h1 : r ^ n / (n.factorial : ℝ) * m n
        ≤ r ^ n / (n.factorial : ℝ) * (C ^ n * (n.factorial : ℝ)) := by
      apply mul_le_mul_of_nonneg_left (h n)
      positivity
    have h2 : r ^ n / (n.factorial : ℝ) * (C ^ n * (n.factorial : ℝ)) = (r * C) ^ n := by
      rw [mul_pow]
      have : r ^ n / (n.factorial : ℝ) * (C ^ n * (n.factorial : ℝ))
          = (r ^ n * C ^ n) * ((n.factorial : ℝ) / (n.factorial : ℝ)) := by ring
      rw [this, div_self (ne_of_gt hf), mul_one]
    rw [← h2]
    exact h1
  have hlt : r * C < 1 := by
    have := (lt_div_iff₀ hC).mp hr
    linarith
  have hgeom : Summable (fun n : ℕ => (r * C) ^ n) :=
    summable_geometric_of_lt_one (mul_nonneg hr0 hC.le) hlt
  exact Summable.of_nonneg_of_le
    (fun n => mul_nonneg (div_nonneg (pow_nonneg hr0 n) (by positivity)) (hm n)) hbound hgeom

/-- **Moment determinacy from the Lemma I.5.34 factorial bound.**  Two finite measures on `ℝ`
supported in `[0,∞)` with the same moments and a factorial bound on the absolute moments of one of
them coincide.  This is the step for which the source invokes Lemma I.5.34. -/
theorem Measure.eq_of_forall_moment_eq_of_factorial_bound {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ0 : ∀ᵐ x : ℝ ∂μ, 0 ≤ x) (hν0 : ∀ᵐ x : ℝ ∂ν, 0 ≤ x)
    (hμint : ∀ n : ℕ, Integrable (fun x : ℝ => |x| ^ n) μ)
    (hνint : ∀ n : ℕ, Integrable (fun x : ℝ => |x| ^ n) ν)
    (hmom : ∀ n : ℕ, ∫ x, x ^ n ∂ν = ∫ x, x ^ n ∂μ)
    {C : ℝ} (hC : 0 < C) (hfac : ∀ n : ℕ, ∫ x, |x| ^ n ∂ν ≤ C ^ n * (n.factorial : ℝ)) :
    μ = ν := by
  have hC2 : (0 : ℝ) < 2 * C := by positivity
  refine PercLib.CriticalLRP.MomentProblem.Measure.eq_of_forall_moment_eq_of_summable
    hμ0 hν0 hμint hνint hmom (r := 1 / (2 * C)) (div_pos one_pos hC2) ?_
  have hlast : 1 / (2 * C) < 1 / C := by
    rw [div_lt_div_iff₀ hC2 hC]
    linarith
  exact summable_div_factorial_mul_of_le_factorial hC
    (fun n => integral_nonneg fun x => by positivity) hfac (by positivity) hlast

end FactorialDeterminacy

#print axioms FactorialDeterminacy.Measure.eq_of_forall_moment_eq_of_factorial_bound
