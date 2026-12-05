/-
Integration source: `.ultramath/smx9xhkmx/m4/I521M4/Expansion.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Remaining source/maths inputs stay explicit at their conditional scope.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.I521.PolynomialAssembly.Defs

/-!
# Finite expansions of real polynomials and cutoff cluster sums

Every interchange in this file is either a finite commutative-algebra identity
or uses an explicit `Summable`/`Integrable` premise. In particular, the totalized
real `tsum` is never treated as unconditionally additive.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

attribute [local instance] Classical.propDecidable Classical.decEq

open MeasureTheory Filter Finset
open scoped BigOperators Topology

namespace PercLib.CriticalLRP.I521

open PercLib.CriticalLRP
open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.TreeExpansion

/-- Multiplication commutes with the multiplicities in a `Finsupp.toMultiset`. -/
theorem prod_map_toMultiset {α β : Type} [CommMonoid β]
    (m : α →₀ ℕ) (F : α → β) :
    (m.toMultiset.map F).prod = m.prod fun a n => F a ^ n := by
  refine m.induction ?_ ?_
  · rw [Finsupp.toMultiset_zero, Multiset.map_zero, Multiset.prod_zero,
      Finsupp.prod_zero_index]
  · intro a n g _ _ ih
    rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.prod_add, ih,
      Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.prod_nsmul,
      Finsupp.prod_add_index' (fun a => pow_zero (F a))
        (fun a m n => pow_add (F a) m n),
      Finsupp.prod_single_index (h := fun a n => F a ^ n) (pow_zero (F a)),
      Multiset.map_singleton, Multiset.prod_singleton]

/-- A coordinate monomial evaluates to the original `MvPolynomial` monomial. -/
theorem continuumMonomialEval_coordinateMonomial {d : ℕ}
    (m : Fin d →₀ ℕ) (x : Fin d → ℝ) :
    continuumMonomialEval (coordinateMonomial m) x =
      m.prod fun j n => x j ^ n := by
  classical
  unfold continuumMonomialEval coordinateMonomial
  rw [Multiset.map_map]
  have hdir (j : Fin d) : (∑ k, coordinateDirection j k * x k) = x j := by
    simp [coordinateDirection, Pi.single_apply]
  simp only [Function.comp_apply]
  simp_rw [hdir]
  exact prod_map_toMultiset m x

/-- A real polynomial is the finite signed sum of its supporting coordinate
monomials. The zero polynomial is the empty sum. -/
theorem continuumPolynomialEval_eq_sum {d : ℕ} (P : SourcePolynomial d)
    (x : Fin d → ℝ) :
    continuumPolynomialEval P x =
      ∑ m : (P.support), P.coeff m.1 *
        continuumMonomialEval (coordinateMonomial m.1) x := by
  classical
  unfold continuumPolynomialEval
  conv_lhs => rw [MvPolynomial.as_sum P]
  rw [MvPolynomial.eval_sum]
  rw [← P.support.sum_attach]
  apply Finset.sum_congr rfl
  intro m hm
  rw [MvPolynomial.eval_monomial, continuumMonomialEval_coordinateMonomial]

/-- Finite product form of the polynomial expansion. -/
theorem prod_continuumPolynomialEval {d : ℕ} {ι : Type} [Fintype ι]
    (P : ι → SourcePolynomial d) (x : ι → (Fin d → ℝ)) :
    ∏ i, continuumPolynomialEval (P i) (x i) =
      ∑ ρ : PolynomialChoice P, polynomialChoiceCoeff P ρ *
        ∏ i, continuumMonomialEval (polynomialChoiceMonomial P ρ i) (x i) := by
  classical
  simp_rw [continuumPolynomialEval_eq_sum]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro ρ hρ
  rw [polynomialChoiceCoeff, Finset.prod_mul_distrib]
  rfl

/-- A finite sum of summable real-valued families can be commuted with `tsum`. -/
theorem tsum_fintype_sum_of_summable {κ β : Type} [Fintype κ]
    (f : κ → β → ℝ) (hf : ∀ k, Summable (f k)) :
    (∑' b, ∑ k, f k b) = ∑ k, ∑' b, f k b := by
  classical
  rw [Summable.tsum_finsetSum]
  intro k hk
  exact hf k

/-- Finite linearity of the actual signed tuple sum for arbitrary polynomials.
Only summability of each signed supporting monomial is needed. -/
theorem scaledClusterPolynomial_eq_sum (M : SourceModelData)
    {ι : Type} [Fintype ι] (σ : ℝ) (P : ι → SourcePolynomial M.d)
    (ω : Config M.V)
    (hsum : ∀ ρ : PolynomialChoice P, Summable (fun x : ι → M.V =>
      (∏ i, continuumMonomialEval (polynomialChoiceMonomial P ρ i)
        (fun j => (x i j : ℝ) / σ)) *
      (if ∀ i, x i ∈ cluster ω 0 then (1 : ℝ) else 0))) :
    scaledClusterPolynomial M σ P ω =
      ∑ ρ : PolynomialChoice P, polynomialChoiceCoeff P ρ *
        scaledClusterMonomial M σ (polynomialChoiceMonomial P ρ) ω := by
  classical
  unfold scaledClusterPolynomial scaledClusterMonomial
  calc
    (∑' x : ι → M.V, (∏ i, continuumPolynomialEval (P i)
        (fun j => (x i j : ℝ) / σ)) *
      (if ∀ i, x i ∈ cluster ω 0 then (1 : ℝ) else 0)) =
        ∑' x : ι → M.V, ∑ ρ : PolynomialChoice P,
          polynomialChoiceCoeff P ρ *
            ((∏ i, continuumMonomialEval (polynomialChoiceMonomial P ρ i)
              (fun j => (x i j : ℝ) / σ)) *
            (if ∀ i, x i ∈ cluster ω 0 then (1 : ℝ) else 0)) := by
      apply tsum_congr
      intro x
      rw [prod_continuumPolynomialEval, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ρ hρ
      ring
    _ = ∑ ρ : PolynomialChoice P, ∑' x : ι → M.V,
          polynomialChoiceCoeff P ρ *
            ((∏ i, continuumMonomialEval (polynomialChoiceMonomial P ρ i)
              (fun j => (x i j : ℝ) / σ)) *
            (if ∀ i, x i ∈ cluster ω 0 then (1 : ℝ) else 0)) := by
      apply tsum_fintype_sum_of_summable
      intro ρ
      exact (hsum ρ).mul_left (polynomialChoiceCoeff P ρ)
    _ = ∑ ρ : PolynomialChoice P, polynomialChoiceCoeff P ρ *
          ∑' x : ι → M.V,
            ((∏ i, continuumMonomialEval (polynomialChoiceMonomial P ρ i)
              (fun j => (x i j : ℝ) / σ)) *
            (if ∀ i, x i ∈ cluster ω 0 then (1 : ℝ) else 0)) := by
      apply Finset.sum_congr rfl
      intro ρ hρ
      rw [tsum_mul_left]

end PercLib.CriticalLRP.I521
