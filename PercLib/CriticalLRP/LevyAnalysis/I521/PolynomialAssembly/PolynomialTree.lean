/-
Integration source: `.ultramath/smx9xhkmx/m4/I521M4/PolynomialTree.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Remaining source/maths inputs stay explicit at their conditional scope.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.I521.PolynomialAssembly.TreeLinearity

/-!
# Polynomial linearity of signed non-plane tree coefficients

The actual `SignedDiagram.positionIntegral` is expanded, not replaced by a new
abstract coefficient. Global supporting-monomial choices are then identified
with tree-structured choices through `RTree.LeafPos`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

attribute [local instance] Classical.propDecidable Classical.decEq

open MeasureTheory Filter Finset
open scoped BigOperators Topology

namespace PercLib.CriticalLRP.I521

open PercLib.CriticalLRP
open PercLib.CriticalLRP.TreeExpansion

/-- Finite expansion of the actual outer position integral. -/
theorem SignedDiagram.positionIntegral_expansion {ι E : Type} [MeasurableSpace E]
    [Zero E] [Fintype ι] [DecidableEq ι] (μ : Measure E) (G : E → E → ℝ)
    (κ : ι → Type) [(i : ι) → Fintype (κ i)] (base expanded : ι → E → ℝ)
    (test : (i : ι) → κ i → E → ℝ) (coeff : (i : ι) → κ i → ℝ)
    (t : RTree ι) (ht : t.leaves.Nodup)
    (hinner : TreeExpansionInnerIntegrable μ G κ base test t)
    (houter : TreeExpansionOuterIntegrable μ G κ base test t)
    (hexpand : ∀ i y, expanded i y = ∑ k : κ i, coeff i k * test i k y) :
    positionIntegral μ G expanded t =
      ∑ q : TreeChoice κ t, treeChoiceCoeff κ coeff t q *
        positionIntegral μ G (treeChoiceTest κ base test t q) t := by
  classical
  unfold positionIntegral
  calc
    (∫ x, subtreeWeight μ G expanded t x 0 ∂Measure.pi fun _ : ι => μ) =
        ∫ x, ∑ q : TreeChoice κ t, treeChoiceCoeff κ coeff t q *
          subtreeWeight μ G (treeChoiceTest κ base test t q) t x 0
          ∂Measure.pi fun _ : ι => μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact subtreeWeight_expansion μ G κ base expanded test coeff t ht hinner hexpand x 0
    _ = ∑ q : TreeChoice κ t, ∫ x, treeChoiceCoeff κ coeff t q *
          subtreeWeight μ G (treeChoiceTest κ base test t q) t x 0
          ∂Measure.pi fun _ : ι => μ := by
      apply integral_finsetSum
      intro q hq
      exact (houter q).const_mul (treeChoiceCoeff κ coeff t q)
    _ = ∑ q : TreeChoice κ t, treeChoiceCoeff κ coeff t q *
          ∫ x, subtreeWeight μ G (treeChoiceTest κ base test t q) t x 0
          ∂Measure.pi fun _ : ι => μ := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [integral_const_mul]

/-- A chosen source-orbit representative is fully labelled. -/
theorem fullyLabelled_orbitRep {ι : Type} [Fintype ι] [DecidableEq ι]
    [Fintype (RTree.LT ι)] (S : {S : Finset (RTree ι) // S ∈ RTree.swapOrbits ι}) :
    RTree.FullyLabelled (RTree.orbitRep ι S) := by
  obtain ⟨t, ht⟩ := RTree.mem_swapOrbits.mp S.2
  have hm := RTree.orbitRep_mem S
  rw [← ht] at hm
  have hp := RTree.perm_of_mem_swapFiber hm
  exact ⟨hp.nodup_iff.mpr t.2.1, hp.length_eq.trans t.2.2⟩

/-- Expansion of a position integral over all supporting monomials of the
actual source polynomial family. -/
theorem positionIntegral_polynomial_eq_sum {d : ℕ} {ι : Type} [Fintype ι]
    (μ : Measure (Fin d → ℝ)) (G : (Fin d → ℝ) → ℝ)
    (P : ι → SourcePolynomial d) (t : RTree ι) (ht : RTree.FullyLabelled t)
    (hinner : TreeExpansionInnerIntegrable μ (fun v x => G (v - x))
      (fun i => (P i).support) zeroTreeTest (polynomialTreeTest P) t)
    (houter : TreeExpansionOuterIntegrable μ (fun v x => G (v - x))
      (fun i => (P i).support) zeroTreeTest (polynomialTreeTest P) t) :
    SignedDiagram.positionIntegral μ (fun v x => G (v - x))
        (fun i => continuumPolynomialEval (P i)) t =
      ∑ q : TreeChoice (fun i => (P i).support) t,
        treeChoiceCoeff (fun i => (P i).support)
          (fun i m => (P i).coeff m.1) t q *
        SignedDiagram.positionIntegral μ (fun v x => G (v - x))
          (treeChoiceTest (fun i => (P i).support) zeroTreeTest
            (polynomialTreeTest P) t q) t := by
  classical
  apply SignedDiagram.positionIntegral_expansion μ (fun v x => G (v - x))
    (fun i => (P i).support) zeroTreeTest
    (fun i => continuumPolynomialEval (P i)) (polynomialTreeTest P)
    (fun i m => (P i).coeff m.1) t ht.1 hinner houter
  intro i y
  simpa only [polynomialTreeTest] using continuumPolynomialEval_eq_sum (P i) y

/-- Reindex polynomial tree expansion by the same global choices used for the
cutoff cluster moments. -/
theorem positionIntegral_polynomial_eq_globalSum {d : ℕ} {ι : Type} [Fintype ι]
    (μ : Measure (Fin d → ℝ)) (G : (Fin d → ℝ) → ℝ)
    (P : ι → SourcePolynomial d) (t : RTree ι) (ht : RTree.FullyLabelled t)
    (hinner : TreeExpansionInnerIntegrable μ (fun v x => G (v - x))
      (fun i => (P i).support) zeroTreeTest (polynomialTreeTest P) t)
    (houter : TreeExpansionOuterIntegrable μ (fun v x => G (v - x))
      (fun i => (P i).support) zeroTreeTest (polynomialTreeTest P) t) :
    SignedDiagram.positionIntegral μ (fun v x => G (v - x))
        (fun i => continuumPolynomialEval (P i)) t =
      ∑ ρ : PolynomialChoice P, polynomialChoiceCoeff P ρ *
        SignedDiagram.positionIntegral μ (fun v x => G (v - x))
          (fun i => continuumMonomialEval (polynomialChoiceMonomial P ρ i)) t := by
  classical
  rw [positionIntegral_polynomial_eq_sum μ G P t ht hinner houter]
  let e : PolynomialChoice P ≃ TreeChoice (fun i => (P i).support) t :=
    Equiv.ofBijective (fun ρ => globalTreeChoice (fun i => (P i).support) ρ t)
      ⟨globalTreeChoice_injective_of_fullyLabelled (fun i => (P i).support) ht,
        globalTreeChoice_surjective_of_fullyLabelled (fun i => (P i).support) ht⟩
  calc
    (∑ q : TreeChoice (fun i => (P i).support) t,
        treeChoiceCoeff (fun i => (P i).support)
          (fun i m => (P i).coeff m.1) t q *
        SignedDiagram.positionIntegral μ (fun v x => G (v - x))
          (treeChoiceTest (fun i => (P i).support) zeroTreeTest
            (polynomialTreeTest P) t q) t) =
        ∑ ρ : PolynomialChoice P,
          treeChoiceCoeff (fun i => (P i).support)
            (fun i m => (P i).coeff m.1) t (e ρ) *
          SignedDiagram.positionIntegral μ (fun v x => G (v - x))
            (treeChoiceTest (fun i => (P i).support) zeroTreeTest
              (polynomialTreeTest P) t (e ρ)) t :=
      (e.sum_comp _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro ρ hρ
      have hc := treeChoiceCoeff_globalTreeChoice (fun i => (P i).support)
        (fun i m => (P i).coeff m.1) ρ ht
      change treeChoiceCoeff (fun i => (P i).support)
          (fun i m => (P i).coeff m.1) t
          (globalTreeChoice (fun i => (P i).support) ρ t) * _ = _
      rw [hc]
      congr 1
      unfold SignedDiagram.positionIntegral
      apply integral_congr_ae
      filter_upwards [] with x
      apply SignedDiagram.subtreeWeight_congr
      intro i hi
      exact treeChoiceTest_globalTreeChoice (fun i => (P i).support)
        zeroTreeTest (polynomialTreeTest P) ρ t hi

/-- The actual non-plane signed tree coefficient of arbitrary source
polynomials is the finite signed sum of existing monomial coefficients. -/
theorem polynomialSignedTreeCoefficient_eq_sum {d : ℕ} {ι : Type} [Fintype ι]
    (μ : Measure (Fin d → ℝ)) (G : (Fin d → ℝ) → ℝ)
    (P : ι → SourcePolynomial d)
    (hinner : ∀ t : RTree ι, RTree.FullyLabelled t →
      TreeExpansionInnerIntegrable μ (fun v x => G (v - x))
        (fun i => (P i).support) zeroTreeTest (polynomialTreeTest P) t)
    (houter : ∀ t : RTree ι, RTree.FullyLabelled t →
      TreeExpansionOuterIntegrable μ (fun v x => G (v - x))
        (fun i => (P i).support) zeroTreeTest (polynomialTreeTest P) t) :
    polynomialSignedTreeCoefficient μ G P =
      ∑ ρ : PolynomialChoice P, polynomialChoiceCoeff P ρ *
        signedTreeCoefficient μ G (polynomialChoiceMonomial P ρ) := by
  classical
  unfold polynomialSignedTreeCoefficient
  calc
    (∑ S ∈ (RTree.swapOrbits ι).attach,
        SignedDiagram.positionIntegral μ (fun v x => G (v - x))
          (fun i => continuumPolynomialEval (P i)) (RTree.orbitRep ι S)) =
        ∑ S ∈ (RTree.swapOrbits ι).attach, ∑ ρ : PolynomialChoice P,
          polynomialChoiceCoeff P ρ *
            SignedDiagram.positionIntegral μ (fun v x => G (v - x))
              (fun i => continuumMonomialEval (polynomialChoiceMonomial P ρ i))
              (RTree.orbitRep ι S) := by
      apply Finset.sum_congr rfl
      intro S hS
      exact positionIntegral_polynomial_eq_globalSum μ G P _
        (fullyLabelled_orbitRep S) (hinner _ (fullyLabelled_orbitRep S))
        (houter _ (fullyLabelled_orbitRep S))
    _ = ∑ ρ : PolynomialChoice P, ∑ S ∈ (RTree.swapOrbits ι).attach,
          polynomialChoiceCoeff P ρ *
            SignedDiagram.positionIntegral μ (fun v x => G (v - x))
              (fun i => continuumMonomialEval (polynomialChoiceMonomial P ρ i))
              (RTree.orbitRep ι S) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro ρ hρ
      rw [← Finset.mul_sum]
      unfold signedTreeCoefficient
      rfl

end PercLib.CriticalLRP.I521
