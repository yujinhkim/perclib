module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I528.Algebra

/-! # Nonempty-part and restored-cluster finite sum expansions -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.hashCommand false

@[expose] public section

open scoped BigOperators
open Finset

namespace PercLib.CriticalLRP.I528

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I527

variable {n : ℕ} {V : Type*}

/-- The product-of-sums definition is exactly the finite ordered-tuple sum. -/
theorem finiteWeightSum_eq_sum_pi (q : Fin n → V → ℝ) (A : Finset V) :
    finiteWeightSum q A =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin n => A), ∏ i, q i (x i) := by
  classical
  exact Finset.prod_univ_sum (fun _ : Fin n => A) (fun i x => q i x)

/-- A disjoint union gives all ordered choices of old/new summands, with no
nonempty restriction yet. -/
theorem finiteWeightSum_union [DecidableEq V] (q : Fin n → V → ℝ) (A B : Finset V)
    (hAB : Disjoint A B) :
    finiteWeightSum q (A ∪ B) = ∑ I : Finset (Fin n), finiteWeightPartition q A B I := by
  classical
  unfold finiteWeightSum
  calc
    (∏ i, ∑ x ∈ A ∪ B, q i x) =
        ∏ i, ((∑ x ∈ B, q i x) + (∑ x ∈ A, q i x)) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [Finset.sum_union hAB, add_comm]
    _ = ∑ I : Finset (Fin n), finiteWeightPartition q A B I :=
      Fintype.prod_add (fun i => ∑ x ∈ B, q i x) (fun i => ∑ x ∈ A, q i x)

/-- Subtracting the old sum removes exactly the empty part. -/
theorem finiteWeightSum_union_sub [DecidableEq V] (q : Fin n → V → ℝ) (A B : Finset V)
    (hAB : Disjoint A B) :
    finiteWeightSum q (A ∪ B) - finiteWeightSum q A =
      ∑ I ∈ Finset.univ.filter fun I : Finset (Fin n) => I.Nonempty,
        finiteWeightPartition q A B I := by
  classical
  have hu := finiteWeightSum_union q A B hAB
  have hempty : finiteWeightPartition q A B ∅ = finiteWeightSum q A := by
    simp [finiteWeightPartition, finiteWeightSum]
  have hfilter :
      (Finset.univ.filter fun I : Finset (Fin n) => I.Nonempty) = Finset.univ.erase ∅ := by
    ext I
    simp [Finset.nonempty_iff_ne_empty]
  calc
    finiteWeightSum q (A ∪ B) - finiteWeightSum q A =
        (∑ I : Finset (Fin n), finiteWeightPartition q A B I) - finiteWeightSum q A := by
      rw [← hu]
    _ = (finiteWeightPartition q A B ∅ +
          ∑ I ∈ Finset.univ.erase ∅, finiteWeightPartition q A B I) - finiteWeightSum q A := by
      rw [Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅)]
    _ = ∑ I ∈ Finset.univ.erase ∅, finiteWeightPartition q A B I := by
      rw [hempty]
      ring
    _ = ∑ I ∈ Finset.univ.filter fun I : Finset (Fin n) => I.Nonempty,
          finiteWeightPartition q A B I := by rw [hfilter]

variable {d : ℕ}
variable (ell : (Fin d → ℝ) → V → ℝ)

/-- Summing a restored-point monomial expansion over the restored finite set. -/
theorem sum_orderedEval_displacement [AddCommGroup V]
    (hadd : ∀ u a b, ell u (a + b) = ell u a + ell u b)
    (P : SourceMonomial d) (B : Finset V) (x y : V) :
    (∑ z ∈ B, orderedEval ell P z) =
      ∑ S ∈ splittingSet P, (multiplicity P S : ℝ) *
        (multisetEval ell (S 0) x * multisetEval ell (S 2) (y - x) *
          ∑ z ∈ B, multisetEval ell (S 1) (z - y)) := by
  classical
  have hsum :
      (∑ z ∈ B, orderedEval ell P z) =
        ∑ z ∈ B, ∑ S ∈ splittingSet P, (multiplicity P S : ℝ) *
          splitDisplacementEval ell S x (z - y) (y - x) := by
    apply Finset.sum_congr rfl
    intro z _
    exact orderedEval_displacement ell hadd P z x y
  rw [hsum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  unfold splitDisplacementEval
  ring

/-- The old/new partition summand expands into all independent splittings on
`I`, with the product of their exact multiplicities. -/
theorem finiteWeightPartition_eq_sum_splitting [AddCommGroup V]
    (hadd : ∀ u a b, ell u (a + b) = ell u a + ell u b)
    (A B : Finset V) (P : Fin n → SourceMonomial d) (I : Finset (Fin n)) (x y : V) :
    finiteWeightPartition (fun i => orderedEval ell (P i)) A B I =
      ∑ S ∈ familySplittingSet P I, restoredSplitTerm ell A B P I S x y := by
  classical
  unfold finiteWeightPartition
  calc
    (∏ i ∈ I, ∑ z ∈ B, orderedEval ell (P i) z) *
        (∏ i ∈ Iᶜ, ∑ z ∈ A, orderedEval ell (P i) z) =
      (∏ i : I, ∑ z ∈ B, orderedEval ell (P i) z) *
        (∏ i ∈ Iᶜ, ∑ z ∈ A, orderedEval ell (P i) z) := by
      congr 1
      exact (Finset.prod_coe_sort I (fun i : Fin n => ∑ z ∈ B, orderedEval ell (P i) z)).symm
    _ = (∏ i : I, ∑ S ∈ splittingSet (P i), (multiplicity (P i) S : ℝ) *
          (multisetEval ell (S 0) x * multisetEval ell (S 2) (y - x) *
            ∑ z ∈ B, multisetEval ell (S 1) (z - y))) *
        (∏ i ∈ Iᶜ, ∑ z ∈ A, orderedEval ell (P i) z) := by
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      exact sum_orderedEval_displacement ell hadd (P i) B x y
    _ = (∑ S ∈ familySplittingSet P I,
          ∏ i : I, (multiplicity (P i) (S i) : ℝ) *
            (multisetEval ell (S i 0) x * multisetEval ell (S i 2) (y - x) *
              ∑ z ∈ B, multisetEval ell (S i 1) (z - y))) *
        (∏ i ∈ Iᶜ, ∑ z ∈ A, orderedEval ell (P i) z) := by
      rw [familySplittingSet, Finset.prod_univ_sum]
    _ = ∑ S ∈ familySplittingSet P I, restoredSplitTerm ell A B P I S x y := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro S _
      simp only [restoredSplitTerm, familyMultiplicity, Nat.cast_prod,
        Finset.prod_mul_distrib]

/-- **Complete finite-configuration monomial increment.** The left side is the
ordered `n`-fold monomial sum on `A ∪ B` minus that on `A`. The right side keeps
every nonempty `I`, every splitting family, its exact `N(S)`, and all old,
restored, attachment and bridge factors. -/
theorem finiteWeightSum_union_sub_orderedEval [DecidableEq V] [AddCommGroup V]
    (hadd : ∀ u a b, ell u (a + b) = ell u a + ell u b)
    (A B : Finset V) (hAB : Disjoint A B)
    (P : Fin n → SourceMonomial d) (x y : V) :
    finiteWeightSum (fun i => orderedEval ell (P i)) (A ∪ B) -
        finiteWeightSum (fun i => orderedEval ell (P i)) A =
      restoredIncrement ell A B P x y := by
  classical
  calc
    finiteWeightSum (fun i => orderedEval ell (P i)) (A ∪ B) -
        finiteWeightSum (fun i => orderedEval ell (P i)) A =
      ∑ I ∈ Finset.univ.filter fun I : Finset (Fin n) => I.Nonempty,
        finiteWeightPartition (fun i => orderedEval ell (P i)) A B I :=
      finiteWeightSum_union_sub _ A B hAB
    _ = ∑ I ∈ Finset.univ.filter fun I : Finset (Fin n) => I.Nonempty,
        ∑ S ∈ familySplittingSet P I, restoredSplitTerm ell A B P I S x y := by
      apply Finset.sum_congr rfl
      intro I _
      exact finiteWeightPartition_eq_sum_splitting ell hadd A B P I x y
    _ = restoredIncrement ell A B P x y := rfl

end PercLib.CriticalLRP.I528

