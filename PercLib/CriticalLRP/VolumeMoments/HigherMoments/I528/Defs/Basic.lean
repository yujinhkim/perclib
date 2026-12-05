module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I527.SourceMono.Monomial
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Definitions for the general I.5.28 monomial splitting algebra

A `SourceMonomial` is an ordered list of linear factors. A colouring assigns
each occurrence to one of three factors. A splitting forgets the order within
each of the three factors, and is therefore a triple of multisets. Its
multiplicity is the cardinality of the colouring fibre. This is the exact
`N(S)` bookkeeping: occurrences of distinct directions remain distinguishable,
while permutations of repeated directions in a fixed ordered representation are
counted.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open scoped BigOperators
open Finset

namespace PercLib.CriticalLRP.I528

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I527

/-- An ordered three-colouring of the linear factors of `P`. -/
abbrev Colouring {d : ℕ} (P : SourceMonomial d) : Type := Fin P.degree → Fin 3

/-- The three unordered factors selected by a colouring. -/
noncomputable def splitFactor {d : ℕ} (P : SourceMonomial d)
    (c : Colouring P) (k : Fin 3) : Multiset (Fin d → ℝ) :=
  (Finset.univ.filter fun j => c j = k).val.map P.direction

/-- The finite set of distinct ordered splittings of one monomial. -/
noncomputable def splittingSet {d : ℕ} (P : SourceMonomial d) :
    Finset (Fin 3 → Multiset (Fin d → ℝ)) :=
  Finset.univ.image (splitFactor P)

/-- `N(S)`: the exact number of ordered colourings representing `S`. -/
noncomputable def multiplicity {d : ℕ} (P : SourceMonomial d)
    (S : Fin 3 → Multiset (Fin d → ℝ)) : ℕ :=
  (Finset.univ.filter fun c : Colouring P => splitFactor P c = S).card

/-- The original monomial as an unordered list of linear factors. -/
noncomputable def factorMultiset {d : ℕ} (P : SourceMonomial d) :
    Multiset (Fin d → ℝ) :=
  Finset.univ.val.map P.direction

/-- Evaluation of a multiset of linear factors on an arbitrary vertex type. -/
noncomputable def multisetEval {d : ℕ} {V : Type*}
    (ell : (Fin d → ℝ) → V → ℝ) (m : Multiset (Fin d → ℝ)) (x : V) : ℝ :=
  (m.map fun u => ell u x).prod

/-- Ordered evaluation, before forgetting the order within each factor. -/
noncomputable def orderedEval {d : ℕ} {V : Type*}
    (ell : (Fin d → ℝ) → V → ℝ) (P : SourceMonomial d) (x : V) : ℝ :=
  ∏ j, ell (P.direction j) x

/-- The three factors in the source order `P₁(x) P₂(z) P₃(w)`. -/
noncomputable def splitDisplacementEval {d : ℕ} {V : Type*}
    (ell : (Fin d → ℝ) → V → ℝ) (S : Fin 3 → Multiset (Fin d → ℝ))
    (x z w : V) : ℝ :=
  multisetEval ell (S 0) x * multisetEval ell (S 1) z * multisetEval ell (S 2) w

/-- All choices of one splitting for each index in `I`. -/
noncomputable def familySplittingSet {d n : ℕ} (P : Fin n → SourceMonomial d)
    (I : Finset (Fin n)) : Finset ((i : I) → Fin 3 → Multiset (Fin d → ℝ)) :=
  Fintype.piFinset fun i => splittingSet (P i)

/-- The product of the per-monomial factorization multiplicities. -/
noncomputable def familyMultiplicity {d n : ℕ} (P : Fin n → SourceMonomial d)
    (I : Finset (Fin n)) (S : (i : I) → Fin 3 → Multiset (Fin d → ℝ)) : ℕ :=
  ∏ i : I, multiplicity (P i) (S i)

/-- Product of the `n` independent finite sums. By `Fintype.prod_sum`, this is
also the ordered `n`-tuple sum with one common finite vertex set. -/
noncomputable def finiteWeightSum {n : ℕ} {V : Type*} (q : Fin n → V → ℝ)
    (A : Finset V) : ℝ :=
  ∏ i, ∑ x ∈ A, q i x

/-- For `i ∈ I` use the restored set `B`; for `i ∉ I` use the old set `A`. -/
noncomputable def finiteWeightPartition {n : ℕ} {V : Type*} (q : Fin n → V → ℝ)
    (A B : Finset V) (I : Finset (Fin n)) : ℝ :=
  (∏ i ∈ I, ∑ x ∈ B, q i x) * (∏ i ∈ Iᶜ, ∑ x ∈ A, q i x)

/-- One source splitting summand. The attachment factor `P₁(x)`, new-cluster
factor `P₂(z-y)`, and bridge displacement factor `P₃(y-x)` remain separate. -/
noncomputable def restoredSplitTerm {d n : ℕ} {V : Type*} [Sub V]
    (ell : (Fin d → ℝ) → V → ℝ) (A B : Finset V)
    (P : Fin n → SourceMonomial d) (I : Finset (Fin n))
    (S : (i : I) → Fin 3 → Multiset (Fin d → ℝ)) (x y : V) : ℝ :=
  (familyMultiplicity P I S : ℝ) *
    ((∏ i : I, multisetEval ell (S i 0) x * multisetEval ell (S i 2) (y - x)) *
      (∏ i : I, ∑ z ∈ B, multisetEval ell (S i 1) (z - y))) *
    (∏ i ∈ Iᶜ, ∑ z ∈ A, orderedEval ell (P i) z)

/-- The complete finite-configuration expansion over all nonempty `I` and all
ordered monomial splittings, with their exact multiplicities. -/
noncomputable def restoredIncrement {d n : ℕ} {V : Type*} [Sub V]
    (ell : (Fin d → ℝ) → V → ℝ) (A B : Finset V)
    (P : Fin n → SourceMonomial d) (x y : V) : ℝ :=
  ∑ I ∈ Finset.univ.filter fun I : Finset (Fin n) => I.Nonempty,
    ∑ S ∈ familySplittingSet P I, restoredSplitTerm ell A B P I S x y

end PercLib.CriticalLRP.I528
