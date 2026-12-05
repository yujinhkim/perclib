/-
Integration source: `.ultramath/smx9xhkmx/m5/src/I529M5/Defs.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Remaining source/maths inputs stay explicit at their conditional scope.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I528.SourceAssembly.Normalization
public import PercLib.CriticalLRP.Analysis.LatticeBallRiemannAsymptotic.Basic

/-! # Signed arbitrary-degree bridge monomials for Lemma I.5.29 -/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory
open scoped BigOperators Topology

namespace PercLib.CriticalLRP.I529

open PercLib.CriticalLRP.I528
open LongRangePercolation.LatticeBallRiemann
open LongRangePercolation.LatticeBallRiemann.SourceNormData

/-- The real inner product used to extend a source linear form from the
integer lattice to its unit cells. -/
noncomputable def realLinear {d : ℕ} (u x : Fin d → ℝ) : ℝ :=
  ∑ i, x i * u i

/-- A signed product of arbitrarily many, not necessarily distinct, source
linear forms. Its degree is exactly `m.card`; no evenness is imposed. -/
noncomputable def realMonomialEval {d : ℕ}
    (m : Multiset (Fin d → ℝ)) (x : Fin d → ℝ) : ℝ :=
  multisetEval realLinear m x

/-- The cell-centre evaluation is definitionally the source lattice-mononomial
evaluation. -/
@[simp] theorem realMonomialEval_toReal {d : ℕ}
    (m : Multiset (Fin d → ℝ)) (x : Fin d → ℤ) :
    realMonomialEval m (toReal x) =
      multisetEval (fun (u : Fin d → ℝ) (z : Fin d → ℤ) => I59.latticeDot z u) m x := by
  rfl

@[simp] theorem realMonomialEval_empty {d : ℕ} (x : Fin d → ℝ) :
    realMonomialEval 0 x = 1 := by
  rfl

@[simp] theorem realMonomialEval_cons {d : ℕ} (u : Fin d → ℝ)
    (m : Multiset (Fin d → ℝ)) (x : Fin d → ℝ) :
    realMonomialEval (u ::ₘ m) x = realLinear u x * realMonomialEval m x := by
  simp [realMonomialEval, multisetEval]

@[simp] theorem realMonomialEval_singleton {d : ℕ} (u x : Fin d → ℝ) :
    realMonomialEval {u} x = realLinear u x := by
  simpa using realMonomialEval_cons u 0 x

/-- Generic multiplicativity under concatenation. -/
@[simp] theorem multisetEval_add {d : ℕ} {V : Type*}
    (ell : (Fin d → ℝ) → V → ℝ) (m n : Multiset (Fin d → ℝ)) (x : V) :
    multisetEval ell (m + n) x = multisetEval ell m x * multisetEval ell n x := by
  simp [multisetEval]

/-- Generic finite-sum distribution for `I528.multisetEval`. -/
@[simp] theorem multisetEval_sum {d : ℕ} {V ι : Type*}
    (ell : (Fin d → ℝ) → V → ℝ) (s : Finset ι)
    (m : ι → Multiset (Fin d → ℝ)) (x : V) :
    multisetEval ell (∑ i ∈ s, m i) x = ∏ i ∈ s, multisetEval ell (m i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [multisetEval]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, multisetEval_add, ih, Finset.prod_insert ha]

/-- Evaluation is multiplicative in the concatenation of factor multisets. -/
@[simp] theorem realMonomialEval_add {d : ℕ} (m n : Multiset (Fin d → ℝ))
    (x : Fin d → ℝ) :
    realMonomialEval (m + n) x = realMonomialEval m x * realMonomialEval n x := by
  simp [realMonomialEval, multisetEval]

/-- Evaluation of a finite sum of factor multisets is the finite product of
individual evaluations. -/
@[simp] theorem realMonomialEval_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (m : ι → Multiset (Fin d → ℝ)) (x : Fin d → ℝ) :
    realMonomialEval (∑ i ∈ s, m i) x = ∏ i ∈ s, realMonomialEval (m i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

/-- The single multiset collecting every third (bridge) factor of a family
splitting. This is deliberately a sum of multisets, so repeated directions and
arbitrary degrees are retained. -/
noncomputable def bridgeMultiset {d n : ℕ} {I : Finset (Fin n)}
    (S : (i : I) → Fin 3 → Multiset (Fin d → ℝ)) : Multiset (Fin d → ℝ) :=
  ∑ i : I, S i 2

/-- The collected bridge multiset has exactly the accepted `thirdDegree`. -/
@[simp] theorem card_bridgeMultiset {d n : ℕ} {I : Finset (Fin n)}
    (S : (i : I) → Fin 3 → Multiset (Fin d → ℝ)) :
    (bridgeMultiset S).card = thirdDegree S := by
  simp [bridgeMultiset, thirdDegree]

/-- Generic complete third-factor product for the collected bridge multiset. -/
@[simp] theorem multisetEval_bridgeMultiset {d n : ℕ} {V : Type*}
    {I : Finset (Fin n)} (ell : (Fin d → ℝ) → V → ℝ)
    (S : (i : I) → Fin 3 → Multiset (Fin d → ℝ)) (x : V) :
    multisetEval ell (bridgeMultiset S) x = ∏ i : I, multisetEval ell (S i 2) x := by
  exact multisetEval_sum ell Finset.univ (fun i : I => S i 2) x

/-- The complete arbitrary-degree third-factor product is one bridge
multiset evaluation. -/
@[simp] theorem realMonomialEval_bridgeMultiset {d n : ℕ} {I : Finset (Fin n)}
    (S : (i : I) → Fin 3 → Multiset (Fin d → ℝ)) (x : Fin d → ℝ) :
    realMonomialEval (bridgeMultiset S) x =
      ∏ i : I, realMonomialEval (S i 2) x := by
  exact realMonomialEval_sum Finset.univ (fun i : I => S i 2) x

/-- The bound for one linear form used in the cell error. -/
noncomputable def dirWeight {d : ℕ} (u : Fin d → ℝ) : ℝ :=
  ∑ i, ‖u i‖

@[simp] theorem dirWeight_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ dirWeight u :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- One linear form has the usual finite-dimensional supremum-norm bound. -/
theorem abs_realLinear_le {d : ℕ} (u x : Fin d → ℝ) :
    |realLinear u x| ≤ dirWeight u * ‖x‖ := by
  exact abs_sum_mul_le u x

/-- The real bridge evaluation is polynomial, hence continuous. -/
theorem continuous_realMonomialEval {d : ℕ} (m : Multiset (Fin d → ℝ)) :
    Continuous (realMonomialEval m) := by
  unfold realMonomialEval multisetEval
  apply continuous_multiset_prod
  intro u _hu
  exact continuous_finsetSum _ fun i _ =>
    (continuous_apply i).mul continuous_const

/-- Exact homogeneity at the arbitrary third-factor degree. -/
theorem realMonomialEval_smul {d : ℕ} (m : Multiset (Fin d → ℝ))
    (a : ℝ) (x : Fin d → ℝ) :
    realMonomialEval m (a • x) = a ^ m.card * realMonomialEval m x := by
  apply multisetEval_smul
  intro u b z
  simp only [realLinear, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [Finset.mul_sum]

end PercLib.CriticalLRP.I529

#print axioms PercLib.CriticalLRP.I529.continuous_realMonomialEval
#print axioms PercLib.CriticalLRP.I529.realMonomialEval_smul
#print axioms PercLib.CriticalLRP.I529.card_bridgeMultiset
#print axioms PercLib.CriticalLRP.I529.realMonomialEval_bridgeMultiset
#print axioms PercLib.CriticalLRP.I529.multisetEval_bridgeMultiset
