module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I528.FinitePartition

/-! # Actual arbitrary-source specializations of the I.5.28 algebra -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false

@[expose] public section

open scoped BigOperators
open Finset

namespace PercLib.CriticalLRP.I528

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I527
open PercLib.CriticalLRP.I59
open PercLib.CriticalLRP.Orchestration

variable (M : SourceModelData)

/-- The restored-point expansion for the existing source `P.eval`, at an
arbitrary normalized source model. -/
theorem sourceMonomial_eval_displacement (P : SourceMonomial M.d)
    (z x y : M.V) :
    P.eval z =
      ∑ S ∈ splittingSet P, (multiplicity P S : ℝ) *
        splitDisplacementEval (fun u x => latticeDot x u) S x (z - y) (y - x) := by
  change orderedEval (fun u x => latticeDot x u) P z = _
  exact orderedEval_displacement _ (fun u a b => latticeDot_add a b u) P z x y

/-- **Actual arbitrary-source finite-configuration identity.** `A` and `B` are
any disjoint finite vertex sets (in the application, the old and restored
clusters). No cutoff-law splitting, finite-volume law, moment finiteness, or
attained-radius derivative assumption occurs here. -/
theorem finiteWeightSum_union_sub_sourceMonomial {n : ℕ}
    (A B : Finset M.V) (hAB : Disjoint A B)
    (P : Fin n → SourceMonomial M.d) (x y : M.V) :
    finiteWeightSum (fun i => (P i).eval) (A ∪ B) -
        finiteWeightSum (fun i => (P i).eval) A =
      restoredIncrement (fun u x => latticeDot x u) A B P x y := by
  change finiteWeightSum (fun i => orderedEval (fun u x => latticeDot x u) (P i))
      (A ∪ B) -
    finiteWeightSum (fun i => orderedEval (fun u x => latticeDot x u) (P i)) A = _
  exact finiteWeightSum_union_sub_orderedEval _
    (fun u a b => latticeDot_add a b u) A B hAB P x y

/-- The left side is also the literal finite ordered `n`-tuple sum. -/
theorem finiteWeightSum_sourceMonomial_eq_sum_pi {n : ℕ}
    (A : Finset M.V) (P : Fin n → SourceMonomial M.d) :
    finiteWeightSum (fun i => (P i).eval) A =
      ∑ z ∈ Fintype.piFinset (fun _ : Fin n => A), ∏ i, (P i).eval (z i) :=
  finiteWeightSum_eq_sum_pi _ A

end PercLib.CriticalLRP.I528

