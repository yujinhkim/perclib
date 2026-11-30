/-
Coordinator development on production revision fb2a075f08764b93605e145ad140733a2750a850.
-/
module
public import PercLib.CriticalLRP.Analysis.DecisionTree.Revealment.BudgetFibre

/-! # Finite-horizon and summability-aware all-time next-query budgets
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

namespace LRP.ClusterReplay.AdaptiveSequence.StreamKL

open MeasureTheory Set
open LRP.Tree LRP.Window
open scoped ENNReal NNReal
open LRP.ClusterReplay.RevealmentCharge

variable {V : Type*} [Countable V]

/-- **All-time aggregation**, under the summability hypothesis that the real weight series
converges.  Without that hypothesis the statement is false: `tsum` of a non-summable real family is
`0`, while the `ℝ≥0∞` side may be `⊤` (see `Obstruction.lean`). -/
theorem ofReal_tsum_nextWeight (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) (g : Sym2 V → ℝ) (hg : ∀ e, 0 ≤ g e)
    (hsum : Summable fun n : ℕ => ∑ y : Fin n → Option Bool,
      pMass T J hJ β n y * nextWeight T g y) :
    ENNReal.ofReal (∑' n : ℕ, ∑ y : Fin n → Option Bool,
        pMass T J hJ β n y * nextWeight T g y) =
      ∑' e : Sym2 V, ENNReal.ofReal (g e) *
        ∑' n : ℕ, PercLib.CriticalLRP.longRangeMeasure J hJ β (stepEvent T n e) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (f := fun n : ℕ => ∑ y : Fin n → Option Bool,
    pMass T J hJ β n y * nextWeight T g y)
    (fun n => Finset.sum_nonneg fun y _ =>
      mul_nonneg ENNReal.toReal_nonneg (nextWeight_nonneg T g hg y)) hsum]
  calc
    ∑' n : ℕ, ENNReal.ofReal (∑ y : Fin n → Option Bool,
          pMass T J hJ β n y * nextWeight T g y)
        = ∑' n : ℕ, ∑' e : Sym2 V, ENNReal.ofReal (g e) *
            PercLib.CriticalLRP.longRangeMeasure J hJ β (stepEvent T n e) :=
          tsum_congr fun n => ofReal_sum_nextWeight T J hJ β g hg n
    _ = ∑' e : Sym2 V, ∑' n : ℕ, ENNReal.ofReal (g e) *
            PercLib.CriticalLRP.longRangeMeasure J hJ β (stepEvent T n e) :=
          ENNReal.tsum_comm
    _ = ∑' e : Sym2 V, ENNReal.ofReal (g e) *
            ∑' n : ℕ, PercLib.CriticalLRP.longRangeMeasure J hJ β (stepEvent T n e) :=
          tsum_congr fun e => ENNReal.tsum_mul_left

/-- **Finite-horizon aggregation.** Summing the per-depth bridge over the first `N` steps turns the
adaptive finite-word budget of next-query weights into the measured per-edge step budget. -/
theorem ofReal_sum_range_nextWeight (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) (g : Sym2 V → ℝ) (hg : ∀ e, 0 ≤ g e) (N : ℕ) :
    ENNReal.ofReal (∑ n ∈ Finset.range N,
        ∑ y : Fin n → Option Bool, pMass T J hJ β n y * nextWeight T g y) =
      ∑' e : Sym2 V, ENNReal.ofReal (g e) *
        ∑ n ∈ Finset.range N,
          PercLib.CriticalLRP.longRangeMeasure J hJ β (stepEvent T n e) := by
  rw [ENNReal.ofReal_sum_of_nonneg]
  · have hstep : ∀ n : ℕ, ENNReal.ofReal (∑ y : Fin n → Option Bool,
          pMass T J hJ β n y * nextWeight T g y) =
        ∑' e : Sym2 V, ENNReal.ofReal (g e) *
          PercLib.CriticalLRP.longRangeMeasure J hJ β (stepEvent T n e) :=
      fun n => ofReal_sum_nextWeight T J hJ β g hg n
    calc
      ∑ n ∈ Finset.range N, ENNReal.ofReal (∑ y : Fin n → Option Bool,
            pMass T J hJ β n y * nextWeight T g y)
          = ∑ n ∈ Finset.range N, ∑' e : Sym2 V, ENNReal.ofReal (g e) *
              PercLib.CriticalLRP.longRangeMeasure J hJ β (stepEvent T n e) :=
            Finset.sum_congr rfl fun n _ => hstep n
      _ = ∑' e : Sym2 V, ∑ n ∈ Finset.range N, ENNReal.ofReal (g e) *
              PercLib.CriticalLRP.longRangeMeasure J hJ β (stepEvent T n e) :=
            (Summable.tsum_finsetSum (L := SummationFilter.unconditional _)
              (s := Finset.range N)
              (f := fun (n : ℕ) (e : Sym2 V) => ENNReal.ofReal (g e) *
                PercLib.CriticalLRP.longRangeMeasure J hJ β (stepEvent T n e))
              (fun i _ => ENNReal.summable)).symm
      _ = ∑' e : Sym2 V, ENNReal.ofReal (g e) *
            ∑ n ∈ Finset.range N,
              PercLib.CriticalLRP.longRangeMeasure J hJ β (stepEvent T n e) :=
            tsum_congr fun e => (Finset.mul_sum _ _ _).symm
  · intro n _
    exact Finset.sum_nonneg fun y _ =>
      mul_nonneg ENNReal.toReal_nonneg (nextWeight_nonneg T g hg y)

#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_tsum_nextWeight
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_sum_range_nextWeight

end LRP.ClusterReplay.AdaptiveSequence.StreamKL
