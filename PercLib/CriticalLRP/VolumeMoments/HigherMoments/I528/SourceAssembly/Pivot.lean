/-
Integrated from `.ultramath/smx9u3mr3/m4/src/I528M4/Pivot.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Imported from the reviewed smx9u3mr3 packet; remaining source inputs stay explicit.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I528.SourceAssembly.Truncated
public import PercLib.CriticalLRP.RussoInf.Merge

/-! # Oriented restored-cluster pivots on infinite configurations -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open scoped BigOperators
open Finset

namespace PercLib.CriticalLRP.I528

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I527

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Countable V] {n : ℕ}

/-- The product form of the truncated weight is exactly the common finite-set
ordered product used by the I.5.28 partition algebra. -/
theorem clusterWeightTrunc_eq_finiteWeightSum (q : Fin n → V → ℝ) (o : V)
    (A : Finset V) (ω : Config V) :
    clusterWeightTrunc q o A ω = finiteWeightSum q (truncatedCluster o A ω) := by
  unfold clusterWeightTrunc finiteWeightSum truncatedCluster
  apply Finset.prod_congr rfl
  intro i _
  exact sMomentTrunc_eq_sum_filter (q i) o A ω

/-- Distinct old and restored components remain disjoint after a common finite
spatial truncation. -/
theorem disjoint_truncatedCluster {o y : V} (A : Finset V) {ω : Config V}
    (hy : y ∉ cluster ω o) :
    Disjoint (truncatedCluster o A ω) (truncatedCluster y A ω) := by
  rw [Finset.disjoint_left]
  intro z hzo hzy
  exact Set.disjoint_left.mp (disjoint_cluster_of_notMem hy)
    (Finset.mem_filter.mp hzo).2 (Finset.mem_filter.mp hzy).2

/-- On the genuine off-region, opening one oriented edge produces the full
trinomial restored increment.  Both clusters may be infinite; only their
common finite spatial truncations enter. -/
theorem flipDiff_clusterWeightTrunc_eq_restoredIncrement_of_closed
    {d : ℕ} [AddCommGroup V]
    (ell : (Fin d → ℝ) → V → ℝ)
    (hadd : ∀ u a b, ell u (a + b) = ell u a + ell u b)
    (P : Fin n → SourceMonomial d) (o : V) (A : Finset V) (x y : V)
    {ω : Config V} (hxy : x ≠ y) (he : s(x, y) ∉ ω)
    (hx : x ∈ cluster ω o) (hy : y ∉ cluster ω o) :
    flipDiff (clusterWeightTrunc (fun i => orderedEval ell (P i)) o A) s(x, y) ω =
      restoredIncrement ell (truncatedCluster o A ω) (truncatedCluster y A ω) P x y := by
  unfold flipDiff
  rw [forceOn_singleton_self_eq_union he, forceOn_singleton_empty_eq_of_notMem he]
  simp only [clusterWeightTrunc_eq_finiteWeightSum]
  have htrunc : truncatedCluster o A ω ∪ truncatedCluster y A ω =
      truncatedCluster o A (ω ∪ {s(x, y)}) := by
    ext z
    simp only [truncatedCluster, Finset.mem_union, Finset.mem_filter]
    rw [cluster_union_pair_eq hxy hx]
    simp only [Set.mem_union]
    tauto
  rw [← htrunc]
  exact finiteWeightSum_union_sub_orderedEval ell hadd _ _
    (disjoint_truncatedCluster A hy) P x y

/-- The symmetric oriented restored increment at a closed edge. -/
theorem flipDiff_clusterWeightTrunc_eq_restoredIncrement_symm_of_closed
    {d : ℕ} [AddCommGroup V]
    (ell : (Fin d → ℝ) → V → ℝ)
    (hadd : ∀ u a b, ell u (a + b) = ell u a + ell u b)
    (P : Fin n → SourceMonomial d) (o : V) (A : Finset V) (x y : V)
    {ω : Config V} (hxy : x ≠ y) (he : s(x, y) ∉ ω)
    (hy : y ∈ cluster ω o) (hx : x ∉ cluster ω o) :
    flipDiff (clusterWeightTrunc (fun i => orderedEval ell (P i)) o A) s(x, y) ω =
      restoredIncrement ell (truncatedCluster o A ω) (truncatedCluster x A ω) P y x := by
  have h := flipDiff_clusterWeightTrunc_eq_restoredIncrement_of_closed
    ell hadd P o A y x (ω := ω) hxy.symm (by simpa [Sym2.eq_swap] using he) hy hx
  simpa [Sym2.eq_swap] using h

/-- If both endpoints already lie in the old cluster, adding their closed edge
leaves every truncated ordered weight unchanged. -/
theorem flipDiff_clusterWeightTrunc_eq_zero_of_mem_both_of_closed
    (q : Fin n → V → ℝ) (o : V) (A : Finset V) (x y : V)
    {ω : Config V} (hxy : x ≠ y) (he : s(x, y) ∉ ω)
    (hx : x ∈ cluster ω o) (hy : y ∈ cluster ω o) :
    flipDiff (clusterWeightTrunc q o A) s(x, y) ω = 0 := by
  unfold flipDiff
  rw [forceOn_singleton_self_eq_union he, forceOn_singleton_empty_eq_of_notMem he]
  have hval := clusterWeightTrunc_dep q o A (ω ∪ {s(x, y)}) ω
    (cluster_union_pair_eq_of_mem_cluster hxy hx hy)
  rw [hval, sub_self]

/-- A closed edge neither of whose endpoints touches the old cluster has zero
pivot for every ordered weight. -/
theorem flipDiff_clusterWeightTrunc_eq_zero_of_notMem_both_of_closed
    (q : Fin n → V → ℝ) (o : V) (A : Finset V) (x y : V)
    {ω : Config V} (hx : x ∉ cluster ω o) (hy : y ∉ cluster ω o) :
    flipDiff (clusterWeightTrunc q o A) s(x, y) ω = 0 :=
  flipDiff_eq_zero (clusterWeightTrunc_dep q o A) (notMem_touchSet_pair hx hy)

/-- **Complete oriented infinite-configuration monomial pivot.**  All indicators
are evaluated in the forced-off configuration.  Opening a non-loop bond gives
precisely the two oriented restored contributions, each carrying its own
exclusion indicator and the complete `N(S)` trinomial expansion. -/
theorem flipDiff_clusterWeightTrunc_eq_orientedRestoredIncrement
    {d : ℕ} [AddCommGroup V]
    (ell : (Fin d → ℝ) → V → ℝ)
    (hadd : ∀ u a b, ell u (a + b) = ell u a + ell u b)
    (P : Fin n → SourceMonomial d) (o : V) (A : Finset V) (x y : V)
    {ω : Config V} (hxy : x ≠ y) :
    flipDiff (clusterWeightTrunc (fun i => orderedEval ell (P i)) o A) s(x, y) ω =
      orientedRestoredIncrement ell P o A x y (forceOn {s(x, y)} ∅ ω) +
        orientedRestoredIncrement ell P o A y x (forceOn {s(x, y)} ∅ ω) := by
  let ξ : Config V := forceOn {s(x, y)} ∅ ω
  have he : s(x, y) ∉ ξ := by simp [ξ, forceOn]
  have hflip : flipDiff (clusterWeightTrunc (fun i => orderedEval ell (P i)) o A)
      s(x, y) ω = flipDiff (clusterWeightTrunc (fun i => orderedEval ell (P i)) o A)
      s(x, y) ξ := by
    simp only [flipDiff, ξ, forceOn_singleton_self_forceOn_empty,
      forceOn_singleton_empty_idem]
  change _ = orientedRestoredIncrement ell P o A x y ξ +
    orientedRestoredIncrement ell P o A y x ξ
  rw [hflip]
  by_cases hx : x ∈ cluster ξ o <;> by_cases hy : y ∈ cluster ξ o
  · simp only [orientedRestoredIncrement, hx, hy, ite_true]
    rw [flipDiff_clusterWeightTrunc_eq_zero_of_mem_both_of_closed _ _ _ _ _ hxy he hx hy]
    ring
  · simp only [orientedRestoredIncrement, hx, hy, ite_true, ite_false]
    rw [flipDiff_clusterWeightTrunc_eq_restoredIncrement_of_closed
      ell hadd P o A x y hxy he hx hy]
    ring
  · simp only [orientedRestoredIncrement, hx, hy, ite_true, ite_false]
    rw [flipDiff_clusterWeightTrunc_eq_restoredIncrement_symm_of_closed
      ell hadd P o A x y hxy he hy hx]
    ring
  · simp only [orientedRestoredIncrement, hx, hy, ite_false]
    rw [flipDiff_clusterWeightTrunc_eq_zero_of_notMem_both_of_closed _ _ _ _ _ hx hy]
    ring

end PercLib.CriticalLRP.I528

#print axioms PercLib.CriticalLRP.I528.clusterWeightTrunc_eq_finiteWeightSum
#print axioms PercLib.CriticalLRP.I528.flipDiff_clusterWeightTrunc_eq_restoredIncrement_of_closed
#print axioms PercLib.CriticalLRP.I528.flipDiff_clusterWeightTrunc_eq_orientedRestoredIncrement
