/-
Integration source:
smx9ymoo4 m5/src/I529M5/Restoration.lean.
Production base 02feb438; remaining named source inputs stay explicit.
-/

/-
Source: `attachments/i-want-you-to-ljpx/tom1.pdf`, pp. 84--85,
Lemmas I.5.28--I.5.29; `paper-tex.txt`, lines 2536--2549 and 2565--2577.

This file supplies the exact untruncated finite-cluster restoration identity
used before the asymptotic two-cluster/Riemann approximation.  It does not
assert any HD+ bound or the leading I.5.29 identity.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I528.SourceAssembly.Real

/-! # Exact untruncated finite-cluster restoration -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

@[expose] public section

open scoped BigOperators
open Finset

namespace PercLib.CriticalLRP.I528

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I527

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Countable V] {n : ℕ}

/-- The honest signed ordered product depends on the configuration only
through the root's cluster. -/
theorem clusterProductReal_dep (q : Fin n → V → ℝ) (o : V) :
    ∀ ω η : Config V, cluster ω o = cluster η o →
      clusterProductReal q o ω = clusterProductReal q o η := by
  intro ω η h
  unfold clusterProductReal
  congr 1
  funext x
  rw [h]

/-- On a closed non-loop edge, if the old and restored components are finite,
the flip difference of the genuine signed untruncated ordered cluster product
is exactly the complete trinomial restored increment.  The old-cluster
attachment and far-endpoint exclusion are hypotheses, not inferred from a
pair-separation condition; both finite components and their arbitrary signed
multiplicities are retained. -/
theorem flipDiff_clusterProductReal_eq_restoredIncrementReal_of_closed_finite
    {d : ℕ} [AddCommGroup V]
    (ell : (Fin d → ℝ) → V → ℝ)
    (hadd : ∀ u a b, ell u (a + b) = ell u a + ell u b)
    (P : Fin n → SourceMonomial d) (o : V) (x y : V)
    {ω : Config V} (hxy : x ≠ y) (he : s(x, y) ∉ ω)
    (hx : x ∈ cluster ω o) (hy : y ∉ cluster ω o)
    (hKo : (cluster ω o).Finite) (hKy : (cluster ω y).Finite) :
    flipDiff (clusterProductReal (fun i => orderedEval ell (P i)) o) s(x, y) ω =
      restoredIncrementReal ell P o x y ω := by
  classical
  have hopen : (cluster (ω ∪ {s(x, y)}) o).Finite := by
    rw [cluster_union_pair_eq hxy hx]
    exact hKo.union hKy
  have hsets : hopen.toFinset = hKo.toFinset ∪ hKy.toFinset := by
    ext z
    simp only [Set.Finite.mem_toFinset, Finset.mem_union,
      cluster_union_pair_eq hxy hx, Set.mem_union]
  have hdisj : Disjoint hKo.toFinset hKy.toFinset := by
    rw [Finset.disjoint_left]
    intro z hzo hzy
    exact Set.disjoint_left.mp (disjoint_cluster_of_notMem hy)
      (hKo.mem_toFinset.mp hzo) (hKy.mem_toFinset.mp hzy)
  unfold flipDiff
  rw [forceOn_singleton_self_eq_union he, forceOn_singleton_empty_eq_of_notMem he]
  rw [clusterProductReal_eq_finiteWeightSum_of_finite _ _ hopen,
    clusterProductReal_eq_finiteWeightSum_of_finite _ _ hKo]
  simp only [restoredIncrementReal, hx, hy, hKo, hKy, ite_true, ite_false]
  rw [hsets]
  exact finiteWeightSum_union_sub_orderedEval ell hadd _ _ hdisj P x y

/-- Complete closed-edge restoration of the genuine untruncated ordered
product.  The three finiteness hypotheses cover the old root component and
whichever endpoint component is restored in either orientation.  In
particular, no global all-clusters-finite assumption is needed. -/
theorem flipDiff_clusterProductReal_eq_two_orientedRestoredIncrementReal_of_closed_finite
    {d : ℕ} [AddCommGroup V]
    (ell : (Fin d → ℝ) → V → ℝ)
    (hadd : ∀ u a b, ell u (a + b) = ell u a + ell u b)
    (P : Fin n → SourceMonomial d) (o : V) (x y : V)
    {ω : Config V} (hxy : x ≠ y) (he : s(x, y) ∉ ω)
    (hKo : (cluster ω o).Finite) (hKx : (cluster ω x).Finite)
    (hKy : (cluster ω y).Finite) :
    flipDiff (clusterProductReal (fun i => orderedEval ell (P i)) o) s(x, y) ω =
      restoredIncrementReal ell P o x y ω +
        restoredIncrementReal ell P o y x ω := by
  classical
  by_cases hx : x ∈ cluster ω o <;> by_cases hy : y ∈ cluster ω o
  · simp only [restoredIncrementReal, hx, hy, ite_true]
    unfold flipDiff
    rw [forceOn_singleton_self_eq_union he, forceOn_singleton_empty_eq_of_notMem he]
    have hval := clusterProductReal_dep (fun i => orderedEval ell (P i)) o
      (ω ∪ {s(x, y)}) ω (cluster_union_pair_eq_of_mem_cluster hxy hx hy)
    rw [hval]
    ring
  · have hmain :=
      flipDiff_clusterProductReal_eq_restoredIncrementReal_of_closed_finite
        ell hadd P o x y hxy he hx hy hKo hKy
    simpa only [restoredIncrementReal, hx, hy, ite_true, ite_false, add_zero] using hmain
  · have hmain :=
      flipDiff_clusterProductReal_eq_restoredIncrementReal_of_closed_finite
        ell hadd P o y x hxy.symm (by simpa [Sym2.eq_swap] using he) hy hx hKo hKx
    simpa only [Sym2.eq_swap, restoredIncrementReal, hx, hy, ite_true, ite_false,
      zero_add] using hmain
  · simp only [restoredIncrementReal, hx, hy, ite_false, add_zero]
    exact flipDiff_eq_zero (clusterProductReal_dep (fun i => orderedEval ell (P i)) o)
      (notMem_touchSet_pair hx hy)

/-- Forced-off form for an arbitrary original configuration.  This is the
untruncated counterpart of the integrated truncated monomial pivot and keeps
all three needed finite-component hypotheses visible at the interface. -/
theorem flipDiff_clusterProductReal_eq_two_orientedRestoredIncrementReal_of_finite
    {d : ℕ} [AddCommGroup V]
    (ell : (Fin d → ℝ) → V → ℝ)
    (hadd : ∀ u a b, ell u (a + b) = ell u a + ell u b)
    (P : Fin n → SourceMonomial d) (o : V) (x y : V)
    {ω : Config V} (hxy : x ≠ y)
    (hKo : (cluster (forceOn {s(x, y)} ∅ ω) o).Finite)
    (hKx : (cluster (forceOn {s(x, y)} ∅ ω) x).Finite)
    (hKy : (cluster (forceOn {s(x, y)} ∅ ω) y).Finite) :
    flipDiff (clusterProductReal (fun i => orderedEval ell (P i)) o) s(x, y) ω =
      restoredIncrementReal ell P o x y (forceOn {s(x, y)} ∅ ω) +
        restoredIncrementReal ell P o y x (forceOn {s(x, y)} ∅ ω) := by
  classical
  let ξ : Config V := forceOn {s(x, y)} ∅ ω
  have he : s(x, y) ∉ ξ := by simp [ξ, forceOn]
  have hflip : flipDiff (clusterProductReal (fun i => orderedEval ell (P i)) o)
      s(x, y) ω = flipDiff (clusterProductReal (fun i => orderedEval ell (P i)) o)
        s(x, y) ξ := by
    simp only [flipDiff, ξ, forceOn_singleton_self_forceOn_empty,
      forceOn_singleton_empty_idem]
  change _ = restoredIncrementReal ell P o x y ξ +
    restoredIncrementReal ell P o y x ξ
  rw [hflip]
  exact
    flipDiff_clusterProductReal_eq_two_orientedRestoredIncrementReal_of_closed_finite
      ell hadd P o x y hxy he hKo hKx hKy

end PercLib.CriticalLRP.I528

#print axioms PercLib.CriticalLRP.I528.clusterProductReal_dep
#print axioms
  PercLib.CriticalLRP.I528.flipDiff_clusterProductReal_eq_restoredIncrementReal_of_closed_finite
#print axioms
  PercLib.CriticalLRP.I528.flipDiff_clusterProductReal_eq_two_orientedRestoredIncrementReal_of_closed_finite
#print axioms
  PercLib.CriticalLRP.I528.flipDiff_clusterProductReal_eq_two_orientedRestoredIncrementReal_of_finite
