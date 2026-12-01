/-
Accepted and independently rebuilt from Ultramath `smx44ymlk`, member `m2`.
Production review base `3f3e874e3472916176a5c529be720444139090b5`;
reviewed scratch source `.ultramath/smx44ymlk/m2/Main.lean`.

Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Route influences and Cauchy--Schwarz for Gladkov, Percolation Inequalities and
Decision Trees, arXiv:2408.08457v2, displays (8)--(10) and Section 6.2.
The concrete finite DFS is the one in `Correlation/Gladkov/FiniteDFS`.
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.Main
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt

/-!
# Finite route influences

This file proves the measure decomposition and weighted Cauchy--Schwarz step for the
actual terminating DFS on an arbitrary finite simple host.  It does not prove the
per-route continuation/HK bounds or their vdBK upper bounds, and hence does not
assert Gladkov's Theorem 6.2.
-/

set_option autoImplicit false

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Percolation.Bond
open scoped ENNReal NNReal BigOperators

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finite collection of first-target routes is the event that DFS reaches a
target.  This is the exact native set identity underlying displays (8)--(9). -/
theorem biUnion_routeAt (G : SimpleGraph V) (root : V) (targets : Finset V) :
    (⋃ t ∈ targets, routeAt G root targets t) = routeTargets G root targets := by
  ext ω
  simp [routeAt, routeTargets]

/-- Exact total-probability decomposition over all actual first-target DFS routes.
The intersection with `connTargets` makes the statement valid for an arbitrary
event `B`; no monotonicity or connection structure of `B` is needed. -/
theorem measure_inter_connTargets_eq_sum_routeAt
    (G : SimpleGraph V) (root : V) (targets : Finset V) (B : Set (Config V))
    (q : Sym2 V → unitInterval) (hq : ∀ e, e ∉ G.edgeSet → q e = 0) :
    law q (B ∩ connTargets root targets) =
      ∑ t ∈ targets, law q (routeAt G root targets t ∩ B) := by
  have hdisj : Set.PairwiseDisjoint (↑targets : Set V)
      (fun t => routeAt G root targets t ∩ B) := by
    intro t ht u hu htu
    exact (disjoint_routeAt G root targets htu).mono
      Set.inter_subset_left Set.inter_subset_left
  calc
    law q (B ∩ connTargets root targets) =
        law q (B ∩ routeTargets G root targets) := by
      apply measure_congr
      filter_upwards [routeTargets_ae G root targets q hq] with ω hω
      apply propext
      change (ω ∈ B ∧ ω ∈ connTargets root targets) ↔
        (ω ∈ B ∧ ω ∈ routeTargets G root targets)
      rw [hω]
    _ = law q (B ∩ ⋃ t ∈ targets, routeAt G root targets t) := by
      rw [biUnion_routeAt]
    _ = law q (⋃ t ∈ targets, (routeAt G root targets t ∩ B)) := by
      congr 1
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_iUnion]
      constructor
      · rintro ⟨hB, t, ht, hroute⟩
        exact ⟨t, ht, hroute, hB⟩
      · rintro ⟨t, ht, hroute, hB⟩
        exact ⟨hB, t, ht, hroute⟩
    _ = ∑ t ∈ targets, law q (routeAt G root targets t ∩ B) := by
      exact measure_biUnion_finset hdisj (fun _ _ => MeasurableSet.of_discrete)

/-- Weighted Cauchy--Schwarz in the division-free form used by Gladkov's
influence calculation.  Here `δ` is a route influence, `β` the mass of the finer
event on that route, and `j` bounds its conditional joint-continuation mass.
Zero influences require no separate hypothesis. -/
theorem sum_route_mass_sq_le {ι : Type*} (targets : Finset ι)
    (δ β j : ι → ℝ≥0) (hβ : ∀ t ∈ targets, β t ^ 2 ≤ δ t * j t) :
    (∑ t ∈ targets, β t) ^ 2 ≤
      (∑ t ∈ targets, δ t) * ∑ t ∈ targets, j t := by
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul targets
    (fun _ _ => bot_le) (fun _ _ => bot_le) hβ

/-- Direct square-root form of the route influence estimate. -/
theorem sum_route_mass_le_sqrt {ι : Type*} (targets : Finset ι)
    (δ β j : ι → ℝ≥0) (hβ : ∀ t ∈ targets, β t ^ 2 ≤ δ t * j t) :
    ∑ t ∈ targets, β t ≤
      NNReal.sqrt (∑ t ∈ targets, δ t) * NNReal.sqrt (∑ t ∈ targets, j t) := by
  rw [← NNReal.sqrt_mul]
  exact NNReal.le_sqrt_iff_sq_le.2 (sum_route_mass_sq_le targets δ β j hβ)

/-- Native-law route influence estimate on every finite target set.  The hypothesis
`hroute` is precisely the remaining per-route continuation/HK interface: no vdBK
bound, and no comparison of the left-hand side with a two- or three-point event, is
assumed. -/
theorem measure_inter_connTargets_sq_le_route_joint
    (G : SimpleGraph V) (root : V) (targets : Finset V) (B : Set (Config V))
    (q : Sym2 V → unitInterval) (hq : ∀ e, e ∉ G.edgeSet → q e = 0)
    (j : V → ℝ≥0)
    (hroute : ∀ t ∈ targets,
      law q (routeAt G root targets t ∩ B) ^ 2 ≤
        law q (routeAt G root targets t) * (j t : ℝ≥0∞)) :
    law q (B ∩ connTargets root targets) ^ 2 ≤
      law q (connTargets root targets) * ∑ t ∈ targets, (j t : ℝ≥0∞) := by
  have hrouteNN : ∀ t ∈ targets,
      (law q (routeAt G root targets t ∩ B)).toNNReal ^ 2 ≤
        (law q (routeAt G root targets t)).toNNReal * j t := by
    intro t ht
    have htop : law q (routeAt G root targets t) * (j t : ℝ≥0∞) ≠ ∞ :=
      ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.coe_ne_top
    have h := ENNReal.toNNReal_mono htop (hroute t ht)
    simpa only [ENNReal.toNNReal_pow, ENNReal.toNNReal_mul,
      ENNReal.toNNReal_coe] using h
  have hcs := sum_route_mass_sq_le targets
    (fun t => (law q (routeAt G root targets t)).toNNReal)
    (fun t => (law q (routeAt G root targets t ∩ B)).toNNReal) j hrouteNN
  have hsplitB := measure_inter_connTargets_eq_sum_routeAt
    G root targets B q hq
  have hsplitA := measure_inter_connTargets_eq_sum_routeAt
    G root targets Set.univ q hq
  simp only [Set.univ_inter, Set.inter_univ] at hsplitA
  have hsumB : (∑ t ∈ targets,
      (law q (routeAt G root targets t ∩ B)).toNNReal) =
      (law q (B ∩ connTargets root targets)).toNNReal := by
    calc
      _ = (∑ t ∈ targets, law q (routeAt G root targets t ∩ B)).toNNReal :=
        (ENNReal.toNNReal_sum (fun _ _ => measure_ne_top _ _)).symm
      _ = _ := congrArg ENNReal.toNNReal hsplitB.symm
  have hsumA : (∑ t ∈ targets,
      (law q (routeAt G root targets t)).toNNReal) =
      (law q (connTargets root targets)).toNNReal := by
    calc
      _ = (∑ t ∈ targets, law q (routeAt G root targets t)).toNNReal :=
        (ENNReal.toNNReal_sum (fun _ _ => measure_ne_top _ _)).symm
      _ = _ := congrArg ENNReal.toNNReal hsplitA.symm
  rw [hsumB, hsumA] at hcs
  have hBtop : law q (B ∩ connTargets root targets) ≠ ∞ := measure_ne_top _ _
  have hAtop : law q (connTargets root targets) ≠ ∞ := measure_ne_top _ _
  have hcoe := ENNReal.coe_le_coe.2 hcs
  simpa only [ENNReal.coe_pow, ENNReal.coe_mul, ENNReal.ofNNReal_finsetSum,
    ENNReal.coe_toNNReal hBtop, ENNReal.coe_toNNReal hAtop] using hcoe

/-- The two concrete Gladkov routes from Section 6.2.  This is the exact
square-root influence/Cauchy--Schwarz interface in squared form.  The quantities
`jb` and `jc` remain general: the off-path second-copy construction and the
finite-tree vdBK bounds that would estimate them are not hypotheses here. -/
theorem threePoint_sq_le_two_route_joint
    (G : SimpleGraph V) (root b c : V)
    (q : Sym2 V → unitInterval) (hq : ∀ e, e ∉ G.edgeSet → q e = 0)
    (hbc : b ≠ c) (jb jc : ℝ≥0)
    (hb : law q (routeAt G root {b, c} b ∩ (conn root b ∩ conn root c)) ^ 2 ≤
      law q (routeAt G root {b, c} b) * (jb : ℝ≥0∞))
    (hc : law q (routeAt G root {b, c} c ∩ (conn root b ∩ conn root c)) ^ 2 ≤
      law q (routeAt G root {b, c} c) * (jc : ℝ≥0∞)) :
    law q (conn root b ∩ conn root c) ^ 2 ≤
      law q (conn root b ∪ conn root c) * ((jb : ℝ≥0∞) + (jc : ℝ≥0∞)) := by
  let B : Set (Config V) := conn root b ∩ conn root c
  let j : V → ℝ≥0 := fun t => if t = b then jb else jc
  have hsub : B ⊆ connTargets root {b, c} := by
    intro ω hω
    exact ⟨b, by simp, hω.1⟩
  have hroute : ∀ t ∈ ({b, c} : Finset V),
      law q (routeAt G root {b, c} t ∩ B) ^ 2 ≤
        law q (routeAt G root {b, c} t) * (j t : ℝ≥0∞) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · simpa [B, j] using hb
    · simpa [B, j, hbc, Ne.symm hbc] using hc
  have h := measure_inter_connTargets_sq_le_route_joint
    G root {b, c} B q hq j hroute
  rw [Set.inter_eq_left.2 hsub, two_connTargets] at h
  simpa [B, j, hbc, Ne.symm hbc] using h

omit [Fintype V] [DecidableEq V] in
/-- An unconditional unit-bound witness for the per-route interface.  It is not
intended as a useful Gladkov estimate; it verifies non-vacuity of the interface. -/
theorem route_inter_sq_le_route_mul_one (q : Sym2 V → unitInterval)
    (R B : Set (Config V)) :
    law q (R ∩ B) ^ 2 ≤ law q R * (1 : ℝ≥0∞) := by
  have hsub : law q (R ∩ B) ≤ law q R := measure_mono Set.inter_subset_left
  have hone : law q (R ∩ B) ≤ 1 := by
    calc
      law q (R ∩ B) ≤ law q Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  calc
    law q (R ∩ B) ^ 2 = law q (R ∩ B) * law q (R ∩ B) := pow_two _
    _ ≤ law q R * 1 := mul_le_mul hsub hone bot_le bot_le

/-- Native non-vacuity: on any supported finite host, both route hypotheses hold
simultaneously with unit joint-continuation bounds. -/
example (G : SimpleGraph V) (root b c : V)
    (q : Sym2 V → unitInterval) (hq : ∀ e, e ∉ G.edgeSet → q e = 0)
    (hbc : b ≠ c) :
    law q (conn root b ∩ conn root c) ^ 2 ≤
      law q (conn root b ∪ conn root c) * (2 : ℝ≥0∞) := by
  have h := threePoint_sq_le_two_route_joint G root b c q hq hbc 1 1
    (route_inter_sq_le_route_mul_one q _ _)
    (route_inter_sq_le_route_mul_one q _ _)
  norm_num at h ⊢
  exact h

/-- A positive two-cell equality case: the weighted estimate is non-vacuous and
can be sharp. -/
example :
    ((1 : ℝ≥0) / 4 + 1 / 4) ^ 2 ≤
      ((1 : ℝ≥0) / 2 + 1 / 2) * (1 / 8 + 1 / 8) := by
  have hβ : ∀ t ∈ ({false, true} : Finset Bool),
      ((1 : ℝ≥0) / 4) ^ 2 ≤ (1 / 2) * (1 / 8) := by
    intro t ht
    norm_num
  have h := sum_route_mass_sq_le ({false, true} : Finset Bool)
    (fun _ => 1 / 2) (fun _ => 1 / 4) (fun _ => 1 / 8) hβ
  convert h using 1 <;> norm_num

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

set_option linter.hashCommand false

#print axioms
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.biUnion_routeAt
#print axioms
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.measure_inter_connTargets_eq_sum_routeAt
#print axioms
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.sum_route_mass_sq_le
#print axioms
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.sum_route_mass_le_sqrt
#print axioms
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.measure_inter_connTargets_sq_le_route_joint
#print axioms
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.threePoint_sq_le_two_route_joint
#print axioms
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.route_inter_sq_le_route_mul_one
