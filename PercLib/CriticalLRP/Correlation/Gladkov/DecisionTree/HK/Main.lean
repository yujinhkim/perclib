/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

The decision-tree Harris--Kleitman inequality for the nonconstant adaptive
`twoEdgeTree`, following arXiv:2408.08457v2, Theorem 3.2.
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.DecisionTree.HK.Basic

/-!
# Adaptive two-edge decision-tree HK

The open branch applies Harris/FKG to two fixed preimages; the closed
branch factors by two-copy independence.  Their sum gives the exact source
normalization `μ(A)μ(B)` for the nonconstant adaptive `twoEdgeTree`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open PercLib.Probability
open scoped ENNReal

namespace PercLib.GladkovAmalgam

open Classical in
/-- The adaptive two-edge tree reveals `{true}` exactly when the first copy
has its first edge open; otherwise its revealed set is empty. -/
theorem treeSet_twoEdgeTree_eq (ν : Set (Bool × Bool)) :
    treeSet twoEdgeTree ν = if (false, false) ∈ ν then {true} else ∅ := by
  classical
  by_cases h : (false, false) ∈ ν
  · rw [ite_eq_left h]
    ext i
    cases i <;>
      simp [treeSet, trace, Fintype.card_bool, runN, step, twoEdgeTree, bit, h]
  · rw [ite_eq_right h]
    ext i
    cases i <;>
      simp [treeSet, trace, Fintype.card_bool, runN, step, twoEdgeTree, bit, h]

/-- The amalgamation on the open branch is the fixed amalgamation over `true`. -/
theorem treeFirst_twoEdgeTree_of_mem {ν : Set (Bool × Bool)}
    (hν : (false, false) ∈ ν) :
    treeFirst twoEdgeTree ν = amalFirst ({true} : Set Bool) ν := by
  rw [treeFirst, treeSet_twoEdgeTree_eq ν, ite_eq_left hν]

/-- The amalgamation on the closed branch is the second copy. -/
theorem treeFirst_twoEdgeTree_of_not_mem {ν : Set (Bool × Bool)}
    (hν : (false, false) ∉ ν) :
    treeFirst twoEdgeTree ν = copy true ν := by
  rw [treeFirst, treeSet_twoEdgeTree_eq ν, ite_eq_right hν]
  ext i
  simp [amalFirst, copy]

/-- A copy preimage of an upper event is upper. -/
theorem isUpperSet_copy_preimage {ι : Type*} {A : Set (Set ι)}
    (hA : IsUpperSet A) (b : Bool) :
    IsUpperSet {ν : Set (ι × Bool) | copy b ν ∈ A} := by
  intro ν η hν hmem
  apply hA ?_ hmem
  intro i hi
  exact hν hi

/-- A fixed-amalgamation preimage of an upper event is upper. -/
theorem isUpperSet_amalFirst_preimage {ι : Type*} {A : Set (Set ι)}
    (hA : IsUpperSet A) (T : Set ι) :
    IsUpperSet {ν : Set (ι × Bool) | amalFirst T ν ∈ A} := by
  intro ν η hν hmem
  apply hA ?_ hmem
  intro i hi
  by_cases hiT : i ∈ T
  · have hi' : (i, false) ∈ ν := by simpa [amalFirst, hiT] using hi
    simpa [amalFirst, hiT] using hν hi'
  · have hi' : (i, true) ∈ ν := by simpa [amalFirst, hiT] using hi
    simpa [amalFirst, hiT] using hν hi'

/-- Exact open-branch event identity. -/
theorem treeJoint_twoEdge_open (A B : Set (Set Bool)) :
    TreeJointEvent twoEdgeTree A B ∩ {ν | (false, false) ∈ ν} =
      {ν | copy false ν ∈ A ∩ {ω | false ∈ ω}} ∩
        {ν | amalFirst ({true} : Set Bool) ν ∈ B} := by
  ext ν
  simp only [TreeJointEvent, Set.mem_inter_iff, Set.mem_ofPred_eq]
  by_cases hν : (false, false) ∈ ν
  · rw [treeFirst_twoEdgeTree_of_mem hν]
    simp [hν, copy]
  · simp [hν, copy]

/-- Exact closed-branch event identity. -/
theorem treeJoint_twoEdge_closed (A B : Set (Set Bool)) :
    TreeJointEvent twoEdgeTree A B ∩ {ν | (false, false) ∉ ν} =
      {ν | copy false ν ∈ A ∩ {ω | false ∉ ω} ∧ copy true ν ∈ B} := by
  ext ν
  simp only [TreeJointEvent, Set.mem_inter_iff, Set.mem_ofPred_eq]
  by_cases hν : (false, false) ∈ ν
  · simp [hν, copy]
  · rw [treeFirst_twoEdgeTree_of_not_mem hν]
    simp [hν, copy]

/-- On the closed branch the joint mass factors exactly. -/
theorem prodBernoulli_twoEdge_hk_closed (q : Bool → unitInterval)
    (A B : Set (Set Bool)) :
    prodBernoulli (twoProfile q)
        (TreeJointEvent twoEdgeTree A B ∩ {ν | (false, false) ∉ ν}) =
      prodBernoulli q (A ∩ {ω | false ∉ ω}) * prodBernoulli q B := by
  rw [treeJoint_twoEdge_closed]
  simpa [amalFirst, amalSecond, copy] using
    (amalgam_indep q (Set.univ : Set Bool)
      (A := A ∩ {ω | false ∉ ω}) (B := B)
      (MeasurableSet.of_discrete) (MeasurableSet.of_discrete))

/-- On the open branch Harris--Kleitman for the two upper events -- actual
`A` with the branching coordinate open, and `B` in the fixed amalgamation --
provides the required product lower bound. -/
theorem prodBernoulli_twoEdge_hk_open_ge (q : Bool → unitInterval)
    {A B : Set (Set Bool)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    prodBernoulli q (A ∩ {ω | false ∈ ω}) * prodBernoulli q B ≤
      prodBernoulli (twoProfile q)
        (TreeJointEvent twoEdgeTree A B ∩ {ν | (false, false) ∈ ν}) := by
  have hAU : IsUpperSet (A ∩ {ω | false ∈ ω}) := by
    intro ω η hω hmem
    exact ⟨hA hω hmem.1, hω hmem.2⟩
  have hEA : IsUpperSet {ν : Set (Bool × Bool) |
      copy false ν ∈ A ∩ {ω | false ∈ ω}} :=
    isUpperSet_copy_preimage hAU false
  have hEB : IsUpperSet {ν : Set (Bool × Bool) |
      amalFirst ({true} : Set Bool) ν ∈ B} :=
    isUpperSet_amalFirst_preimage hB {true}
  have hHarris := prodBernoulli_harris (twoProfile q) hEA hEB
    MeasurableSet.of_discrete MeasurableSet.of_discrete
  have hAmap : prodBernoulli (twoProfile q)
      {ν | copy false ν ∈ A ∩ {ω | false ∈ ω}} =
      prodBernoulli q (A ∩ {ω | false ∈ ω}) := by
    rw [← map_copy q false,
      Measure.map_apply (measurable_copy false) MeasurableSet.of_discrete]
    rfl
  have hBmap : prodBernoulli (twoProfile q)
      {ν | amalFirst ({true} : Set Bool) ν ∈ B} =
      prodBernoulli q B := by
    rw [← map_amalFirst q ({true} : Set Bool),
      Measure.map_apply (measurable_amalFirst _) MeasurableSet.of_discrete]
    rfl
  rw [hAmap, hBmap] at hHarris
  rwa [treeJoint_twoEdge_open]

/-- **Decision-tree Harris--Kleitman inequality for `twoEdgeTree`.** This is
Theorem 3.2 of arXiv:2408.08457v2 at a genuinely adaptive nonconstant revealed
set, for arbitrary increasing events and inhomogeneous Bernoulli parameters. -/
theorem prodBernoulli_twoEdge_hk (q : Bool → unitInterval)
    {A B : Set (Set Bool)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    prodBernoulli q A * prodBernoulli q B ≤
      prodBernoulli (twoProfile q) (TreeJointEvent twoEdgeTree A B) := by
  let D : Set (Set (Bool × Bool)) := TreeJointEvent twoEdgeTree A B
  let U : Set (Set (Bool × Bool)) := {ν | (false, false) ∈ ν}
  have hDU : D ∩ U = D ∩ {ν | (false, false) ∈ ν} := rfl
  have hDcompl : D \ U = D ∩ {ν | (false, false) ∉ ν} := by
    ext ν
    simp [U]
  have hAcompl : A \ {ω | false ∈ ω} = A ∩ {ω | false ∉ ω} := by
    ext ω
    simp
  have hsplitD := measure_inter_add_sdiff (μ := prodBernoulli (twoProfile q)) D
    (measurableSet_mem (false, false))
  have hsplitA := measure_inter_add_sdiff (μ := prodBernoulli q) A
    (measurableSet_mem false)
  calc
    prodBernoulli q A * prodBernoulli q B =
        (prodBernoulli q (A ∩ {ω | false ∈ ω}) +
          prodBernoulli q (A \ {ω | false ∈ ω})) * prodBernoulli q B := by rw [hsplitA]
    _ = prodBernoulli q (A ∩ {ω | false ∈ ω}) * prodBernoulli q B +
        prodBernoulli q (A \ {ω | false ∈ ω}) * prodBernoulli q B := by rw [add_mul]
    _ ≤ prodBernoulli (twoProfile q) (D ∩ U) +
        prodBernoulli q (A \ {ω | false ∈ ω}) * prodBernoulli q B := by
      rw [hDU]
      exact add_le_add_left (prodBernoulli_twoEdge_hk_open_ge q hA hB) _
    _ = prodBernoulli (twoProfile q) (D ∩ U) +
        prodBernoulli (twoProfile q) (D \ U) := by
      rw [hAcompl, hDcompl, prodBernoulli_twoEdge_hk_closed]
    _ = prodBernoulli (twoProfile q) D := hsplitD

/-- Non-vacuity on the adaptive open branch. -/
example : (Set.univ : Set (Bool × Bool)) ∈
    TreeJointEvent twoEdgeTree {ω | true ∈ ω} {ω | false ∈ ω} := by
  refine ⟨by simp [copy], ?_⟩
  rw [treeFirst_twoEdgeTree_of_mem (by simp)]
  simp [amalFirst]

/-- Non-vacuity on the other branch, where `S = ∅`. -/
example : ({(true, false), (false, true)} : Set (Bool × Bool)) ∈
    TreeJointEvent twoEdgeTree {ω | true ∈ ω} {ω | false ∈ ω} := by
  let ν : Set (Bool × Bool) := {(true, false), (false, true)}
  have hν : (false, false) ∉ ν := by simp [ν]
  refine ⟨by simp [copy], ?_⟩
  rw [treeFirst_twoEdgeTree_of_not_mem hν]
  simp [copy, ν]

end PercLib.GladkovAmalgam

set_option linter.hashCommand false

#print axioms PercLib.GladkovAmalgam.treeSet_twoEdgeTree_eq
#print axioms PercLib.GladkovAmalgam.treeFirst_twoEdgeTree_of_mem
#print axioms PercLib.GladkovAmalgam.treeFirst_twoEdgeTree_of_not_mem
#print axioms PercLib.GladkovAmalgam.isUpperSet_copy_preimage
#print axioms PercLib.GladkovAmalgam.isUpperSet_amalFirst_preimage
#print axioms PercLib.GladkovAmalgam.treeJoint_twoEdge_open
#print axioms PercLib.GladkovAmalgam.treeJoint_twoEdge_closed
#print axioms PercLib.GladkovAmalgam.prodBernoulli_twoEdge_hk_closed
#print axioms PercLib.GladkovAmalgam.prodBernoulli_twoEdge_hk_open_ge
#print axioms PercLib.GladkovAmalgam.prodBernoulli_twoEdge_hk
