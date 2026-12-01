/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

The adaptive two-edge case of Gladkov's decision-tree vdBK inequality,
arXiv:2408.08457v2, Theorem 4.3.  The proof compares the tree event with
the plain product event by exchanging the two copies at the second edge.
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.DecisionTree.VDBK.Basic

/-!
# Adaptive two-edge vdBK

An involution identifies the tree-disjoint excess with the corresponding
plain-product excess, preserving all inhomogeneous Bernoulli masses.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open PercLib.Probability
open scoped ENNReal

namespace PercLib.GladkovAmalgam

open Classical in
/-- The adaptive tree reveals `{true}` exactly when the first copy has its
first edge open. -/
theorem treeSet_twoEdgeTree_eq_vdbk (ν : Set (Bool × Bool)) :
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

/-- On the open branch the amalgamation is fixed over `{true}`. -/
theorem treeFirst_twoEdgeTree_of_mem_vdbk {ν : Set (Bool × Bool)}
    (hν : (false, false) ∈ ν) :
    treeFirst twoEdgeTree ν = amalFirst ({true} : Set Bool) ν := by
  rw [treeFirst, treeSet_twoEdgeTree_eq_vdbk ν, ite_eq_left hν]

/-- On the closed branch the first amalgamation is the second copy. -/
theorem treeFirst_twoEdgeTree_of_not_mem_vdbk {ν : Set (Bool × Bool)}
    (hν : (false, false) ∉ ν) :
    treeFirst twoEdgeTree ν = copy true ν := by
  rw [treeFirst, treeSet_twoEdgeTree_eq_vdbk ν, ite_eq_right hν]
  ext i
  simp [amalFirst, copy]

/-- A certificate on all coordinates exists precisely when its current
configuration belongs to the event. -/
theorem forcesOn_univ {ι : Type*} {A : Set (Set ι)} {ω : Set ι} :
    ForcesOn A ω Set.univ ↔ ω ∈ A := by
  constructor
  · exact fun h => h.mem
  · intro h η hη
    have heq : η = ω := by
      ext i
      exact hη i (Set.mem_univ i)
    rwa [heq]

/-- Forcing a coordinate open preserves upward closedness. -/
theorem isUpperSet_forcedOpen {ι : Type*} {i : ι} {A : Set (Set ι)}
    (hA : IsUpperSet A) : IsUpperSet (ForcedOpen i A) := by
  intro ω η hωη hω
  exact hA (fun j hj => by
    rcases hj with hj | hj
    · exact Set.mem_insert_iff.2 (Or.inl hj)
    · exact Set.mem_insert_iff.2 (Or.inr (hωη hj))) hω

/-- On Bool, avoiding the second coordinate is equivalent to containment
in the complement of its singleton. -/
theorem inter_subset_compl_singleton_true (I J : Set Bool) :
    I ∩ J ⊆ ({true} : Set Bool)ᶜ ↔ true ∉ I ∩ J := by
  constructor
  · intro h ht
    exact (h ht) rfl
  · intro h i hi
    have hi' : i ≠ true := by
      intro hit
      subst i
      exact h hi
    cases i <;> simp_all

/-- The exact closed-branch product identity.  No random-set hypothesis is
weakened: on this branch the actual tree gives `S = ∅`. -/
theorem treeDisjoint_twoEdge_closed (A B : Set (Set Bool)) :
    TreeDisjointOccurrence twoEdgeTree A B ∩ {ν | (false, false) ∉ ν} =
      {ν | copy false ν ∈ A ∧ copy true ν ∈ B} ∩
        {ν | (false, false) ∉ ν} := by
  ext ν
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  by_cases hν : (false, false) ∈ ν
  · simp [hν]
  · have hfirst := treeFirst_twoEdgeTree_of_not_mem_vdbk hν
    have hset : treeSet twoEdgeTree ν = (∅ : Set Bool) := by
      rw [treeSet_twoEdgeTree_eq_vdbk, ite_eq_right hν]
    simp only [hν, not_false_eq_true, and_true]
    rw [TreeDisjointOccurrence]
    simp only [Set.mem_ofPred_eq, hfirst, hset, Set.compl_empty,
      Set.subset_univ, and_true]
    constructor
    · rintro ⟨I, J, hI, hJ⟩
      exact ⟨hI.mem, hJ.mem⟩
    · rintro ⟨hA, hB⟩
      exact ⟨Set.univ, Set.univ, forcesOn_univ.2 hA, forcesOn_univ.2 hB⟩

/-- Source witnesses on the adaptive open branch.  The complement-`S`
condition becomes the statement that `true` is not in both witnesses. -/
theorem mem_treeDisjoint_twoEdge_open {A B : Set (Set Bool)} {ν : Set (Bool × Bool)}
    (hν : (false, false) ∈ ν) :
    ν ∈ TreeDisjointOccurrence twoEdgeTree A B ↔
      ∃ I J : Set Bool,
        ForcesOn A (copy false ν) I ∧
        ForcesOn B (amalFirst ({true} : Set Bool) ν) J ∧
        true ∉ I ∩ J := by
  simp only [TreeDisjointOccurrence, Set.mem_ofPred_eq,
    treeFirst_twoEdgeTree_of_mem_vdbk hν]
  have hset : treeSet twoEdgeTree ν = ({true} : Set Bool) := by
    rw [treeSet_twoEdgeTree_eq_vdbk, ite_eq_left hν]
  rw [hset]
  constructor
  · rintro ⟨I, J, hI, hJ, hIJ⟩
    exact ⟨I, J, hI, hJ, (inter_subset_compl_singleton_true I J).1 hIJ⟩
  · rintro ⟨I, J, hI, hJ, hIJ⟩
    exact ⟨I, J, hI, hJ, (inter_subset_compl_singleton_true I J).2 hIJ⟩

/-- If the first copy is closed, or the second copy is open, at the second
edge, then the amalgamation is contained in the second copy. -/
theorem amalFirst_true_subset_copy_true {ν : Set (Bool × Bool)}
    (h : (true, false) ∉ ν ∨ (true, true) ∈ ν) :
    amalFirst ({true} : Set Bool) ν ⊆ copy true ν := by
  intro i hi
  cases i
  · simpa [amalFirst, copy] using hi
  · have hi' : (true, false) ∈ ν := by simpa [amalFirst] using hi
    rcases h with hclosed | hopen
    · exact (hclosed hi').elim
    · exact hopen

/-- Exchanging the two copies at `true` turns the second copy into the
old fixed amalgamation. -/
theorem copy_true_flipConfig_false (ν : Set (Bool × Bool)) :
    copy true (flipConfig ({false} : Set Bool) ν) =
      amalFirst ({true} : Set Bool) ν := by
  ext i
  cases i <;> simp [copy, flipConfig, flipIdx, amalFirst]

/-- The fixed amalgamation after the exchange is the old second copy. -/
theorem amalFirst_true_flipConfig_false (ν : Set (Bool × Bool)) :
    amalFirst ({true} : Set Bool) (flipConfig ({false} : Set Bool) ν) =
      copy true ν := by
  ext i
  cases i <;> simp [copy, flipConfig, flipIdx, amalFirst]

/-- On the exceptional open/closed fibre, the new first copy is the old
first copy with the second edge forced closed. -/
theorem copy_false_flipConfig_false_of_open_closed {ν : Set (Bool × Bool)}
    (ha : (true, false) ∈ ν) (hb : (true, true) ∉ ν) :
    copy false (flipConfig ({false} : Set Bool) ν) = copy false ν \ {true} := by
  ext i
  cases i <;> simp [copy, flipConfig, flipIdx, ha, hb]

/-- The source induction step on the exceptional fibre, phrased as an
injection of the excess of tree-disjoint occurrence over the product event. -/
theorem flipConfig_twoEdge_excess {A B : Set (Set Bool)}
    (hB : IsUpperSet B) {ν : Set (Bool × Bool)}
    (hO : ν ∈ TreeDisjointOccurrence twoEdgeTree A B)
    (hN : ν ∉ {ν | copy false ν ∈ A ∧ copy true ν ∈ B}) :
    flipConfig ({false} : Set Bool) ν ∈
        {ν | copy false ν ∈ A ∧ copy true ν ∈ B} ∧
      flipConfig ({false} : Set Bool) ν ∉
        TreeDisjointOccurrence twoEdgeTree A B := by
  by_cases hroot : (false, false) ∈ ν
  · by_cases ha : (true, false) ∈ ν
    · by_cases hb : (true, true) ∈ ν
      · exfalso
        apply hN
        obtain ⟨I, J, hI, hJ, hIJ⟩ := (mem_treeDisjoint_twoEdge_open hroot).1 hO
        exact ⟨hI.mem, hB (amalFirst_true_subset_copy_true (Or.inr hb)) hJ.mem⟩
      · obtain ⟨I, J, hI, hJ, hIJ⟩ := (mem_treeDisjoint_twoEdge_open hroot).1 hO
        have hAold : copy false ν ∈ A := hI.mem
        have hBnew : copy true ν ∉ B := by
          intro h
          exact hN ⟨hAold, h⟩
        have htJ : true ∈ J := by
          by_contra htJ
          apply hBnew
          apply hJ (copy true ν)
          intro i hi
          cases i
          · simp [amalFirst, copy]
          · exact (htJ hi).elim
        have htI : true ∉ I := by
          intro htI
          exact hIJ ⟨htI, htJ⟩
        have hAclosed : copy false ν \ {true} ∈ A := by
          apply hI (copy false ν \ {true})
          intro i hi
          cases i
          · simp [copy]
          · exact (htI hi).elim
        have hRroot : (false, false) ∈ flipConfig ({false} : Set Bool) ν := by
          simpa [flipConfig, flipIdx] using hroot
        constructor
        · refine ⟨?_, ?_⟩
          · rw [copy_false_flipConfig_false_of_open_closed ha hb]
            exact hAclosed
          · rw [copy_true_flipConfig_false]
            exact hJ.mem
        · intro hOR
          obtain ⟨I', J', hI', hJ', hIJ'⟩ :=
            (mem_treeDisjoint_twoEdge_open hRroot).1 hOR
          apply hBnew
          have hmem := hJ'.mem
          rwa [amalFirst_true_flipConfig_false] at hmem
    · exfalso
      apply hN
      obtain ⟨I, J, hI, hJ, hIJ⟩ := (mem_treeDisjoint_twoEdge_open hroot).1 hO
      exact ⟨hI.mem, hB (amalFirst_true_subset_copy_true (Or.inl ha)) hJ.mem⟩
  · exfalso
    apply hN
    have h := hO
    rw [TreeDisjointOccurrence] at h
    obtain ⟨I, J, hI, hJ, hIJ⟩ := h
    rw [treeFirst_twoEdgeTree_of_not_mem_vdbk hroot] at hJ
    exact ⟨hI.mem, hJ.mem⟩

end PercLib.GladkovAmalgam

namespace PercLib.GladkovAmalgam

/-- The involutive exchange preserves the measure of the image of an event. -/
theorem prodBernoulli_flipConfig_image (q : Bool → unitInterval)
    (D : Set (Set (Bool × Bool))) :
    prodBernoulli (twoProfile q) (flipConfig ({false} : Set Bool) '' D) =
      prodBernoulli (twoProfile q) D := by
  have himage : flipConfig ({false} : Set Bool) '' D =
      flipConfig ({false} : Set Bool) ⁻¹' D := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change flipConfig ({false} : Set Bool)
        (flipConfig ({false} : Set Bool) y) ∈ D
      rwa [flipConfig_involutive]
    · intro hx
      exact ⟨flipConfig ({false} : Set Bool) x, hx,
        flipConfig_involutive ({false} : Set Bool) x⟩
  rw [himage]
  have hm := Measure.map_apply (μ := prodBernoulli (twoProfile q))
    (measurable_flipConfig ({false} : Set Bool))
    (MeasurableSet.of_discrete : MeasurableSet D)
  rw [flipConfig_map] at hm
  exact hm.symm

/-- The exceptional fibres have no more mass in the tree event than the
corresponding excess in the plain product event. -/
theorem prodBernoulli_twoEdge_excess_le (q : Bool → unitInterval)
    {A B : Set (Set Bool)} (hB : IsUpperSet B) :
    prodBernoulli (twoProfile q)
        (TreeDisjointOccurrence twoEdgeTree A B \
          {ν | copy false ν ∈ A ∧ copy true ν ∈ B}) ≤
      prodBernoulli (twoProfile q)
        ({ν | copy false ν ∈ A ∧ copy true ν ∈ B} \
          TreeDisjointOccurrence twoEdgeTree A B) := by
  let D := TreeDisjointOccurrence twoEdgeTree A B \
    {ν | copy false ν ∈ A ∧ copy true ν ∈ B}
  let E := {ν : Set (Bool × Bool) | copy false ν ∈ A ∧ copy true ν ∈ B} \
    TreeDisjointOccurrence twoEdgeTree A B
  have hsub : flipConfig ({false} : Set Bool) '' D ⊆ E := by
    rintro x ⟨y, ⟨hyO, hyN⟩, rfl⟩
    exact flipConfig_twoEdge_excess hB hyO hyN
  calc
    prodBernoulli (twoProfile q) D =
        prodBernoulli (twoProfile q) (flipConfig ({false} : Set Bool) '' D) :=
      (prodBernoulli_flipConfig_image q D).symm
    _ ≤ prodBernoulli (twoProfile q) E := measure_mono hsub

/-- **Adaptive two-edge decision-tree vdBK inequality.**  This is Gladkov's
Theorem 4.3 for the nonconstant `twoEdgeTree`, with the literal
complement-`S` witnesses of Definition 4.2 and the exact product
normalization. -/
theorem prodBernoulli_twoEdge_vdbk (q : Bool → unitInterval)
    {A B : Set (Set Bool)} (_hA : IsUpperSet A) (hB : IsUpperSet B) :
    prodBernoulli (twoProfile q) (TreeDisjointOccurrence twoEdgeTree A B) ≤
      prodBernoulli q A * prodBernoulli q B := by
  let O := TreeDisjointOccurrence twoEdgeTree A B
  let N := {ν : Set (Bool × Bool) | copy false ν ∈ A ∧ copy true ν ∈ B}
  have hO := measure_inter_add_sdiff (μ := prodBernoulli (twoProfile q)) O
    (MeasurableSet.of_discrete : MeasurableSet N)
  have hN := measure_inter_add_sdiff (μ := prodBernoulli (twoProfile q)) N
    (MeasurableSet.of_discrete : MeasurableSet O)
  have hd : prodBernoulli (twoProfile q) (O \ N) ≤
      prodBernoulli (twoProfile q) (N \ O) := prodBernoulli_twoEdge_excess_le q hB
  calc
    prodBernoulli (twoProfile q) O =
        prodBernoulli (twoProfile q) (O ∩ N) +
          prodBernoulli (twoProfile q) (O \ N) := hO.symm
    _ = prodBernoulli (twoProfile q) (N ∩ O) +
          prodBernoulli (twoProfile q) (O \ N) := by rw [Set.inter_comm]
    _ ≤ prodBernoulli (twoProfile q) (N ∩ O) +
          prodBernoulli (twoProfile q) (N \ O) := add_le_add_right hd _
    _ = prodBernoulli (twoProfile q) N := hN
    _ = prodBernoulli q A * prodBernoulli q B := by
      simpa [N, amalFirst, amalSecond, copy] using
        (amalgam_indep q (Set.univ : Set Bool)
          (MeasurableSet.of_discrete : MeasurableSet A)
          (MeasurableSet.of_discrete : MeasurableSet B))

/-- Exact mass on the closed branch: the actual tree-disjoint event factors
as `P(A, false closed) P(B)`. -/
theorem prodBernoulli_twoEdge_closed (q : Bool → unitInterval)
    (A B : Set (Set Bool)) :
    prodBernoulli (twoProfile q)
        (TreeDisjointOccurrence twoEdgeTree A B ∩ {ν | (false, false) ∉ ν}) =
      prodBernoulli q (A ∩ {ω | false ∉ ω}) * prodBernoulli q B := by
  rw [treeDisjoint_twoEdge_closed]
  have hset : {ν : Set (Bool × Bool) | copy false ν ∈ A ∧ copy true ν ∈ B} ∩
      {ν | (false, false) ∉ ν} =
      {ν | copy false ν ∈ A ∩ {ω | false ∉ ω} ∧ copy true ν ∈ B} := by
    ext ν
    simp [copy]
    tauto
  rw [hset]
  simpa [amalFirst, amalSecond, copy] using
    (amalgam_indep q (Set.univ : Set Bool)
      (MeasurableSet.of_discrete : MeasurableSet (A ∩ {ω | false ∉ ω}))
      (MeasurableSet.of_discrete : MeasurableSet B))

/-- A completely explicit adaptive event: disjoint occurrence of
`false` open in `C1` and `true` open in the amalgamation is exactly the event
that both coordinates of `C1` are open. -/
theorem treeDisjoint_twoEdge_false_true :
    TreeDisjointOccurrence twoEdgeTree {ω | false ∈ ω} {ω | true ∈ ω} =
      {ν | (false, false) ∈ ν ∧ (true, false) ∈ ν} := by
  ext ν
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hO
    by_cases hroot : (false, false) ∈ ν
    · refine ⟨hroot, ?_⟩
      obtain ⟨I, J, hI, hJ, hIJ⟩ := (mem_treeDisjoint_twoEdge_open hroot).1 hO
      have hmem := hJ.mem
      simpa [amalFirst] using hmem
    · exfalso
      obtain ⟨I, J, hI, hJ, hIJ⟩ := hO
      exact hroot hI.mem
  · rintro ⟨hroot, ha⟩
    apply (mem_treeDisjoint_twoEdge_open hroot).2
    refine ⟨{false}, {true}, ?_, ?_, ?_⟩
    · intro η hη
      exact (hη false (Set.mem_singleton false)).2 hroot
    · intro η hη
      exact (hη true (Set.mem_singleton true)).2 (by simpa [amalFirst] using ha)
    · simp

/-- Exact probability of the explicit adaptive event, including the full
inhomogeneous normalization.  The vdBK upper bound is an equality here. -/
theorem prodBernoulli_twoEdge_vdbk_exact_example (q : Bool → unitInterval) :
    prodBernoulli (twoProfile q)
        (TreeDisjointOccurrence twoEdgeTree {ω | false ∈ ω} {ω | true ∈ ω}) =
      (unitInterval.toNNReal (q false) : ℝ≥0∞) *
        (unitInterval.toNNReal (q true) : ℝ≥0∞) := by
  have hpre : {ν : Set (Bool × Bool) | (false, false) ∈ ν ∧ (true, false) ∈ ν} =
      copy false ⁻¹' {ω | (({false, true} : Finset Bool) : Set Bool) ⊆ ω} := by
    ext ν
    simp [copy, Set.insert_subset_iff]
  rw [treeDisjoint_twoEdge_false_true, hpre,
    ← Measure.map_apply (measurable_copy false)
      (measurableSet_setOf_finset_coe_subset {false, true}), map_copy,
    prodBernoulli_subset]
  simp

/-- The same exact computation in the source's `μ(A)μ(B)` form. -/
theorem prodBernoulli_twoEdge_vdbk_exact_example_eq_product (q : Bool → unitInterval) :
    prodBernoulli (twoProfile q)
        (TreeDisjointOccurrence twoEdgeTree {ω | false ∈ ω} {ω | true ∈ ω}) =
      prodBernoulli q {ω | false ∈ ω} * prodBernoulli q {ω | true ∈ ω} := by
  rw [prodBernoulli_twoEdge_vdbk_exact_example, prodBernoulli_setOf_mem,
    prodBernoulli_setOf_mem]

/-- The exceptional fibre is genuinely inhabited: `C1` has both edges open,
`C2` has neither, `{false}` forces `A`, and `{true}` forces `B` in the
amalgamation.  The two witnesses are disjoint, hence contained in
`{true}ᶜ = {false}`. -/
theorem twoEdge_exceptional_mem_treeDisjoint :
    ({(false, false), (true, false)} : Set (Bool × Bool)) ∈
    TreeDisjointOccurrence twoEdgeTree {ω | false ∈ ω} {ω | true ∈ ω} := by
  let ν : Set (Bool × Bool) := {(false, false), (true, false)}
  have hroot : (false, false) ∈ ν := by simp [ν]
  apply (mem_treeDisjoint_twoEdge_open hroot).2
  refine ⟨{false}, {true}, ?_, ?_, ?_⟩
  · intro η hη
    exact (hη false (Set.mem_singleton false)).2 (by
      change (false, false) ∈ ν
      simp [ν])
  · intro η hη
    exact (hη true (Set.mem_singleton true)).2 (by
      simp [amalFirst, ν])
  · simp

/-- That same configuration is outside the plain product event, so the
exchange step is not being applied to an empty difference. -/
theorem twoEdge_exceptional_not_product :
    ({(false, false), (true, false)} : Set (Bool × Bool)) ∉
      {ν | copy false ν ∈ {ω : Set Bool | false ∈ ω} ∧
        copy true ν ∈ {ω : Set Bool | true ∈ ω}} := by
  simp [copy]

end PercLib.GladkovAmalgam

set_option linter.hashCommand false

#print axioms PercLib.GladkovAmalgam.treeDisjoint_twoEdge_closed
#print axioms PercLib.GladkovAmalgam.mem_treeDisjoint_twoEdge_open
#print axioms PercLib.GladkovAmalgam.flipConfig_twoEdge_excess
#print axioms PercLib.GladkovAmalgam.prodBernoulli_flipConfig_image
#print axioms PercLib.GladkovAmalgam.prodBernoulli_twoEdge_excess_le
#print axioms PercLib.GladkovAmalgam.prodBernoulli_twoEdge_vdbk
#print axioms PercLib.GladkovAmalgam.prodBernoulli_twoEdge_closed
#print axioms PercLib.GladkovAmalgam.treeDisjoint_twoEdge_false_true
#print axioms PercLib.GladkovAmalgam.prodBernoulli_twoEdge_vdbk_exact_example
#print axioms PercLib.GladkovAmalgam.prodBernoulli_twoEdge_vdbk_exact_example_eq_product
#print axioms PercLib.GladkovAmalgam.twoEdge_exceptional_mem_treeDisjoint
#print axioms PercLib.GladkovAmalgam.twoEdge_exceptional_not_product
