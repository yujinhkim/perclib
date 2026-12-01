/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Direct Harris--Kleitman proof for the binary adaptive list trees in `Basic.lean`.
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.DecisionTree.HK.List.Basic

/-!
# Adaptive-list HK

Exact trace and revealed-set calculations lead to the proved closed mass and
the actual Harris inequality on the open branch.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open PercLib.Probability
open scoped ENNReal

namespace PercLib.GladkovAmalgam

open Classical in
theorem runN_branchListTree_one {ι : Type*} (e : ι) (L : List ι)
    (ν : Set (ι × Bool)) :
    runN (branchListTree e L) ν 1 =
      [⟨e, false, bit ν (e, false), bit ν (e, true)⟩] := by
  simp [runN, step, branchListTree]

open Classical in
theorem trace_branchListTree_of_closed {ι : Type*} [Fintype ι]
    (e : ι) (L : List ι) (ν : Set (ι × Bool))
    (h : bit ν (e, false) = false) :
    trace (branchListTree e L) ν =
      [⟨e, false, bit ν (e, false), bit ν (e, true)⟩] := by
  have hstable : step (branchListTree e L) ν
      (runN (branchListTree e L) ν 1) = runN (branchListTree e L) ν 1 := by
    rw [runN_branchListTree_one]
    simp [step, branchListTree, h]
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨e⟩
  rw [trace, runN_eq_of_stable hstable (Fintype.card ι) hcard,
    runN_branchListTree_one]

open Classical in
theorem runN_branchListTree_open {ι : Type*} (e : ι) (L : List ι)
    (ν : Set (ι × Bool)) (h : bit ν (e, false) = true) :
    ∀ n : ℕ, n ≤ L.length →
      runN (branchListTree e L) ν (n + 1) =
        ⟨e, false, bit ν (e, false), bit ν (e, true)⟩ ::
          (L.take n).map (recOf ν) := by
  intro n
  induction n with
  | zero => intro _; simp [runN_branchListTree_one]
  | succ n ih =>
      intro hn
      have hn' : n ≤ L.length := Nat.le_trans (Nat.le_succ n) hn
      have hlt : n < L.length := hn
      rw [runN_succ, ih hn']
      simp only [step]
      rw [show branchListTree e L
          (⟨e, false, bit ν (e, false), bit ν (e, true)⟩ ::
            (L.take n).map (recOf ν)) = some (L[n], true) by
        simp [branchListTree, h, List.length_map, List.length_take,
          Nat.min_eq_left hn', List.getElem?_eq_getElem hlt]]
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, List.map_append]
      rfl

open Classical in
theorem runN_branchListTree_open_of_length_le {ι : Type*}
    (e : ι) (L : List ι) (ν : Set (ι × Bool))
    (h : bit ν (e, false) = true) {n : ℕ} (hn : L.length ≤ n) :
    runN (branchListTree e L) ν (n + 1) =
      ⟨e, false, bit ν (e, false), bit ν (e, true)⟩ :: L.map (recOf ν) := by
  have hrun := runN_branchListTree_open e L ν h L.length le_rfl
  have hstable : step (branchListTree e L) ν
      (runN (branchListTree e L) ν (L.length + 1)) =
        runN (branchListTree e L) ν (L.length + 1) := by
    rw [hrun]
    simp [step, branchListTree, h]
  rw [runN_eq_of_stable hstable (n + 1) (Nat.succ_le_succ hn), hrun]
  simp [List.take_of_length_le]

open Classical in
theorem trace_branchListTree_of_open {ι : Type*} [Fintype ι]
    (e : ι) (L : List ι) (hL : L.Nodup) (he : e ∉ L)
    (ν : Set (ι × Bool)) (h : bit ν (e, false) = true) :
    trace (branchListTree e L) ν =
      ⟨e, false, bit ν (e, false), bit ν (e, true)⟩ :: L.map (recOf ν) := by
  have hrun := runN_branchListTree_open e L ν h L.length le_rfl
  have hstable : step (branchListTree e L) ν
      (runN (branchListTree e L) ν (L.length + 1)) =
        runN (branchListTree e L) ν (L.length + 1) := by
    rw [hrun]
    simp [step, branchListTree, h]
  have hnodup : (e :: L).Nodup := List.nodup_cons.mpr ⟨he, hL⟩
  have hcard : L.length + 1 ≤ Fintype.card ι := by
    simpa using List.Nodup.length_le_card hnodup
  rw [trace, runN_eq_of_stable hstable (Fintype.card ι) hcard, hrun]
  simp [List.take_of_length_le]

open Classical in
theorem treeSet_branchListTree_of_closed {ι : Type*} [Fintype ι]
    (e : ι) (L : List ι) (ν : Set (ι × Bool))
    (h : bit ν (e, false) = false) :
    treeSet (branchListTree e L) ν = ∅ := by
  rw [treeSet, trace_branchListTree_of_closed e L ν h]
  simp

open Classical in
theorem treeSet_branchListTree_of_open {ι : Type*} [Fintype ι]
    (e : ι) (L : List ι) (hL : L.Nodup) (he : e ∉ L)
    (ν : Set (ι × Bool)) (h : bit ν (e, false) = true) :
    treeSet (branchListTree e L) ν = {i | i ∈ L} := by
  rw [treeSet, trace_branchListTree_of_open e L hL he ν h]
  ext i
  simp [recOf]

theorem treeFirst_branchListTree_of_closed {ι : Type*} [Fintype ι]
    (e : ι) (L : List ι) (ν : Set (ι × Bool))
    (h : bit ν (e, false) = false) :
    treeFirst (branchListTree e L) ν = copy true ν := by
  rw [treeFirst, treeSet_branchListTree_of_closed e L ν h]
  ext i
  simp [amalFirst, copy]

theorem treeFirst_branchListTree_of_open {ι : Type*} [Fintype ι]
    (e : ι) (L : List ι) (hL : L.Nodup) (he : e ∉ L)
    (ν : Set (ι × Bool)) (h : bit ν (e, false) = true) :
    treeFirst (branchListTree e L) ν = amalFirst {i | i ∈ L} ν := by
  rw [treeFirst, treeSet_branchListTree_of_open e L hL he ν h]

open Classical in
theorem consistent_branchListTree {ι : Type*}
    (e : ι) {L : List ι} (hL : L.Nodup) (he : e ∉ L) :
    Consistent (branchListTree e L) := by
  intro ν n i c hσ r hr
  by_cases h : bit ν (e, false) = true
  · cases n with
    | zero => simp [runN] at hr
    | succ n =>
        by_cases hn : n < L.length
        · have hrun := runN_branchListTree_open e L ν h n (Nat.le_of_lt hn)
          rw [hrun] at hσ
          have hget : L[n]? = some L[n] := List.getElem?_eq_getElem hn
          have hsome : branchListTree e L
              (⟨e, false, bit ν (e, false), bit ν (e, true)⟩ ::
                (L.take n).map (recOf ν)) = some (L[n], true) := by
            simp [branchListTree, h, List.length_map, List.length_take,
              Nat.min_eq_left (Nat.le_of_lt hn), hget]
          rw [hsome] at hσ
          simp only [Option.some.injEq, Prod.mk.injEq] at hσ
          obtain ⟨rfl, rfl⟩ := hσ
          rw [hrun] at hr
          simp only [List.mem_cons, List.mem_map] at hr
          rcases hr with hr | ⟨a, ha, rfl⟩
          · subst r
            intro hie
            change e = L[n] at hie
            exact he (hie.symm ▸ List.getElem_mem hn)
          · intro hae
            have hae' : a = L[n] := hae
            rw [hae'] at ha
            exact getElem_not_mem_take hL hn ha
        · have hn' : L.length ≤ n := Nat.le_of_not_gt hn
          have hnone : branchListTree e L
              (⟨e, false, bit ν (e, false), bit ν (e, true)⟩ ::
                L.map (recOf ν)) = none := by
            simp [branchListTree, h]
          rw [runN_branchListTree_open_of_length_le e L ν h hn', hnone] at hσ
          exact absurd hσ (by simp)
  · have hfalse : bit ν (e, false) = false := Bool.eq_false_of_not_eq_true h
    cases n with
    | zero => simp [runN] at hr
    | succ n =>
        induction n with
        | zero =>
            rw [runN_branchListTree_one] at hσ
            simp [branchListTree, hfalse] at hσ
        | succ n ih =>
            have hstable : step (branchListTree e L) ν
                (runN (branchListTree e L) ν 1) = runN (branchListTree e L) ν 1 := by
              rw [runN_branchListTree_one]
              simp [step, branchListTree, hfalse]
            have heq := runN_eq_of_stable hstable (n + 2) (by omega)
            rw [heq, runN_branchListTree_one] at hσ
            simp [branchListTree, hfalse] at hσ

/-- A copy preimage of an upper event is upper (local name, to remain independent
of the unbuilt source-only two-edge proof module). -/
theorem branch_isUpperSet_copy_preimage {ι : Type*} {A : Set (Set ι)}
    (hA : IsUpperSet A) (b : Bool) :
    IsUpperSet {ν : Set (ι × Bool) | copy b ν ∈ A} := by
  intro ν η hν hmem
  apply hA ?_ hmem
  intro i hi
  exact hν hi

/-- A fixed-amalgamation preimage of an upper event is upper. -/
theorem branch_isUpperSet_amalFirst_preimage {ι : Type*} {A : Set (Set ι)}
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

open Classical in
theorem treeJoint_branchList_open {ι : Type*} [Fintype ι]
    (e : ι) (L : List ι) (hL : L.Nodup) (he : e ∉ L)
    (A B : Set (Set ι)) :
    TreeJointEvent (branchListTree e L) A B ∩ {ν | (e, false) ∈ ν} =
      {ν | copy false ν ∈ A ∩ {ω | e ∈ ω}} ∩
        {ν | amalFirst {i | i ∈ L} ν ∈ B} := by
  ext ν
  simp only [TreeJointEvent, Set.mem_inter_iff, Set.mem_ofPred_eq]
  by_cases hν : (e, false) ∈ ν
  · rw [treeFirst_branchListTree_of_open e L hL he ν (bit_eq_true.mpr hν)]
    simp [hν, copy]
  · simp [hν, copy]

open Classical in
theorem treeJoint_branchList_closed {ι : Type*} [Fintype ι]
    (e : ι) (L : List ι) (A B : Set (Set ι)) :
    TreeJointEvent (branchListTree e L) A B ∩ {ν | (e, false) ∉ ν} =
      {ν | copy false ν ∈ A ∩ {ω | e ∉ ω} ∧ copy true ν ∈ B} := by
  ext ν
  simp only [TreeJointEvent, Set.mem_inter_iff, Set.mem_ofPred_eq]
  by_cases hν : (e, false) ∈ ν
  · simp [hν, copy]
  · rw [treeFirst_branchListTree_of_closed e L ν (bit_eq_false.mpr hν)]
    simp [hν, copy]

/-- The closed branch has exactly the factored mass. -/
theorem prodBernoulli_branchList_closed {ι : Type*} [Fintype ι]
    (e : ι) (L : List ι) (q : ι → unitInterval) (A B : Set (Set ι)) :
    prodBernoulli (twoProfile q)
        (TreeJointEvent (branchListTree e L) A B ∩ {ν | (e, false) ∉ ν}) =
      prodBernoulli q (A ∩ {ω | e ∉ ω}) * prodBernoulli q B := by
  rw [treeJoint_branchList_closed]
  simpa [amalFirst, amalSecond, copy] using
    (amalgam_indep q (Set.univ : Set ι)
      (A := A ∩ {ω | e ∉ ω}) (B := B)
      (MeasurableSet.of_discrete) (MeasurableSet.of_discrete))

/-- On the open branch, Harris applies to two fixed upper preimages. -/
theorem prodBernoulli_branchList_open_ge {ι : Type*} [Fintype ι]
    (e : ι) (L : List ι) (hL : L.Nodup) (he : e ∉ L)
    (q : ι → unitInterval) {A B : Set (Set ι)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    prodBernoulli q (A ∩ {ω | e ∈ ω}) * prodBernoulli q B ≤
      prodBernoulli (twoProfile q)
        (TreeJointEvent (branchListTree e L) A B ∩ {ν | (e, false) ∈ ν}) := by
  have hAU : IsUpperSet (A ∩ {ω | e ∈ ω}) := by
    intro ω η hω hmem
    exact ⟨hA hω hmem.1, hω hmem.2⟩
  have hEA : IsUpperSet {ν : Set (ι × Bool) |
      copy false ν ∈ A ∩ {ω | e ∈ ω}} :=
    branch_isUpperSet_copy_preimage hAU false
  have hEB : IsUpperSet {ν : Set (ι × Bool) |
      amalFirst {i | i ∈ L} ν ∈ B} :=
    branch_isUpperSet_amalFirst_preimage hB {i | i ∈ L}
  have hHarris := prodBernoulli_harris (twoProfile q) hEA hEB
    MeasurableSet.of_discrete MeasurableSet.of_discrete
  have hAmap : prodBernoulli (twoProfile q)
      {ν | copy false ν ∈ A ∩ {ω | e ∈ ω}} =
      prodBernoulli q (A ∩ {ω | e ∈ ω}) := by
    rw [← map_copy q false,
      Measure.map_apply (measurable_copy false) MeasurableSet.of_discrete]
    rfl
  have hBmap : prodBernoulli (twoProfile q)
      {ν | amalFirst {i | i ∈ L} ν ∈ B} = prodBernoulli q B := by
    rw [← map_amalFirst q {i | i ∈ L},
      Measure.map_apply (measurable_amalFirst _) MeasurableSet.of_discrete]
    rfl
  rw [hAmap, hBmap] at hHarris
  rwa [treeJoint_branchList_open e L hL he]

/-- **HK for an arbitrary binary adaptive list tree.** The root is sent to `S̄`;
its first-copy value selects between the empty revealed set and an arbitrary
nodup list of edges sent to `S`. The normalization is exactly `μ(A)μ(B)`. -/
theorem prodBernoulli_branchList_hk {ι : Type*} [Fintype ι]
    (e : ι) {L : List ι} (hL : L.Nodup) (he : e ∉ L)
    (q : ι → unitInterval) {A B : Set (Set ι)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    prodBernoulli q A * prodBernoulli q B ≤
      prodBernoulli (twoProfile q) (TreeJointEvent (branchListTree e L) A B) := by
  let D : Set (Set (ι × Bool)) := TreeJointEvent (branchListTree e L) A B
  let U : Set (Set (ι × Bool)) := {ν | (e, false) ∈ ν}
  have hDU : D ∩ U = D ∩ {ν | (e, false) ∈ ν} := rfl
  have hDcompl : D \ U = D ∩ {ν | (e, false) ∉ ν} := by
    ext ν
    simp [U]
  have hAcompl : A \ {ω | e ∈ ω} = A ∩ {ω | e ∉ ω} := by
    ext ω
    simp
  have hsplitD := measure_inter_add_sdiff (μ := prodBernoulli (twoProfile q)) D
    (measurableSet_mem (e, false))
  have hsplitA := measure_inter_add_sdiff (μ := prodBernoulli q) A
    (measurableSet_mem e)
  calc
    prodBernoulli q A * prodBernoulli q B =
        (prodBernoulli q (A ∩ {ω | e ∈ ω}) +
          prodBernoulli q (A \ {ω | e ∈ ω})) * prodBernoulli q B := by rw [hsplitA]
    _ = prodBernoulli q (A ∩ {ω | e ∈ ω}) * prodBernoulli q B +
        prodBernoulli q (A \ {ω | e ∈ ω}) * prodBernoulli q B := by rw [add_mul]
    _ ≤ prodBernoulli (twoProfile q) (D ∩ U) +
        prodBernoulli q (A \ {ω | e ∈ ω}) * prodBernoulli q B := by
      rw [hDU]
      exact add_le_add_left (prodBernoulli_branchList_open_ge e L hL he q hA hB) _
    _ = prodBernoulli (twoProfile q) (D ∩ U) +
        prodBernoulli (twoProfile q) (D \ U) := by
      rw [hAcompl, hDcompl, prodBernoulli_branchList_closed]
    _ = prodBernoulli (twoProfile q) D := hsplitD

/-- The previously accepted adaptive two-edge tree is the length-one case. -/
theorem branchListTree_twoEdge : branchListTree false [true] = twoEdgeTree := by
  funext τ
  match τ with
  | [] => rfl
  | [r] => simp [branchListTree, twoEdgeTree]
  | r :: s :: rest =>
      cases rest <;> simp [branchListTree, twoEdgeTree]

/-- The previously accepted two-edge HK inequality is the length-one instance of
`prodBernoulli_branchList_hk`; the general list theorem is not a restatement of it. -/
theorem prodBernoulli_twoEdge_hk_of_branchList (q : Bool → unitInterval)
    {A B : Set (Set Bool)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    prodBernoulli q A * prodBernoulli q B ≤
      prodBernoulli (twoProfile q) (TreeJointEvent twoEdgeTree A B) := by
  rw [← branchListTree_twoEdge]
  exact prodBernoulli_branchList_hk false (by simp) (by simp) q hA hB

/-- A three-edge non-vacuity witness: the open root reveals two later edges. -/
example :
    treeSet (branchListTree (0 : Fin 3) [1,2])
      {(0, false), (1, false), (2, false)} = {i | i ∈ [1,2]} := by
  apply treeSet_branchListTree_of_open 0 [1,2] (by decide) (by decide)
  exact bit_eq_true.mpr (by simp)

end PercLib.GladkovAmalgam

set_option linter.hashCommand false

#print axioms PercLib.GladkovAmalgam.runN_branchListTree_one
#print axioms PercLib.GladkovAmalgam.trace_branchListTree_of_closed
#print axioms PercLib.GladkovAmalgam.runN_branchListTree_open
#print axioms PercLib.GladkovAmalgam.trace_branchListTree_of_open
#print axioms PercLib.GladkovAmalgam.runN_branchListTree_open_of_length_le
#print axioms PercLib.GladkovAmalgam.treeSet_branchListTree_of_closed
#print axioms PercLib.GladkovAmalgam.treeSet_branchListTree_of_open
#print axioms PercLib.GladkovAmalgam.treeFirst_branchListTree_of_closed
#print axioms PercLib.GladkovAmalgam.treeFirst_branchListTree_of_open
#print axioms PercLib.GladkovAmalgam.consistent_branchListTree
#print axioms PercLib.GladkovAmalgam.treeJoint_branchList_open
#print axioms PercLib.GladkovAmalgam.treeJoint_branchList_closed
#print axioms PercLib.GladkovAmalgam.prodBernoulli_branchList_closed
#print axioms PercLib.GladkovAmalgam.prodBernoulli_branchList_open_ge
#print axioms PercLib.GladkovAmalgam.prodBernoulli_branchList_hk
#print axioms PercLib.GladkovAmalgam.branchListTree_twoEdge
#print axioms PercLib.GladkovAmalgam.prodBernoulli_twoEdge_hk_of_branchList
