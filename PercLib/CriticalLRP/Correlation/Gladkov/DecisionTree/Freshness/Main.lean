/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Exact fresh-revealment identities for Gladkov's finite configuration-pair
 decision trees (arXiv:2408.08457v2, Definition 2.4).
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.DecisionTree.Freshness.Defs
public import PercLib.CriticalLRP.Correlation.Gladkov.DecisionTree.AdaptiveExample

/-!
# Fresh-revealment identities

The adaptive past of a consistent finite decision tree is independent of the
two bits it is about to reveal.  Exact finite-block product probabilities and
finite stabilization give fixed-time, eventual-query and `treeSet` forms.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open PercLib.Probability
open scoped ENNReal

namespace PercLib.GladkovAmalgam

variable {ι : Type*}

/-- If the next edge `i` has not occurred in the preceding transcript, then
changing only the two bits at `i` leaves every earlier query and answer fixed.
This is the deterministic adaptedness underlying fresh revelation. -/
theorem runN_eq_of_agree_offEdge {σ : Tree ι}
    {ν η : Set (ι × Bool)} {i : ι} :
    ∀ n : ℕ,
      (∀ x ∈ offEdge i, (x ∈ ν ↔ x ∈ η)) →
      (∀ r ∈ runN σ ν n, r.edge ≠ i) →
      runN σ ν n = runN σ η n := by
  intro n
  induction n with
  | zero =>
      intro _ _
      rfl
  | succ n ih =>
      intro hagree hfresh
      have hfreshn : ∀ r ∈ runN σ ν n, r.edge ≠ i := by
        intro r hr
        exact hfresh r ((prefix_runN_succ σ ν n).subset hr)
      have hrun : runN σ ν n = runN σ η n := ih hagree hfreshn
      rw [runN_succ, runN_succ]
      rcases hc : σ (runN σ ν n) with _ | ⟨j, c⟩
      · have hce : σ (runN σ η n) = none := by rwa [← hrun]
        rw [step_of_none hc, step_of_none hce]
        exact hrun
      · have hce : σ (runN σ η n) = some (j, c) := by rwa [← hrun]
        have hrmem : (⟨j, c, bit ν (j, false), bit ν (j, true)⟩ : Rec ι) ∈
            runN σ ν (n + 1) := by
          rw [runN_succ, step_of_some hc]
          simp
        have hji : j ≠ i := hfresh _ hrmem
        have hb0 : bit ν (j, false) = bit η (j, false) := by
          apply bit_congr
          exact hagree (j, false) hji
        have hb1 : bit ν (j, true) = bit η (j, true) := by
          apply bit_congr
          exact hagree (j, true) hji
        rw [step_of_some hc, step_of_some hce, hb0, hb1, hrun]

/-- The event that the tree is about to query `(i,c)` at time `n` is exactly a
cylinder on `offEdge i`. -/
theorem queryAt_spread_iff {σ : Tree ι} (hσ : Consistent σ)
    (ν : Set (ι × Bool)) (n : ℕ) (i : ι) (c : Bool) :
    σ (runN σ ν n) = some (i, c) ↔
      σ (runN σ (spread (offEdge i) (Subtype.val ⁻¹' ν)) n) = some (i, c) := by
  let ζ : Set (ι × Bool) := spread (offEdge i) (Subtype.val ⁻¹' ν)
  have hζ : ζ = ν ∩ offEdge i := spread_preimage (offEdge i) ν
  have hagree : ∀ x ∈ offEdge i, (x ∈ ν ↔ x ∈ ζ) := by
    intro x hx
    rw [hζ]
    simp [hx]
  constructor
  · intro hν
    have hfresh : ∀ r ∈ runN σ ν n, r.edge ≠ i := hσ ν n i c hν
    have hrun : runN σ ν n = runN σ ζ n :=
      runN_eq_of_agree_offEdge n hagree hfresh
    change σ (runN σ ζ n) = some (i, c)
    rwa [← hrun]
  · intro hζquery
    have hfresh : ∀ r ∈ runN σ ζ n, r.edge ≠ i := hσ ζ n i c hζquery
    have hrun : runN σ ζ n = runN σ ν n :=
      runN_eq_of_agree_offEdge n (fun x hx => (hagree x hx).symm) hfresh
    change σ (runN σ ζ n) = some (i, c) at hζquery
    rwa [hrun] at hζquery

/-- Every record in a finite run was appended at an earlier query step. -/
theorem exists_queryAt_of_mem_runN {σ : Tree ι} (ν : Set (ι × Bool)) :
    ∀ (n : ℕ) (r : Rec ι), r ∈ runN σ ν n →
      ∃ m < n, σ (runN σ ν m) = some (r.edge, r.cls) := by
  intro n
  induction n with
  | zero =>
      intro r hr
      simp [runN] at hr
  | succ n ih =>
      intro r hr
      rcases hc : σ (runN σ ν n) with _ | ⟨j, c⟩
      · rw [runN_succ, step_of_none hc] at hr
        obtain ⟨m, hm, hq⟩ := ih r hr
        exact ⟨m, Nat.lt_trans hm (Nat.lt_succ_self n), hq⟩
      · rw [runN_succ, step_of_some hc] at hr
        rcases List.mem_append.mp hr with hrprev | hrsingle
        · obtain ⟨m, hm, hq⟩ := ih r hrprev
          exact ⟨m, Nat.lt_trans hm (Nat.lt_succ_self n), hq⟩
        · rw [List.mem_singleton] at hrsingle
          subst r
          exact ⟨n, Nat.lt_succ_self n, hc⟩

/-- Consistency prevents a fresh query after the run has reached its finite
stabilization horizon. -/
theorem queryAt_lt_card [Fintype ι] {σ : Tree ι} (hσ : Consistent σ)
    {ν : Set (ι × Bool)} {n : ℕ} {i : ι} {c : Bool}
    (h : σ (runN σ ν n) = some (i, c)) : n < Fintype.card ι := by
  obtain ⟨m, hm, hs⟩ := exists_stable hσ ν
  by_contra hn
  have hmn : m ≤ n := hm.trans (Nat.le_of_not_gt hn)
  have hrun : runN σ ν n = runN σ ν m := runN_eq_of_stable hs n hmn
  have hnone : σ (runN σ ν m) = none := by
    rcases hc : σ (runN σ ν m) with _ | ⟨j, d⟩
    · rfl
    · have hs' := hs
      rw [step_of_some hc] at hs'
      have hl := congrArg List.length hs'
      simp at hl
  rw [hrun, hnone] at h
  simp at h

/-- Membership in Gladkov's set `S` is exactly eventual querying of the edge
with decision `true` (`"S"`). -/
theorem mem_treeSet_iff_queryEver [Fintype ι] {σ : Tree ι} (hσ : Consistent σ)
    (ν : Set (ι × Bool)) (i : ι) :
    i ∈ treeSet σ ν ↔ ∃ n : ℕ, σ (runN σ ν n) = some (i, true) := by
  constructor
  · rw [treeSet]
    rintro ⟨r, hr, hredge, hrcls⟩
    obtain ⟨m, -, hq⟩ := exists_queryAt_of_mem_runN ν _ r hr
    exact ⟨m, by simpa [hredge, hrcls] using hq⟩
  · rintro ⟨n, hq⟩
    have hn : n < Fintype.card ι := queryAt_lt_card hσ hq
    have hrnext : (⟨i, true, bit ν (i, false), bit ν (i, true)⟩ : Rec ι) ∈
        runN σ ν (n + 1) := by
      rw [runN_succ, step_of_some hq]
      simp
    rw [treeSet]
    refine ⟨⟨i, true, bit ν (i, false), bit ν (i, true)⟩, ?_, rfl, rfl⟩
    exact (prefix_runN σ ν (show n + 1 ≤ Fintype.card ι from hn)).subset hrnext

/-- Exact product mass of one prescribed bit. -/
theorem prodBernoulli_bitOf {κ : Type*} (p : κ → unitInterval) (x : κ) (b : Bool) :
    prodBernoulli p {ω | bitOf ω x = b} = wt p x b := by
  have he : Function.Injective (fun _ : Fin 1 => x) :=
    fun _ _ _ => Subsingleton.elim _ _
  have h := prodBernoulli_transcript p (fun _ : Fin 1 => x) he (fun _ => b)
  cases b <;> simpa [bitOf_eq_true, bitOf_eq_false, wt] using h

/-- Exact product mass of the two prescribed bits on copies of one edge. -/
theorem prodBernoulli_pair_bits (q : ι → unitInterval) (i : ι) (b0 b1 : Bool) :
    prodBernoulli (twoProfile q)
        {ν | bit ν (i, false) = b0 ∧ bit ν (i, true) = b1} =
      wt q i b0 * wt q i b1 := by
  have he : Function.Injective (fun b : Bool => (i, b)) := by
    intro a b hab
    exact congrArg Prod.snd hab
  have h := prodBernoulli_transcript (twoProfile q)
    (fun b : Bool => (i, b)) he (fun b => if b then b1 else b0)
  cases b0 <;> cases b1 <;>
    simpa [bit_eq_true, bit_eq_false, Fintype.prod_bool, wt, twoProfile,
      pow_two, mul_comm] using h

/-- An off-edge cylinder factors from the two fresh bits, with no division or
positivity assumption. This is the measure-theoretic form used for both fixed-
time and eventual query events below. -/
theorem prodBernoulli_inter_pair_of_offEdge [Finite ι]
    (q : ι → unitInterval) (i : ι) (b0 b1 : Bool) (E : Set (Set (ι × Bool)))
    (hE : ∀ ν, ν ∈ E ↔ spread (offEdge i) (Subtype.val ⁻¹' ν) ∈ E) :
    prodBernoulli (twoProfile q)
        {ν | ν ∈ E ∧ bit ν (i, false) = b0 ∧ bit ν (i, true) = b1} =
      prodBernoulli (twoProfile q) E * (wt q i b0 * wt q i b1) := by
  let A : Set (Set (offEdge i)) := {a | spread (offEdge i) a ∈ E}
  let B : Set (Set (onEdge i)) :=
    {a | bit (spread (onEdge i) a) (i, false) = b0 ∧
      bit (spread (onEdge i) a) (i, true) = b1}
  have hFirst :
      {ν : Set (ι × Bool) | {x : offEdge i | (x : ι × Bool) ∈ ν} ∈ A} = E := by
    ext ν
    change spread (offEdge i) (Subtype.val ⁻¹' ν) ∈ E ↔ ν ∈ E
    exact (hE ν).symm
  have hSecond :
      {ν : Set (ι × Bool) | {x : onEdge i | (x : ι × Bool) ∈ ν} ∈ B} =
        {ν | bit ν (i, false) = b0 ∧ bit ν (i, true) = b1} := by
    ext ν
    change (bit (spread (onEdge i) (Subtype.val ⁻¹' ν)) (i, false) = b0 ∧
      bit (spread (onEdge i) (Subtype.val ⁻¹' ν)) (i, true) = b1) ↔ _
    rw [spread_preimage]
    have hb0 : bit (ν ∩ onEdge i) (i, false) = bit ν (i, false) :=
      bit_congr (by simp [onEdge])
    have hb1 : bit (ν ∩ onEdge i) (i, true) = bit ν (i, true) :=
      bit_congr (by simp [onEdge])
    rw [hb0, hb1]
    rfl
  have hJoint :
      {ν : Set (ι × Bool) | {x : offEdge i | (x : ι × Bool) ∈ ν} ∈ A ∧
          {x : onEdge i | (x : ι × Bool) ∈ ν} ∈ B} =
        {ν | ν ∈ E ∧ bit ν (i, false) = b0 ∧ bit ν (i, true) = b1} := by
    ext ν
    exact and_congr (Set.ext_iff.mp hFirst ν) (Set.ext_iff.mp hSecond ν)
  have hblock := prodBernoulli_block_inter (twoProfile q)
    (offEdge i) (onEdge i) (disjoint_offEdge_onEdge i) A B
    MeasurableSet.of_discrete MeasurableSet.of_discrete
  rw [hJoint, hFirst, hSecond, prodBernoulli_pair_bits] at hblock
  exact hblock

/-- **Exact fresh-revealment identity at a fixed time.** Just before a
consistent tree queries edge `i` with class `c`, the history is independent of
the two Bernoulli bits about to be revealed at that edge. Endpoint profiles are
included. -/
theorem prodBernoulli_queryAt_inter_pair [Finite ι] {σ : Tree ι}
    (q : ι → unitInterval) (hσ : Consistent σ) (n : ℕ) (i : ι) (c b0 b1 : Bool) :
    prodBernoulli (twoProfile q)
        {ν | σ (runN σ ν n) = some (i, c) ∧
          bit ν (i, false) = b0 ∧ bit ν (i, true) = b1} =
      prodBernoulli (twoProfile q) {ν | σ (runN σ ν n) = some (i, c)} *
        (wt q i b0 * wt q i b1) := by
  apply prodBernoulli_inter_pair_of_offEdge q i b0 b1
  intro ν
  exact queryAt_spread_iff hσ ν n i c

/-- The event that `(i,c)` is eventually queried is also an off-edge cylinder. -/
theorem queryEver_spread_iff {σ : Tree ι} (hσ : Consistent σ)
    (ν : Set (ι × Bool)) (i : ι) (c : Bool) :
    (∃ n : ℕ, σ (runN σ ν n) = some (i, c)) ↔
      ∃ n : ℕ, σ (runN σ (spread (offEdge i) (Subtype.val ⁻¹' ν)) n) = some (i, c) := by
  exact exists_congr fun n => queryAt_spread_iff hσ ν n i c

/-- **Exact fresh-revealment identity for the eventual query event.** No finite
horizon is inserted in the statement; on a finite edge type all the relevant
configuration-block events are measurable. -/
theorem prodBernoulli_queryEver_inter_pair [Finite ι] {σ : Tree ι}
    (q : ι → unitInterval) (hσ : Consistent σ) (i : ι) (c b0 b1 : Bool) :
    prodBernoulli (twoProfile q)
        {ν | (∃ n : ℕ, σ (runN σ ν n) = some (i, c)) ∧
          bit ν (i, false) = b0 ∧ bit ν (i, true) = b1} =
      prodBernoulli (twoProfile q) {ν | ∃ n : ℕ, σ (runN σ ν n) = some (i, c)} *
        (wt q i b0 * wt q i b1) := by
  apply prodBernoulli_inter_pair_of_offEdge q i b0 b1
  intro ν
  exact queryEver_spread_iff hσ ν i c

/-- **Fresh revealment for membership in Gladkov's random `S`.** The event
`i ∈ treeSet` is independent of the two values revealed at `i`, with the exact
product mass on every inhomogeneous Bernoulli law. -/
theorem prodBernoulli_mem_treeSet_inter_pair [Fintype ι] {σ : Tree ι}
    (q : ι → unitInterval) (hσ : Consistent σ) (i : ι) (b0 b1 : Bool) :
    prodBernoulli (twoProfile q)
        {ν | i ∈ treeSet σ ν ∧
          bit ν (i, false) = b0 ∧ bit ν (i, true) = b1} =
      prodBernoulli (twoProfile q) {ν | i ∈ treeSet σ ν} *
        (wt q i b0 * wt q i b1) := by
  simpa only [mem_treeSet_iff_queryEver hσ] using
    (prodBernoulli_queryEver_inter_pair q hσ i true b0 b1)

/-- The one-step transcript of Gladkov's adaptive two-edge example. -/
theorem runN_twoEdgeTree_one (ν : Set (Bool × Bool)) :
    runN twoEdgeTree ν 1 =
      [⟨false, false, bit ν (false, false), bit ν (false, true)⟩] := by
  simp [runN, step, twoEdgeTree]

/-- The adaptive second query occurs exactly when the first copy of the first
edge is open. -/
theorem queryAt_twoEdgeTree_one (ν : Set (Bool × Bool)) :
    twoEdgeTree (runN twoEdgeTree ν 1) = some (true, true) ↔
      (false, false) ∈ ν := by
  rw [runN_twoEdgeTree_one]
  simp [twoEdgeTree, bit_eq_true]

/-- On the two-edge tree, eventual querying of `true` with decision `S` is the
same as its second-query event. -/
theorem queryEver_twoEdgeTree_true (ν : Set (Bool × Bool)) :
    (∃ n : ℕ, twoEdgeTree (runN twoEdgeTree ν n) = some (true, true)) ↔
      (false, false) ∈ ν := by
  constructor
  · rintro ⟨n, hn⟩
    have hlt : n < 2 := by
      simpa using (queryAt_lt_card consistent_twoEdgeTree hn)
    have hn01 : n = 0 ∨ n = 1 := by omega
    rcases hn01 with rfl | rfl
    · simp [runN, twoEdgeTree] at hn
    · exact (queryAt_twoEdgeTree_one ν).1 hn
  · intro h
    exact ⟨1, (queryAt_twoEdgeTree_one ν).2 h⟩

/-- Membership of the selected edge in the adaptive tree's `S` has the intended
first-copy-open description. -/
theorem mem_treeSet_twoEdgeTree_true (ν : Set (Bool × Bool)) :
    true ∈ treeSet twoEdgeTree ν ↔ (false, false) ∈ ν :=
  (mem_treeSet_iff_queryEver consistent_twoEdgeTree ν true).trans
    (queryEver_twoEdgeTree_true ν)

/-- Exact probability of the adaptive second-query event. -/
theorem prodBernoulli_twoEdgeTree_queryAt_one (q : Bool → unitInterval) :
    prodBernoulli (twoProfile q)
        {ν | twoEdgeTree (runN twoEdgeTree ν 1) = some (true, true)} =
      wt q false true := by
  have hset : {ν | twoEdgeTree (runN twoEdgeTree ν 1) = some (true, true)} =
      {ν | bitOf ν (false, false) = true} := by
    ext ν
    simp only [Set.mem_ofPred_eq]
    rw [queryAt_twoEdgeTree_one, bitOf_eq_true]
  rw [hset]
  simpa only [wt_twoProfile_eq] using
    (prodBernoulli_bitOf (twoProfile q) (false, false) true)

/-- Exact mass of membership in the adaptive tree's selected set `S`. -/
theorem prodBernoulli_twoEdgeTree_mem_treeSet_true (q : Bool → unitInterval) :
    prodBernoulli (twoProfile q) {ν | true ∈ treeSet twoEdgeTree ν} =
      wt q false true := by
  have hset : {ν | true ∈ treeSet twoEdgeTree ν} =
      {ν | bitOf ν (false, false) = true} := by
    ext ν
    simp only [Set.mem_ofPred_eq]
    rw [mem_treeSet_twoEdgeTree_true, bitOf_eq_true]
  rw [hset]
  simpa only [wt_twoProfile_eq] using
    (prodBernoulli_bitOf (twoProfile q) (false, false) true)

/-- The complete adaptive second-query probability, including both prescribed
fresh bits at the second edge. -/
theorem prodBernoulli_twoEdgeTree_queryAt_one_inter_pair
    (q : Bool → unitInterval) (b0 b1 : Bool) :
    prodBernoulli (twoProfile q)
        {ν | twoEdgeTree (runN twoEdgeTree ν 1) = some (true, true) ∧
          bit ν (true, false) = b0 ∧ bit ν (true, true) = b1} =
      wt q false true * (wt q true b0 * wt q true b1) := by
  rw [prodBernoulli_queryAt_inter_pair q consistent_twoEdgeTree,
    prodBernoulli_twoEdgeTree_queryAt_one]

/-- The closed-form adaptive `S`-membership/fresh-bit probability. -/
theorem prodBernoulli_twoEdgeTree_mem_treeSet_inter_pair
    (q : Bool → unitInterval) (b0 b1 : Bool) :
    prodBernoulli (twoProfile q)
        {ν | true ∈ treeSet twoEdgeTree ν ∧
          bit ν (true, false) = b0 ∧ bit ν (true, true) = b1} =
      wt q false true * (wt q true b0 * wt q true b1) := by
  rw [prodBernoulli_mem_treeSet_inter_pair q consistent_twoEdgeTree,
    prodBernoulli_twoEdgeTree_mem_treeSet_true]

/-- The adaptive `twoEdgeTree` provides a nonconstant instance of the exact
freshness identity at its second query. -/
example (q : Bool → unitInterval) (b0 b1 : Bool) :
    prodBernoulli (twoProfile q)
        {ν | twoEdgeTree (runN twoEdgeTree ν 1) = some (true, true) ∧
          bit ν (true, false) = b0 ∧ bit ν (true, true) = b1} =
      prodBernoulli (twoProfile q)
        {ν | twoEdgeTree (runN twoEdgeTree ν 1) = some (true, true)} *
        (wt q true b0 * wt q true b1) :=
  prodBernoulli_queryAt_inter_pair q consistent_twoEdgeTree 1 true true b0 b1

end PercLib.GladkovAmalgam

set_option linter.hashCommand false

#print axioms PercLib.GladkovAmalgam.runN_eq_of_agree_offEdge
#print axioms PercLib.GladkovAmalgam.queryAt_spread_iff
#print axioms PercLib.GladkovAmalgam.exists_queryAt_of_mem_runN
#print axioms PercLib.GladkovAmalgam.queryAt_lt_card
#print axioms PercLib.GladkovAmalgam.mem_treeSet_iff_queryEver
#print axioms PercLib.GladkovAmalgam.prodBernoulli_bitOf
#print axioms PercLib.GladkovAmalgam.prodBernoulli_pair_bits
#print axioms PercLib.GladkovAmalgam.prodBernoulli_inter_pair_of_offEdge
#print axioms PercLib.GladkovAmalgam.prodBernoulli_queryAt_inter_pair
#print axioms PercLib.GladkovAmalgam.queryEver_spread_iff
#print axioms PercLib.GladkovAmalgam.prodBernoulli_queryEver_inter_pair
#print axioms PercLib.GladkovAmalgam.prodBernoulli_mem_treeSet_inter_pair
#print axioms PercLib.GladkovAmalgam.runN_twoEdgeTree_one
#print axioms PercLib.GladkovAmalgam.queryAt_twoEdgeTree_one
#print axioms PercLib.GladkovAmalgam.queryEver_twoEdgeTree_true
#print axioms PercLib.GladkovAmalgam.mem_treeSet_twoEdgeTree_true
#print axioms PercLib.GladkovAmalgam.prodBernoulli_twoEdgeTree_queryAt_one
#print axioms PercLib.GladkovAmalgam.prodBernoulli_twoEdgeTree_mem_treeSet_true
#print axioms PercLib.GladkovAmalgam.prodBernoulli_twoEdgeTree_queryAt_one_inter_pair
#print axioms PercLib.GladkovAmalgam.prodBernoulli_twoEdgeTree_mem_treeSet_inter_pair
