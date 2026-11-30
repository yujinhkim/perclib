/-
Coordinator development on production revision 22cae2928f5a5f22e28640707b0082c860f61f06.
-/
module

public import PercLib.CriticalLRP.Analysis.DecisionTree.PrefixLaw
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Entropy.TranscriptKL

/-!
# Faithful query plans from nonhalting decision trees

A nonhalting `LRP.Tree.DecisionTree E` can be encoded as the halting-free `LRP.QueryPlan E`
used by the finite conditional-KL chain. This file reconstructs a lawful history from every
finite Boolean answer word and proves exact run/cylinder identities between the tree and its
encoded query plan. No finite edge set, fixed edge enumeration, or freshness premise is needed.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

namespace LRP.AdaptivePlan

open LRP.Tree

variable {E : Type*}

/-- The history forced by a Boolean answer word, using `e₀` only at impossible halting steps. -/
def wordHistory (T : DecisionTree E) (e₀ : E) : (n : ℕ) → (Fin n → Bool) → List (E × Bool)
  | 0, _ => []
  | n + 1, x =>
      let y := wordHistory T e₀ n (Fin.init x)
      y ++ [((T.step y).getD e₀, x (Fin.last n))]

@[simp] theorem wordHistory_zero (T : DecisionTree E) (e₀ : E) (x : Fin 0 → Bool) :
    wordHistory T e₀ 0 x = [] := rfl

/-- A nonhalting decision tree as a query plan. -/
def toQueryPlan (T : DecisionTree E) (e₀ : E) : QueryPlan E :=
  fun n x => (T.step (wordHistory T e₀ n x)).getD e₀

theorem wordHistory_snoc (T : DecisionTree E) (e₀ : E) {n : ℕ}
    (x : Fin n → Bool) (b : Bool) :
    wordHistory T e₀ (n + 1) (Fin.snoc x b) =
      wordHistory T e₀ n x ++ [((T.step (wordHistory T e₀ n x)).getD e₀, b)] := by
  simp [wordHistory]

theorem wordHistory_length (T : DecisionTree E) (e₀ : E) :
    ∀ (n : ℕ) (x : Fin n → Bool), (wordHistory T e₀ n x).length = n
  | 0, _ => rfl
  | n + 1, x => by
      rw [wordHistory, List.length_append, List.length_singleton, wordHistory_length]

theorem toQueryPlan_succ (T : DecisionTree E) (e₀ : E) {n : ℕ}
    (x : Fin n → Bool) :
    toQueryPlan T e₀ n x = ((T.step (wordHistory T e₀ n x)).getD e₀) := rfl

/-- Every step of the reconstructed word history is lawful for a nonhalting tree. -/
theorem lawful_wordHistory (T : DecisionTree E) (e₀ : E)
    (hT : ∀ L, T.step L ≠ none) : ∀ (n : ℕ) (x : Fin n → Bool),
      Lawful T (wordHistory T e₀ n x)
  | 0, _ => trivial
  | n + 1, x => by
      have ih := lawful_wordHistory T e₀ hT n (Fin.init x)
      have hs : T.step (wordHistory T e₀ n (Fin.init x)) =
          Option.some ((T.step (wordHistory T e₀ n (Fin.init x))).getD e₀) := by
        cases h : T.step (wordHistory T e₀ n (Fin.init x)) with
        | none => exact absurd h (hT _)
        | some e => simp
      rw [wordHistory]
      exact (lawfulFrom_append_one T [] _ _).2 ⟨ih, hs⟩

/-- A reconstructed word records exactly its own query-plan edges and answers. -/
theorem wordHistory_getElem? (T : DecisionTree E) (e₀ : E) :
    ∀ (n : ℕ) (x : Fin n → Bool) (j : Fin n),
      (wordHistory T e₀ n x)[j.val]? = some (qe (toQueryPlan T e₀) x j, x j)
  | 0, _, j => j.elim0
  | n + 1, x, j => by
      cases j using Fin.lastCases with
      | last =>
          rw [qe_last]
          change (wordHistory T e₀ (n + 1) x)[n]? =
            some ((T.step (wordHistory T e₀ n (Fin.init x))).getD e₀, x (Fin.last n))
          simp only [wordHistory]
          rw [List.getElem?_append_right (by rw [wordHistory_length]),
            wordHistory_length, Nat.sub_self]
          rfl
      | cast j' =>
          rw [qe_castSucc]
          have hk : j'.val < (wordHistory T e₀ n (Fin.init x)).length := by
            rw [wordHistory_length]
            exact j'.2
          simp only [wordHistory, Fin.val_castSucc, List.getElem?_append_left hk]
          exact wordHistory_getElem? T e₀ n (Fin.init x) j'

theorem wordHistory_getElem (T : DecisionTree E) (e₀ : E) {n : ℕ}
    (x : Fin n → Bool) (j : Fin n) :
      (wordHistory T e₀ n x)[j.val]'(by rw [wordHistory_length]; exact j.2) =
        (qe (toQueryPlan T e₀) x j, x j) := by
  have h := wordHistory_getElem? T e₀ n x j
  rw [List.getElem?_eq_getElem (by rw [wordHistory_length]; exact j.2)] at h
  exact Option.some.inj h

/-- One step of the answer-word recursion. -/
theorem ans_succ_eq_iff (σ : QueryPlan E) (u : E → Bool) {n : ℕ}
    (x : Fin n → Bool) (b : Bool) :
    ans σ u (n + 1) = Fin.snoc x b ↔ ans σ u n = x ∧ u (σ n x) = b := by
  constructor
  · intro h
    have hx : ans σ u n = x := by
      have h' := congrArg Fin.init h
      simpa [ans_succ] using h'
    refine ⟨hx, ?_⟩
    have h' := congrFun h (Fin.last n)
    simpa [ans_succ, hx] using h'
  · rintro ⟨hx, hb⟩
    rw [ans_succ, hx, hb]

/-- **The faithful nonhalting-tree/query-plan bridge at every answer word.** -/
theorem ans_eq_iff_transcript_eq_wordHistory (T : DecisionTree E) (e₀ : E)
    (hT : ∀ L, T.step L ≠ none) (u : E → Bool) :
    ∀ (n : ℕ) (x : Fin n → Bool),
      ans (toQueryPlan T e₀) u n = x ↔ transcript T u n = wordHistory T e₀ n x := by
  intro n x
  have hl := lawful_wordHistory T e₀ hT n x
  constructor
  · intro h
    have hbits : ∀ q ∈ wordHistory T e₀ n x, u q.1 = q.2 := by
      intro q hq
      obtain ⟨j, hj, rfl⟩ := (List.mem_iff_getElem).1 hq
      have hjlen : j < n := by simpa only [wordHistory_length] using hj
      have h1 := (ans_iff (toQueryPlan T e₀) x u).1 h ⟨j, hjlen⟩
      have hget := wordHistory_getElem? T e₀ n x ⟨j, hjlen⟩
      rw [List.getElem?_eq_getElem hj] at hget
      rw [Option.some.inj hget]
      exact h1
    simpa only [List.nil_append, wordHistory_length, transcript] using
      transcriptFrom_lawful T u (wordHistory T e₀ n x) [] hl hbits
  · intro h
    rw [ans_iff]
    intro j
    have hbits : ∀ q ∈ transcript T u n, u q.1 = q.2 := by
      obtain ⟨y, hy, hlaw, hb⟩ := exists_lawfulFrom_transcriptFrom T u n []
      have htr : transcript T u n = y := by
        simpa only [transcript, List.nil_append] using hy
      rw [htr]
      exact hb
    have hq : (qe (toQueryPlan T e₀) x j, x j) ∈ transcript T u n := by
      rw [h]
      exact (List.mem_iff_getElem).2 ⟨j, (by rw [wordHistory_length]; exact j.2),
        wordHistory_getElem T e₀ x j⟩
    exact hbits _ hq

/-- The word generated by an actual run is exactly its reconstructed history. -/
theorem transcript_eq_wordHistory_ans (T : DecisionTree E) (e₀ : E)
    (hT : ∀ L, T.step L ≠ none) (u : E → Bool) (n : ℕ) :
    transcript T u n = wordHistory T e₀ n (ans (toQueryPlan T e₀) u n) :=
  (ans_eq_iff_transcript_eq_wordHistory T e₀ hT u n _).1 rfl

end LRP.AdaptivePlan
