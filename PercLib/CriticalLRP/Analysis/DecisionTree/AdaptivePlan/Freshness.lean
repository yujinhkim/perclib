/-
Coordinator development on production revision 22cae2928f5a5f22e28640707b0082c860f61f06.
-/
module

public import PercLib.CriticalLRP.Analysis.DecisionTree.AdaptivePlan.QueryPlan

/-!
# Freshness and canonical edge membership of faithful query plans
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

namespace LRP.AdaptivePlan

open LRP.Tree LRP.Window

variable {V : Type*} [Countable V]

omit [Countable V] in
/-- Reconstructed query edges are distinct for a nonhalting, nonrepeating tree. -/
theorem query_injective (T : DecisionTree (Sym2 V)) (e₀ : Sym2 V)
    (hT : ∀ L, T.step L ≠ none) (hNR : NonRepeating T)
    {n : ℕ} (x : Fin n → Bool) : Function.Injective (qe (toQueryPlan T e₀) x) := by
  intro j j' h
  have hn := lawful_nodup T hNR (wordHistory T e₀ n x)
    (lawful_wordHistory T e₀ hT n x)
  have hi : j.val < (List.map Prod.fst (wordHistory T e₀ n x)).length := by
    simpa only [List.length_map, wordHistory_length] using j.2
  have hj : j'.val < (List.map Prod.fst (wordHistory T e₀ n x)).length := by
    simpa only [List.length_map, wordHistory_length] using j'.2
  apply Fin.ext
  apply (List.Nodup.getElem_inj hn (hi := hi) (hj := hj)).1
  simp only [List.getElem_map, wordHistory_getElem]
  exact h

omit [Countable V] in
/-- The faithful plan satisfies the original `QueryPlan.Fresh` interface. -/
theorem fresh_toQueryPlan (T : DecisionTree (Sym2 V)) (e₀ : Sym2 V)
    (hT : ∀ L, T.step L ≠ none) (hNR : NonRepeating T) (n : ℕ) :
    Fresh (toQueryPlan T e₀) n := by
  intro i hi x j he
  have hnot := hNR (wordHistory T e₀ i x) (toQueryPlan T e₀ i x)
  have hs : T.step (wordHistory T e₀ i x) = some (toQueryPlan T e₀ i x) := by
    cases hstep : T.step (wordHistory T e₀ i x) with
    | none => exact absurd hstep (hT _)
    | some e => simp [toQueryPlan, hstep]
  specialize hnot hs
  have hm : (wordHistory T e₀ i x)[j.val]'(by rw [wordHistory_length]; exact j.2) ∈
      wordHistory T e₀ i x := List.getElem_mem _
  have hfresh := hnot _ hm
  simp only [wordHistory_getElem] at hfresh
  exact hfresh he.symm

omit [Countable V] in
/-- The canonical membership event of the reconstructed queries. -/
theorem mem_transcript_iff_exists_query (T : DecisionTree (Sym2 V)) (e₀ : Sym2 V)
    (hT : ∀ L, T.step L ≠ none) (ω : PercLib.CriticalLRP.Config V) (e : Sym2 V) (k : ℕ) :
    e ∈ (transcript T (bitOf ω) k).map Prod.fst ↔
      ∃ j : Fin k, qe (toQueryPlan T e₀) (ans (toQueryPlan T e₀) (bitOf ω) k) j = e := by
  rw [transcript_eq_wordHistory_ans T e₀ hT (bitOf ω) k]
  constructor
  · intro hm
    obtain ⟨q, hq, he⟩ := List.mem_map.1 hm
    obtain ⟨j, hj, rfl⟩ := (List.mem_iff_getElem).1 hq
    have hjlen : j < k := by simpa only [wordHistory_length] using hj
    refine ⟨⟨j, hjlen⟩, ?_⟩
    have hg := wordHistory_getElem? T e₀ k (ans (toQueryPlan T e₀) (bitOf ω) k) ⟨j, hjlen⟩
    rw [List.getElem?_eq_getElem hj] at hg
    rw [Option.some.inj hg] at he
    exact he
  · rintro ⟨j, rfl⟩
    have hm : (wordHistory T e₀ k (ans (toQueryPlan T e₀) (bitOf ω) k))[
        j.val]'(by rw [wordHistory_length]; exact j.2) ∈
        wordHistory T e₀ k (ans (toQueryPlan T e₀) (bitOf ω) k) := List.getElem_mem _
    have h := List.mem_map_of_mem (f := Prod.fst) hm
    simpa only [wordHistory_getElem] using h

omit [Countable V] in
/-- `Fresh` implies the exact injection theorem from the finite query-plan API. -/
theorem qe_inj_faithful (T : DecisionTree (Sym2 V)) (e₀ : Sym2 V)
    (hT : ∀ L, T.step L ≠ none) (hNR : NonRepeating T) {n : ℕ}
    (x : Fin n → Bool) {j j' : Fin n} (h : qe (toQueryPlan T e₀) x j =
      qe (toQueryPlan T e₀) x j') : j = j' := by
  have hf := fresh_toQueryPlan T e₀ hT hNR n
  exact qe_inj (σ := toQueryPlan T e₀) hf le_rfl x j j' h

#print axioms LRP.AdaptivePlan.query_injective
#print axioms LRP.AdaptivePlan.fresh_toQueryPlan
#print axioms LRP.AdaptivePlan.mem_transcript_iff_exists_query

end LRP.AdaptivePlan
