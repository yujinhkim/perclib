module

public import PercLib.CriticalLRP.Analysis.DecisionTree.ExactInterface

/-!
# The finite-prefix identity as a single list equation

`Interface.seq_reads_history` and `Interface.seq_eq_none_of_halted` give the identity entry by
entry.  This file packages the first `k` answers into one list, `ansPrefix T u k`, and proves the
single equation

`ansPrefix T u k = (transcript T u k).map (some ∘ Prod.snd) ++ List.replicate (k - len) none`

where `len = (transcript T u k).length`.  The left factor is the canonical finite history; the
right factor is exactly the padding produced by halting, and it is empty precisely when the tree has
not halted by step `k`.  In particular a nonhalting tree satisfies the *unpadded* identity, and a
tree that halts at step `j ≤ k` satisfies it with `k - j` trailing `none`s.

The list form is then converted back into the pointwise form and used to identify the answer-prefix
event with the canonical transcript cylinder at depth `x.length`.
-/

set_option autoImplicit false
@[expose] public section

namespace LRP.ClusterReplay.AdaptiveSequence
namespace ExactPrefix

open LRP.Tree

variable {E : Type*}

/-- The first `k` answers of the adaptive answer stream, as a list. -/
def ansPrefix (T : DecisionTree E) (u : E → Bool) (k : ℕ) : List (Option Bool) :=
  List.ofFn fun i : Fin k => seq T u i

/-- One more answer appends one more entry. -/
theorem ansPrefix_succ (T : DecisionTree E) (u : E → Bool) (k : ℕ) :
    ansPrefix T u (k + 1) = ansPrefix T u k ++ [seq T u k] := by
  rw [ansPrefix, List.ofFn_succ', List.concat_eq_append, ansPrefix]
  rfl

/-- **The exact finite-prefix identity, as one equation.**  The first `k` answers are the entries of
the canonical finite history at time `k`, followed by `none` exactly where that history has already
stopped growing. -/
theorem ansPrefix_eq (T : DecisionTree E) (u : E → Bool) :
    ∀ k : ℕ, ansPrefix T u k =
      (transcript T u k).map (fun q => some q.2) ++
        List.replicate (k - (transcript T u k).length) none
  | 0 => by simp [ansPrefix, transcript_zero]
  | k + 1 => by
      rw [ansPrefix_succ, ansPrefix_eq T u k]
      rcases hs : T.step (transcript T u k) with _ | e
      · rw [(seq_eq_none_iff T u k).2 hs, transcript_succ_none T u k hs]
        have hlen : (transcript T u k).length ≤ k := transcript_length_le T u k
        rw [show k + 1 - (transcript T u k).length
            = (k - (transcript T u k).length) + 1 by omega, List.replicate_succ',
          List.append_assoc]
      · rw [seq_of_step_some T u hs, transcript_succ_some T u k e hs]
        have hlen : (transcript T u k).length = k := length_transcript_of_step_some T u hs
        rw [List.map_append, List.map_cons, List.map_nil, List.length_append,
          List.length_singleton, Nat.add_sub_add_right, hlen, Nat.sub_self,
          List.replicate_zero, List.append_nil, List.append_nil]

/-- The padded list equation is the pointwise one: at each position the answer is the entry of the
history, and past the end of the history it is `none`. -/
theorem ansPrefix_eq_iff (T : DecisionTree E) (u : E → Bool) {k : ℕ}
    {x : List (E × Bool)} (hk : x.length = k) :
    ansPrefix T u k = x.map (fun q => some q.2) ↔
      ∀ i, i < x.length → seq T u i = (x[i]?).map Prod.snd := by
  subst hk
  have hof : ∀ i, i < x.length →
      (ansPrefix T u x.length)[i]? = some (seq T u i) := by
    intro i hi
    rw [ansPrefix, List.getElem?_eq_getElem (by simpa using hi), List.getElem_ofFn]
  constructor
  · intro h i hi
    have h0 : some (seq T u i) = (x.map (fun q => some q.2))[i]? := by
      rw [← hof i hi, h]
    rw [List.getElem?_map] at h0
    cases hx : x[i]? with
    | none => rw [List.getElem?_eq_none_iff] at hx; omega
    | some q =>
        rw [hx] at h0
        simpa using Option.some.inj h0
  · intro h
    refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_map]
    by_cases hi : i < x.length
    · rw [hof i hi, h i hi]
      cases hx : x[i]? with
      | none => rw [List.getElem?_eq_none_iff] at hx; omega
      | some q => rfl
    · rw [List.getElem?_eq_none (by simpa [ansPrefix] using Nat.le_of_not_lt hi),
        List.getElem?_eq_none (Nat.le_of_not_lt hi)]
      rfl

set_option linter.hashCommand false in
#print axioms ansPrefix_eq
set_option linter.hashCommand false in
#print axioms ansPrefix_eq_iff

end ExactPrefix
end LRP.ClusterReplay.AdaptiveSequence
