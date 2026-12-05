/-
Integrated from member packet `smx9gn1vj/m3` after coordinator source review
and independent strict compilation. The full member-relative source mapping is
retained in this batch's integration documentation. This is PARTIAL support,
not a FULL numbered-row promotion.
-/
module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I521.Defs

/-!
# Uniqueness for the I.5.21 splitting recurrences

The proof is the source's lexicographic induction on `(n,p)`.  The two potentially
borderline descents are handled explicitly.  On a singleton split the attachment
family has the same number of members but smaller degree; on a full split the
new-cluster family has the same number of members but smaller degree.  These are
exactly the two terms excluded from `𝒮′`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Finset
open scoped BigOperators

namespace PercLib.CriticalLRP.I521

/-- The three factors of a colouring reconstruct the original monomial. -/
theorem splitFactor_add_add_add {d : ℕ} (P : Monomial d) (c : Colouring P) :
    splitFactor P c 0 + splitFactor P c 1 + splitFactor P c 2 = P := by
  classical
  have hs (s : Finset (Fin P.toList.length)) :
      (∑ j ∈ s, ({P.toList.get j} : Monomial d)) = s.val.map P.toList.get := by
    simp only [Finset.sum_eq_multiset_sum]
    change (s.val.map ((fun a : Fin d → ℝ => ({a} : Monomial d)) ∘ P.toList.get)).sum = _
    rw [← Multiset.map_map]
    exact Multiset.sum_map_singleton _
  have h := Finset.sum_fiberwise
    (s := (Finset.univ : Finset (Fin P.toList.length))) (g := c)
    (f := fun j => ({P.toList.get j} : Monomial d))
  rw [Fin.sum_univ_three] at h
  have hall : (Finset.univ : Finset (Fin P.toList.length)).val.map P.toList.get = P := by
    rw [Fin.univ_val_map, List.ofFn_get]
    exact P.coe_toList
  simpa only [hs, splitFactor, hall] using h

/-- Grouping colourings by their splitting inserts exactly the source `N(S)`. -/
theorem sum_colourings_eq_sum_splitting {d : ℕ} (P : Monomial d)
    {R : Type} [CommSemiring R] (F : (Fin 3 → Monomial d) → R) :
    (∑ c : Colouring P, F (splitFactor P c)) =
      ∑ S ∈ splittingSet P, (multiplicity P S : R) * F S := by
  classical
  symm
  calc
    (∑ S ∈ splittingSet P, (multiplicity P S : R) * F S) =
        ∑ S ∈ splittingSet P,
          ∑ c ∈ Finset.univ.filter fun c : Colouring P => splitFactor P c = S, F S := by
      apply Finset.sum_congr rfl
      intro S _
      simp [multiplicity]
    _ = ∑ c : Colouring P, F (splitFactor P c) :=
      Finset.sum_fiberwise_of_maps_to'
        (s := (Finset.univ : Finset (Colouring P))) (t := splittingSet P)
        (g := splitFactor P)
        (fun c _ => Finset.mem_image_of_mem _ (Finset.mem_univ c)) F

/-- Every listed splitting is a genuine factorization. -/
theorem split_add_add_add_of_mem_splittingSet {d : ℕ} (P : Monomial d)
    {S : Fin 3 → Monomial d} (hS : S ∈ splittingSet P) :
    S 0 + S 1 + S 2 = P := by
  classical
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hS
  exact splitFactor_add_add_add P c

/-- Membership in the family splitting set is pointwise membership. -/
theorem mem_familySplittingSet {d : ℕ} {ι : Type} [Fintype ι]
    (P : ι → Monomial d) (I : Finset ι)
    (S : (i : I) → Fin 3 → Monomial d) :
    S ∈ familySplittingSet P I ↔ ∀ (i : I), S i ∈ splittingSet (P i) := by
  classical
  simp [familySplittingSet]

/-- Every listed family splitting factorizes each selected monomial. -/
theorem split_add_add_add_of_mem_familySplittingSet {d : ℕ} {ι : Type} [Fintype ι]
    (P : ι → Monomial d) {I : Finset ι}
    {S : (i : I) → Fin 3 → Monomial d} (hS : S ∈ familySplittingSet P I) (i : I) :
    S i 0 + S i 1 + S i 2 = P i :=
  split_add_add_add_of_mem_splittingSet (P i) ((mem_familySplittingSet P I S).mp hS i)

/-- Exact degree bookkeeping at every splitting. -/
theorem familyDegree_left_add_right_add_bridge {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : ι → Monomial d) (I : Finset ι)
    {S : (i : I) → Fin 3 → Monomial d} (hS : S ∈ familySplittingSet P I) :
    familyDegree (leftFamily P I S) + familyDegree (rightFamily P I S) +
      bridgeDegree P I S = familyDegree P := by
  classical
  have hi (i : I) : (S i 0).card + (S i 1).card + (S i 2).card = (P i).card := by
    rw [← Multiset.card_add, ← Multiset.card_add,
      split_add_add_add_of_mem_familySplittingSet P hS i]
  simp only [familyDegree, leftFamily, rightFamily, bridgeDegree,
    Fintype.sum_option, Multiset.card_sum]
  calc
    (∑ i : I, (S i 0).card) + (∑ i : {i // i ∉ I}, (P i).card) +
        (∑ i : I, (S i 1).card) + ∑ i : I, (S i 2).card =
      (∑ i : I, ((S i 0).card + (S i 1).card + (S i 2).card)) +
        ∑ i : {i // i ∉ I}, (P i).card := by
          simp only [Finset.sum_add_distrib]
          omega
    _ = (∑ i : I, (P i).card) + ∑ i : {i // i ∉ I}, (P i).card := by simp_rw [hi]
    _ = ∑ i, (P i).card := by
      convert Fintype.sum_subtype_add_sum_subtype
        (fun i => i ∈ I) (fun i => (P i).card) using 1
      simp only [Finset.univ_eq_attach, Nat.add_right_cancel_iff]
      have hu : (@Finset.univ I (Subtype.fintype fun i => i ∈ I)) = I.attach := by
        ext i
        simp
      rw [← hu]

/-- Cardinality of the attachment family. -/
theorem card_leftFamily {ι : Type} [Fintype ι] [DecidableEq ι] (I : Finset ι) :
    Fintype.card (Option {i // i ∉ I}) = Fintype.card ι - I.card + 1 := by
  classical
  simp [Fintype.card_subtype_compl]

/-- Cardinality of the new-cluster family. -/
theorem card_rightFamily {ι : Type} (I : Finset ι) : Fintype.card I = I.card := by
  classical
  simp

end PercLib.CriticalLRP.I521

namespace PercLib.CriticalLRP.I521

/-- The `S₀` degree at one selected monomial is dominated by the attachment degree. -/
theorem split_zero_card_le_leftDegree {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : ι → Monomial d) (I : Finset ι) (S : (i : I) → Fin 3 → Monomial d) (i : I) :
    (S i 0).card ≤ familyDegree (leftFamily P I S) := by
  classical
  have hle := Finset.single_le_sum
    (s := (Finset.univ : Finset I)) (f := fun j : I => (S j 0).card)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simp only [familyDegree, leftFamily, Fintype.sum_option, Multiset.card_sum]
  omega

/-- The `S₁` degree at one selected monomial is dominated by the new-cluster degree. -/
theorem split_one_card_le_rightDegree {d : ℕ} {ι : Type} [Fintype ι]
    (P : ι → Monomial d) (I : Finset ι) (S : (i : I) → Fin 3 → Monomial d) (i : I) :
    (S i 1).card ≤ familyDegree (rightFamily P I S) := by
  classical
  exact Finset.single_le_sum
    (s := (Finset.univ : Finset I)) (f := fun j : I => (S j 1).card)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- The `S₂` degree at one selected monomial is dominated by the bridge degree. -/
theorem split_two_card_le_bridgeDegree {d : ℕ} {ι : Type} [Fintype ι]
    (P : ι → Monomial d) (I : Finset ι) (S : (i : I) → Fin 3 → Monomial d) (i : I) :
    (S i 2).card ≤ bridgeDegree P I S := by
  classical
  exact Finset.single_le_sum
    (s := (Finset.univ : Finset I)) (f := fun j : I => (S j 2).card)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- A non-old attachment factor forces a strict drop in total degree. -/
theorem familyDegree_left_lt_of_ne {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : ι → Monomial d) (I : Finset ι)
    {S : (i : I) → Fin 3 → Monomial d} (hS : S ∈ familySplittingSet P I)
    (i : I) (hi : S i 0 ≠ P i) :
    familyDegree (leftFamily P I S) < familyDegree P := by
  have hfac := split_add_add_add_of_mem_familySplittingSet P hS i
  have hne : S i 1 + S i 2 ≠ 0 := by
    intro hz
    have hc : (S i 1).card + (S i 2).card = 0 := by
      rw [← Multiset.card_add, hz]
      rfl
    obtain ⟨hc1, hc2⟩ := Nat.add_eq_zero_iff.mp hc
    have hz1 := Multiset.card_eq_zero.mp hc1
    have hz2 := Multiset.card_eq_zero.mp hc2
    apply hi
    simpa only [hz1, hz2, add_zero] using hfac
  have hpos : 0 < (S i 1).card + (S i 2).card := by
    rw [← Multiset.card_add]
    exact Multiset.card_pos.mpr hne
  have hle := Nat.add_le_add
    (split_one_card_le_rightDegree P I S i) (split_two_card_le_bridgeDegree P I S i)
  have hdeg := familyDegree_left_add_right_add_bridge P I hS
  omega

/-- A non-new second factor forces a strict drop in total degree. -/
theorem familyDegree_right_lt_of_ne {d : ℕ} {ι : Type} [Fintype ι]
    (P : ι → Monomial d) (I : Finset ι)
    {S : (i : I) → Fin 3 → Monomial d} (hS : S ∈ familySplittingSet P I)
    (i : I) (hi : S i 1 ≠ P i) :
    familyDegree (rightFamily P I S) < familyDegree P := by
  classical
  have hfac := split_add_add_add_of_mem_familySplittingSet P hS i
  have hne : S i 0 + S i 2 ≠ 0 := by
    intro hz
    have hc : (S i 0).card + (S i 2).card = 0 := by
      rw [← Multiset.card_add, hz]
      rfl
    obtain ⟨hc0, hc2⟩ := Nat.add_eq_zero_iff.mp hc
    have hz0 := Multiset.card_eq_zero.mp hc0
    have hz2 := Multiset.card_eq_zero.mp hc2
    apply hi
    simpa only [hz0, hz2, zero_add, add_zero] using hfac
  have hpos : 0 < (S i 0).card + (S i 2).card := by
    rw [← Multiset.card_add]
    exact Multiset.card_pos.mpr hne
  have hle := Nat.add_le_add
    (split_zero_card_le_leftDegree P I S i) (split_two_card_le_bridgeDegree P I S i)
  have hdeg := familyDegree_left_add_right_add_bridge P I hS
  omega

/-- The attachment family strictly decreases in the lexicographic `(n,p)` order. -/
theorem leftFamily_lex_lt {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : ι → Monomial d) {I : Finset ι} (hI : I.Nonempty)
    {S : (i : I) → Fin 3 → Monomial d} (hS : S ∈ familySplittingSet P I)
    (hA : IsAdmissible P I S) :
    Fintype.card (Option {i // i ∉ I}) < Fintype.card ι ∨
      (Fintype.card (Option {i // i ∉ I}) = Fintype.card ι ∧
        familyDegree (leftFamily P I S) < familyDegree P) := by
  classical
  by_cases htwo : 2 ≤ I.card
  · left
    rw [card_leftFamily]
    have hle := Finset.card_le_univ I
    omega
  · right
    have hpos : 0 < I.card := Finset.card_pos.mpr hI
    have hone : I.card = 1 := by omega
    have hnot : ¬ ∀ i, S i 0 = P i := fun h => hA.2 ⟨hone, h⟩
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    constructor
    · rw [card_leftFamily]
      have hle := Finset.card_le_univ I
      omega
    · exact familyDegree_left_lt_of_ne P I hS i hi

/-- The new-cluster family strictly decreases in the lexicographic `(n,p)` order. -/
theorem rightFamily_lex_lt {d : ℕ} {ι : Type} [Fintype ι]
    (P : ι → Monomial d) {I : Finset ι}
    {S : (i : I) → Fin 3 → Monomial d} (hS : S ∈ familySplittingSet P I)
    (hA : IsAdmissible P I S) :
    Fintype.card I < Fintype.card ι ∨
      (Fintype.card I = Fintype.card ι ∧
        familyDegree (rightFamily P I S) < familyDegree P) := by
  classical
  by_cases hIfull : I = Finset.univ
  · right
    have hnot : ¬ ∀ i, S i 1 = P i := fun h => hA.1 ⟨hIfull, h⟩
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    constructor
    · rw [card_rightFamily, hIfull, Finset.card_univ]
    · exact familyDegree_right_lt_of_ne P I hS i hi
  · left
    rw [card_rightFamily]
    exact (Finset.card_lt_iff_ne_univ I).mpr hIfull

end PercLib.CriticalLRP.I521

namespace PercLib.CriticalLRP.I521

/-- **Uniqueness for (I.5.45).**  Two signed coefficient families satisfying the
stable splitting recurrence and agreeing on the source boundary agree everywhere.
No positivity, nonzero-limit, or ratio hypothesis is required. -/
theorem eq_of_stableRecurrence {d : ℕ} {α : ℝ}
    {A B : {ι : Type} → [Fintype ι] → (ι → Monomial d) → ℝ}
    {w : {ι : Type} → [Fintype ι] → (P : ι → Monomial d) →
      (I : Finset ι) → ((i : I) → Fin 3 → Monomial d) → ℝ}
    (hbase : BoundaryAgree A B) (hA : StableRecurrence d α A w)
    (hB : StableRecurrence d α B w) {ι : Type} [Fintype ι] (P : ι → Monomial d) :
    A P = B P := by
  classical
  have aux : ∀ n p : ℕ, ∀ {τ : Type} [Fintype τ] (Q : τ → Monomial d),
      Fintype.card τ = n → familyDegree Q = p → A Q = B Q := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ihn =>
      intro p
      induction p using Nat.strong_induction_on with
      | h p ihp =>
        intro τ _ Q hn hp
        by_cases hb : Fintype.card τ ≤ 1 ∨ familyDegree Q = 0
        · exact hbase Q hb
        · push Not at hb
          have hn2 : 2 ≤ Fintype.card τ := by omega
          have hp1 : 1 ≤ familyDegree Q := Nat.one_le_iff_ne_zero.mpr hb.2
          have hAQ := hA Q hn2 hp1
          have hBQ := hB Q hn2 hp1
          refine hAQ.trans (Eq.trans ?_ hBQ.symm)
          congr 1
          apply Finset.sum_congr rfl
          intro I hI
          apply Finset.sum_congr rfl
          intro S hS
          split_ifs with hcond
          · have hI' : I.Nonempty := (Finset.mem_filter.mp hI).2
            have hleft := leftFamily_lex_lt Q hI' hS hcond
            have hright := rightFamily_lex_lt Q hS hcond
            have hl : A (leftFamily Q I S) = B (leftFamily Q I S) := by
              rcases hleft with hlt | ⟨heq, hdeg⟩
              · exact ihn _ (hn ▸ hlt) _ (leftFamily Q I S) rfl rfl
              · exact ihp _ (hp ▸ hdeg) (leftFamily Q I S) (heq.trans hn) rfl
            have hr : A (rightFamily Q I S) = B (rightFamily Q I S) := by
              rcases hright with hlt | ⟨heq, hdeg⟩
              · exact ihn _ (hn ▸ hlt) _ (rightFamily Q I S) rfl rfl
              · exact ihp _ (hp ▸ hdeg) (rightFamily Q I S) (heq.trans hn) rfl
            simp only [stableTerm, hl, hr]
          · rfl
  exact aux (Fintype.card ι) (familyDegree P) P rfl rfl

end PercLib.CriticalLRP.I521

namespace PercLib.CriticalLRP.I521

/-- **Uniqueness for (I.5.46).**  The Brownian recurrence has the same unique
solution as soon as its boundary values are fixed. -/
theorem eq_of_brownianRecurrence {d : ℕ}
    {A B : {ι : Type} → [Fintype ι] → (ι → Monomial d) → ℝ}
    {w : {ι : Type} → [Fintype ι] → (P : ι → Monomial d) →
      (I : Finset ι) → ((i : I) → Fin 3 → Monomial d) → ℝ}
    (hbase : BoundaryAgree A B) (hA : BrownianRecurrence d A w)
    (hB : BrownianRecurrence d B w) {ι : Type} [Fintype ι] (P : ι → Monomial d) :
    A P = B P := by
  classical
  have aux : ∀ n p : ℕ, ∀ {τ : Type} [Fintype τ] (Q : τ → Monomial d),
      Fintype.card τ = n → familyDegree Q = p → A Q = B Q := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ihn =>
      intro p
      induction p using Nat.strong_induction_on with
      | h p ihp =>
        intro τ _ Q hn hp
        by_cases hb : Fintype.card τ ≤ 1 ∨ familyDegree Q = 0
        · exact hbase Q hb
        · push Not at hb
          have hn2 : 2 ≤ Fintype.card τ := by omega
          have hp1 : 1 ≤ familyDegree Q := Nat.one_le_iff_ne_zero.mpr hb.2
          have hAQ := hA Q hn2 hp1
          have hBQ := hB Q hn2 hp1
          refine hAQ.trans (Eq.trans ?_ hBQ.symm)
          congr 1
          apply Finset.sum_congr rfl
          intro I hI
          apply Finset.sum_congr rfl
          intro S hS
          split_ifs with hcond
          · have hI' : I.Nonempty := (Finset.mem_filter.mp hI).2
            have hleft := leftFamily_lex_lt Q hI' hS hcond.1
            have hright := rightFamily_lex_lt Q hS hcond.1
            have hl : A (leftFamily Q I S) = B (leftFamily Q I S) := by
              rcases hleft with hlt | ⟨heq, hdeg⟩
              · exact ihn _ (hn ▸ hlt) _ (leftFamily Q I S) rfl rfl
              · exact ihp _ (hp ▸ hdeg) (leftFamily Q I S) (heq.trans hn) rfl
            have hr : A (rightFamily Q I S) = B (rightFamily Q I S) := by
              rcases hright with hlt | ⟨heq, hdeg⟩
              · exact ihn _ (hn ▸ hlt) _ (rightFamily Q I S) rfl rfl
              · exact ihp _ (hp ▸ hdeg) (rightFamily Q I S) (heq.trans hn) rfl
            simp only [stableTerm, hl, hr]
          · rfl
  exact aux (Fintype.card ι) (familyDegree P) P rfl rfl

end PercLib.CriticalLRP.I521

namespace PercLib.CriticalLRP.I521

/-- The splitting multiplicities account for all `3^p` occurrence colourings. -/
theorem sum_multiplicity {d : ℕ} (P : Monomial d) :
    ∑ S ∈ splittingSet P, multiplicity P S = 3 ^ P.card := by
  classical
  have h := sum_colourings_eq_sum_splitting P (R := ℕ) (fun _ => 1)
  simpa using h.symm

end PercLib.CriticalLRP.I521
