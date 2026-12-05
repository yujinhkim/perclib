module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic

/-!
Migration source: `.ultramath/smx743hoa/m2/Defs.lean/Basic.lean` (accepted source-model scope).
Integration base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480.
-/

open scoped BigOperators

set_option autoImplicit false

@[expose] public section

namespace BKCompatible

/-- A three-colouring with all three colour classes nonempty.  Its fibres are the
three parts of a partition of the vertex type. -/
def ThreePartition (Y : Type*) := {p : Y → Fin 3 // Function.Surjective p}

/-- Burton--Keane compatibility: two parts of `q` lie in one part of `p`.
The contrapositive also says that two parts of `p` lie in one part of `q`. -/
def Compatible {Y : Type*} (p q : Y → Fin 3) : Prop :=
  ∃ i j : Fin 3, ∀ y, q y ≠ j → p y = i

theorem Compatible.symm {Y : Type*} {p q : Y → Fin 3}
    (h : Compatible p q) : Compatible q p := by
  obtain ⟨i, j, h⟩ := h
  exact ⟨j, i, fun y hy => by_contra fun hq => hy (h y hq)⟩

/-- Chosen distinguished parts for a compatible ordered pair. -/
noncomputable def specialIndices {Y : Type*}
    (p q : ThreePartition Y) : Fin 3 × Fin 3 := by
  classical
  exact if h : Compatible p.1 q.1 then
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  else (0, 0)

theorem specialIndices_spec {Y : Type*} (p q : ThreePartition Y)
    (h : Compatible p.1 q.1) (y : Y)
    (hy : q.1 y ≠ (specialIndices p q).2) :
    p.1 y = (specialIndices p q).1 := by
  classical
  have hs : specialIndices p q =
      (Classical.choose h, Classical.choose (Classical.choose_spec h)) := by
    simp [specialIndices, h]
  rw [hs] at hy ⊢
  exact Classical.choose_spec (Classical.choose_spec h) y hy

/-- All the elements outside the distinguished part of `p` have the
distinguished colour of `q`. -/
theorem specialIndices_spec' {Y : Type*} (p q : ThreePartition Y)
    (h : Compatible p.1 q.1) (y : Y)
    (hy : p.1 y ≠ (specialIndices p q).1) :
    q.1 y = (specialIndices p q).2 := by
  by_contra hq
  exact hy (specialIndices_spec p q h y hq)

end BKCompatible

namespace BKCompatible

/-- Compatibility of every pair of *distinct* members of a finite family.
Excluding equality is essential: a surjective three-colouring is not
compatible with itself. -/
def PairwiseCompatible {Y : Type*} (F : Finset (ThreePartition Y)) : Prop :=
  ∀ p ∈ F, ∀ q ∈ F, p ≠ q → Compatible p.1 q.1

end BKCompatible

namespace BKCompatible

theorem exists_colour_ne_two (i j : Fin 3) :
    ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact ⟨0, by decide⟩
    | exact ⟨1, by decide⟩
    | exact ⟨2, by decide⟩

/-- Compatibility is irreflexive on genuine three-partitions. -/
theorem Compatible.not_self {Y : Type*} (p : ThreePartition Y) :
    ¬ Compatible p.1 p.1 := by
  rintro ⟨i, j, h⟩
  obtain ⟨k, hki, hkj⟩ := exists_colour_ne_two i j
  obtain ⟨y, hy⟩ := p.2 k
  exact hki (hy.symm.trans (h y (hy.symm ▸ hkj)))

end BKCompatible



open scoped BigOperators

set_option autoImplicit false

@[expose] public section

namespace BKCompatible

/-- The fibres of a three-partition partition its domain into their three
cardinalities. -/
theorem card_eq_sum_card_fibre {Y : Type*} [Fintype Y]
    (p : ThreePartition Y) :
    Fintype.card Y = ∑ i, Fintype.card {y : Y // p.1 y = i} := by
  classical
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv p.1), Fintype.card_sigma]

theorem card_fibre_pos {Y : Type*} [Fintype Y]
    (p : ThreePartition Y) (i : Fin 3) :
    0 < Fintype.card {y : Y // p.1 y = i} := by
  obtain ⟨y, hy⟩ := p.2 i
  exact Fintype.card_pos_iff.mpr ⟨⟨y, hy⟩⟩

theorem card_fibre_add_two_le {Y : Type*} [Fintype Y]
    (p : ThreePartition Y) (i : Fin 3) :
    Fintype.card {y : Y // p.1 y = i} + 2 ≤ Fintype.card Y := by
  have hsum := card_eq_sum_card_fibre p
  have hpos := card_fibre_pos p
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  simp only [Fin.sum_univ_three] at hsum
  fin_cases i
  · change Fintype.card {y : Y // p.1 y = 0} + 2 ≤ Fintype.card Y
    omega
  · change Fintype.card {y : Y // p.1 y = 1} + 2 ≤ Fintype.card Y
    omega
  · change Fintype.card {y : Y // p.1 y = 2} + 2 ≤ Fintype.card Y
    omega

/-- There is a colour different from any prescribed colour of `Fin 3`. -/
theorem exists_colour_ne (i : Fin 3) : ∃ j : Fin 3, j ≠ i := by
  fin_cases i
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩

/-- Restrict a partition to one distinguished part of `p`, adding one dummy
point for everything outside that part. -/
noncomputable def restrictColouring {Y : Type*}
    (p q : ThreePartition Y) (i : Fin 3) :
    Option {y : Y // p.1 y = i} → Fin 3
  | none => (specialIndices p q).2
  | some y => q.1 y.1

theorem restrictColouring_surjective {Y : Type*}
    (p q : ThreePartition Y) (i : Fin 3)
    (hcompat : Compatible p.1 q.1)
    (hi : (specialIndices p q).1 = i) :
    Function.Surjective (restrictColouring p q i) := by
  intro k
  by_cases hk : k = (specialIndices p q).2
  · subst k
    exact ⟨none, rfl⟩
  · obtain ⟨y, hy⟩ := q.2 k
    have hpy : p.1 y = i := by
      rw [← hi]
      exact specialIndices_spec p q hcompat y (hy.symm ▸ hk)
    exact ⟨some ⟨y, hpy⟩, hy⟩

/-- The group of partitions other than `p` whose two nondistinguished parts
are contained in part `i` of `p`. -/
noncomputable def group {Y : Type*} [DecidableEq (ThreePartition Y)]
    (F : Finset (ThreePartition Y)) (p : ThreePartition Y) (i : Fin 3) :
    Finset (ThreePartition Y) :=
  (F.erase p).filter (fun q => (specialIndices p q).1 = i)

/-- Restriction is injective on one group: the dummy point records the common
colour outside the part, and the original points record all other values. -/
theorem restrictColouring_injective_on_group {Y : Type*}
    [DecidableEq (ThreePartition Y)]
    (F : Finset (ThreePartition Y)) (p : ThreePartition Y) (hp : p ∈ F)
    (hF : PairwiseCompatible F)
    (i : Fin 3) : Set.InjOn
      (fun q => restrictColouring p q i) (group F p i) := by
  intro q hq r hr hqr
  simp only [Finset.mem_coe, group, Finset.mem_filter, Finset.mem_erase] at hq hr
  have hpq : Compatible p.1 q.1 := hF p hp q hq.1.2 hq.1.1.symm
  have hpr : Compatible p.1 r.1 := hF p hp r hr.1.2 hr.1.1.symm
  have hnone := congrFun hqr none
  simp only [restrictColouring] at hnone
  apply Subtype.ext
  funext y
  by_cases hy : p.1 y = i
  · exact congrFun hqr (some ⟨y, hy⟩)
  · have hq' : p.1 y ≠ (specialIndices p q).1 := by rwa [hq.2]
    have hr' : p.1 y ≠ (specialIndices p r).1 := by rwa [hr.2]
    rw [specialIndices_spec' p q hpq y hq', specialIndices_spec' p r hpr y hr', hnone]

/-- The restricted colourings again form a compatible family. -/
theorem restrictColouring_compatible_on_group {Y : Type*}
    [DecidableEq (ThreePartition Y)]
    (F : Finset (ThreePartition Y)) (p : ThreePartition Y) (hp : p ∈ F)
    (hF : PairwiseCompatible F)
    (i : Fin 3) {q r : ThreePartition Y}
    (hq : q ∈ group F p i) (hr : r ∈ group F p i) (hne : q ≠ r) :
    Compatible (restrictColouring p q i) (restrictColouring p r i) := by
  simp only [group, Finset.mem_filter, Finset.mem_erase] at hq hr
  have hpq : Compatible p.1 q.1 := hF p hp q hq.1.2 hq.1.1.symm
  have hpr : Compatible p.1 r.1 := hF p hp r hr.1.2 hr.1.1.symm
  have hqr : Compatible q.1 r.1 := hF q hq.1.2 r hr.1.2 hne
  refine ⟨(specialIndices q r).1, (specialIndices q r).2, ?_⟩
  intro z hz
  cases z with
  | some y =>
      exact specialIndices_spec q r hqr y.1 hz
  | none =>
      simp only [restrictColouring] at hz ⊢
      obtain ⟨k, hk⟩ := exists_colour_ne i
      obtain ⟨y, hy⟩ := p.2 k
      have hpy : p.1 y ≠ i := hy ▸ hk
      have hqy : q.1 y = (specialIndices p q).2 := by
        apply specialIndices_spec' p q hpq y
        rwa [hq.2]
      have hry : r.1 y = (specialIndices p r).2 := by
        apply specialIndices_spec' p r hpr y
        rwa [hr.2]
      have hne : r.1 y ≠ (specialIndices q r).2 := by rwa [hry]
      have := specialIndices_spec q r hqr y hne
      rwa [hqy] at this

/-- **Burton--Keane compatible three-partition bound.**  A nonempty pairwise
compatible family of three-partitions of a finite `n`-element type has at most
`n - 2` members, stated without natural-number subtraction. -/
theorem card_compatible_partitions_aux (n : ℕ) {Y : Type*} [Fintype Y]
    (hcard : Fintype.card Y = n) (F : Finset (ThreePartition Y))
    (hF : PairwiseCompatible F) :
    F.card + 2 ≤ n ∨ F = ∅ := by
  classical
  induction n using Nat.strong_induction_on generalizing Y with
  | h n ih =>
    cases n with
    | zero =>
      by_cases hne : F.Nonempty
      · obtain ⟨p, hp⟩ := hne
        have := Fintype.card_le_of_surjective p.1 p.2
        simp [hcard] at this
      · exact Or.inr (Finset.not_nonempty_iff_eq_empty.mp hne)
    | succ n =>
      by_cases hne : F.Nonempty
      swap
      · exact Or.inr (Finset.not_nonempty_iff_eq_empty.mp hne)
      apply Or.inl
      obtain ⟨p, hp⟩ := hne
      let G : Fin 3 → Finset (ThreePartition Y) := fun i => group F p i
      have hcardG : (F.erase p).card = ∑ i, (G i).card := by
        exact Finset.card_eq_sum_card_fiberwise (fun q hq => Finset.mem_univ _)
      have hbound (i : Fin 3) :
          (G i).card + 2 ≤ Fintype.card {y : Y // p.1 y = i} + 1 := by
        let R : ↥(G i) → ThreePartition (Option {y : Y // p.1 y = i}) := fun q =>
          have hq : q.1 ∈ group F p i := q.2
          have hq' := (Finset.mem_filter.mp hq)
          have hqmem := Finset.mem_erase.mp hq'.1
          have hpq : Compatible p.1 q.1.1 := hF p hp q.1 hqmem.2 hqmem.1.symm
          ⟨restrictColouring p q.1 i,
            restrictColouring_surjective p q.1 i hpq hq'.2⟩
        let F' : Finset (ThreePartition (Option {y : Y // p.1 y = i})) :=
          Finset.univ.image R
        have hinj : Function.Injective R := by
          intro q r hqr
          apply Subtype.ext
          have hq : q.1 ∈ group F p i := q.2
          have hr : r.1 ∈ group F p i := r.2
          apply restrictColouring_injective_on_group F p hp hF i hq hr
          exact congrArg Subtype.val hqr
        have hcard' : F'.card = (G i).card := by
          change (Finset.univ.image R).card = (G i).card
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
            Fintype.card_coe]
        have hF' : PairwiseCompatible F' := by
          intro a ha b hb hab
          simp only [F', Finset.mem_image] at ha hb
          obtain ⟨q, -, rfl⟩ := ha
          obtain ⟨r, -, rfl⟩ := hb
          have hq : q.1 ∈ group F p i := q.2
          have hr : r.1 ∈ group F p i := r.2
          have hne : q ≠ r := by
            intro h
            exact hab (congrArg R h)
          exact restrictColouring_compatible_on_group F p hp hF i hq hr
            (fun h => hne (Subtype.ext h))
        have hlt : Fintype.card (Option {y : Y // p.1 y = i}) < n + 1 := by
          simp only [Fintype.card_option]
          have := card_fibre_add_two_le p i
          omega
        have hrec := ih _ hlt (Y := Option {y : Y // p.1 y = i}) rfl F' hF'
        rw [hcard'] at hrec
        rcases hrec with hrec | hempty
        · simpa using hrec
        · have hz : (G i).card = 0 := by rw [← hcard', hempty, Finset.card_empty]
          have := card_fibre_pos p i
          omega
      have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hbound i)
      have hfibres := card_eq_sum_card_fibre p
      simp only [Fin.sum_univ_three] at hcardG hsum hfibres
      have hferase := Finset.card_erase_add_one hp
      simp only [G] at hcardG hsum
      omega

/-- A pairwise compatible family of three-partitions has no more members than
the underlying finite set.  This is the form needed for the boundary charge. -/
theorem card_compatible_partitions_le {Y : Type*} [Fintype Y]
    (F : Finset (ThreePartition Y))
    (hF : PairwiseCompatible F) :
    F.card ≤ Fintype.card Y := by
  rcases card_compatible_partitions_aux (Fintype.card Y) rfl F hF with h | h
  · omega
  · simp [h]

end BKCompatible
