/-
Integrated from member packet `smx9gn1vj/m3` after coordinator source review
and independent strict compilation. The full member-relative source mapping is
retained in this batch's integration documentation. This is PARTIAL support,
not a FULL numbered-row promotion.
-/
module

public import Mathlib

/-!
# Splitting recurrences for Theorem I.5.21

This file defines the finite ordered-splitting algebra used in displays (I.5.45)
and (I.5.46) of Hutchcroft, *Critical long-range percolation I*.  A monomial is
represented by a multiset of linear directions.  A `toList` representative is used
only to index occurrences when defining colourings and their multiplicities; all
factors and all coefficient families are again multisets.

The coefficient recurrences below are definitions of an interface, not proofs that
percolation moments or tree integrals satisfy that interface.  The theorems proving
uniqueness of their solution are in `I521.Basic`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Finset
open scoped BigOperators

namespace PercLib.CriticalLRP.I521

/-- A source monomial as the multiset of its linear factors. -/
abbrev Monomial (d : ℕ) := Multiset (Fin d → ℝ)

/-- Total degree of a finite family of monomials. -/
def familyDegree {d : ℕ} {ι : Type} [Fintype ι] (P : ι → Monomial d) : ℕ :=
  ∑ i, (P i).card

/-- An ordered three-colouring of the occurrences in a monomial. -/
abbrev Colouring {d : ℕ} (P : Monomial d) : Type := Fin P.toList.length → Fin 3

/-- The factor selected by one colour. -/
def splitFactor {d : ℕ} (P : Monomial d) (c : Colouring P) (k : Fin 3) : Monomial d :=
  (Finset.univ.filter fun j => c j = k).val.map (fun j => P.toList.get j)

/-- Distinct ordered splittings. -/
def splittingSet {d : ℕ} (P : Monomial d) :
    Finset (Fin 3 → Monomial d) :=
  Finset.univ.image (splitFactor P)

/-- The exact `N(S)` multiplicity of an ordered splitting. -/
def multiplicity {d : ℕ} (P : Monomial d) (S : Fin 3 → Monomial d) : ℕ :=
  (Finset.univ.filter fun c : Colouring P => splitFactor P c = S).card

/-- One splitting for each monomial in a subset `I`. -/
def familySplittingSet {d : ℕ} {ι : Type} [Fintype ι]
    (P : ι → Monomial d) (I : Finset ι) :
    Finset ((i : I) → Fin 3 → Monomial d) := by
  classical
  exact Fintype.piFinset fun i => splittingSet (P i)

/-- Product of the exact splitting multiplicities. -/
def familyMultiplicity {d : ℕ} {ι : Type} [Fintype ι]
    (P : ι → Monomial d) (I : Finset ι)
    (S : (i : I) → Fin 3 → Monomial d) : ℕ :=
  ∏ i : I, multiplicity (P i) (S i)

/-- The first (attachment) family.  Its last member is the product of all `S₀`
factors, represented by the sum of their multisets. -/
def leftFamily {d : ℕ} {ι : Type} [Fintype ι]
    (P : ι → Monomial d) (I : Finset ι)
    (S : (i : I) → Fin 3 → Monomial d) : Option {i // i ∉ I} → Monomial d
  | none => ∑ i : I, S i 0
  | some i => P i

/-- The second (new-cluster) family. -/
def rightFamily {d : ℕ} {ι : Type} [Fintype ι]
    (_P : ι → Monomial d) (I : Finset ι)
    (S : (i : I) → Fin 3 → Monomial d) : I → Monomial d :=
  fun i => S i 1

/-- Total degree on the ball, called `q(S)` in the source. -/
def bridgeDegree {d : ℕ} {ι : Type} [Fintype ι]
    (_P : ι → Monomial d) (I : Finset ι)
    (S : (i : I) → Fin 3 → Monomial d) : ℕ :=
  ∑ i : I, (S i 2).card

/-- The full new-cluster splitting and the singleton old-attachment splitting are
precisely the `n+1` terms removed from `𝒮′` in (I.5.44). -/
def IsAdmissible {d : ℕ} {ι : Type} [Fintype ι]
    (P : ι → Monomial d) (I : Finset ι)
    (S : (i : I) → Fin 3 → Monomial d) : Prop :=
  ¬ (I = Finset.univ ∧ ∀ i, S i 1 = P i) ∧
    ¬ (I.card = 1 ∧ ∀ i, S i 0 = P i)

/-- One nonzero stable-regime splitting term. -/
def stableTerm {d : ℕ} {ι : Type} [Fintype ι]
    (A : {τ : Type} → [Fintype τ] → (τ → Monomial d) → ℝ)
    (w : {τ : Type} → [Fintype τ] → (P : τ → Monomial d) →
      (I : Finset τ) → ((i : I) → Fin 3 → Monomial d) → ℝ)
    (P : ι → Monomial d) (I : Finset ι)
    (S : (i : I) → Fin 3 → Monomial d) : ℝ := by
  classical
  exact (familyMultiplicity P I S : ℝ) * A (leftFamily P I S) *
    A (rightFamily P I S) * w P I S

/-- Interface for recurrence (I.5.45), valid in the induction regime `n ≥ 2`,
`p ≥ 1`. -/
def StableRecurrence (d : ℕ) (α : ℝ)
    (A : {ι : Type} → [Fintype ι] → (ι → Monomial d) → ℝ)
    (w : {ι : Type} → [Fintype ι] → (P : ι → Monomial d) →
      (I : Finset ι) → ((i : I) → Fin 3 → Monomial d) → ℝ) : Prop := by
  classical
  exact ∀ {ι : Type} [Fintype ι] (P : ι → Monomial d),
    2 ≤ Fintype.card ι → 1 ≤ familyDegree P →
    A P = (α / ((familyDegree P : ℝ) + ((Fintype.card ι : ℝ) - 2) * α)) *
      ∑ I ∈ Finset.univ.filter (fun I : Finset ι => I.Nonempty),
        ∑ S ∈ familySplittingSet P I,
          if IsAdmissible P I S then stableTerm A w P I S else 0

/-- Interface for recurrence (I.5.46).  The extra condition is exactly
`q(S)=0`; the arbitrary ball weight specializes to `1` under the source's
volume-one-ball convention. -/
def BrownianRecurrence (d : ℕ)
    (A : {ι : Type} → [Fintype ι] → (ι → Monomial d) → ℝ)
    (w : {ι : Type} → [Fintype ι] → (P : ι → Monomial d) →
      (I : Finset ι) → ((i : I) → Fin 3 → Monomial d) → ℝ) : Prop := by
  classical
  exact ∀ {ι : Type} [Fintype ι] (P : ι → Monomial d),
    2 ≤ Fintype.card ι → 1 ≤ familyDegree P →
    A P = (1 / ((familyDegree P : ℝ) / 2 + ((Fintype.card ι : ℝ) - 2))) *
      ∑ I ∈ Finset.univ.filter (fun I : Finset ι => I.Nonempty),
        ∑ S ∈ familySplittingSet P I,
          if IsAdmissible P I S ∧ bridgeDegree P I S = 0 then
            stableTerm A w P I S else 0

/-- Equality on the two boundary families used by the double induction. -/
def BoundaryAgree {d : ℕ}
    (A B : {ι : Type} → [Fintype ι] → (ι → Monomial d) → ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (P : ι → Monomial d),
    Fintype.card ι ≤ 1 ∨ familyDegree P = 0 → A P = B P

end PercLib.CriticalLRP.I521
