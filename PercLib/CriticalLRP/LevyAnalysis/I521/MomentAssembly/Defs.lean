module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I521.Basic
public import PercLib.CriticalLRP.Analysis.Lemma_I_5_26

/-!
# Normalized coefficient interfaces for the final I.5.21 induction

The definitions here concern only normalized real coefficient families. The
percolation input used later is the folded derivative display (I.5.44), not a
cluster-sum limit. `Below` is the source's lexicographic `(n,p)` order.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Finset
open scoped BigOperators Topology

namespace PercLib.CriticalLRP.I521

/-- A real coefficient on every finite family of source monomials. -/
abbrev Coeff (d : ℕ) :=
  {ι : Type} → [Fintype ι] → (ι → Monomial d) → ℝ

/-- A real coefficient on every finite monomial family, with one radius argument. -/
abbrev RadialCoeff (d : ℕ) :=
  {ι : Type} → [Fintype ι] → (ι → Monomial d) → ℝ → ℝ

/-- Lexicographic descent in the number of monomials and then their total degree. -/
def Below {d : ℕ} {κ ι : Type} [Fintype κ] [Fintype ι]
    (Q : κ → Monomial d) (P : ι → Monomial d) : Prop :=
  Fintype.card κ < Fintype.card ι ∨
    (Fintype.card κ = Fintype.card ι ∧ familyDegree Q < familyDegree P)

/-- The two boundary families of the double induction. -/
def IsBoundary {d : ℕ} {ι : Type} [Fintype ι] (P : ι → Monomial d) : Prop :=
  Fintype.card ι ≤ 1 ∨ familyDegree P = 0

/-- Lower-order normalized limits, relative to one family `P`. -/
def HasLowerLimits {d : ℕ}
    (F H : RadialCoeff d) (A : Coeff d) {ι : Type} [Fintype ι]
    (P : ι → Monomial d) : Prop :=
  ∀ {κ : Type} [Fintype κ] (Q : κ → Monomial d), Below Q P →
    Tendsto (fun r => F Q r / H Q r) atTop (𝓝 (A Q))

/-- The signed splitting sum in (I.5.44)--(I.5.45). -/
def splittingDrive {d : ℕ} (A : Coeff d)
    (w : {ι : Type} → [Fintype ι] → (P : ι → Monomial d) →
      (I : Finset ι) → ((i : I) → Fin 3 → Monomial d) → ℝ)
    {ι : Type} [Fintype ι] (P : ι → Monomial d) : ℝ := by
  classical
  exact ∑ I ∈ Finset.univ.filter (fun I : Finset ι => I.Nonempty),
    ∑ S ∈ familySplittingSet P I,
      if IsAdmissible P I S then stableTerm A w P I S else 0

/-- The Brownian sub-sum, retaining exactly the bridge-degree-zero terms. -/
def brownianSplittingDrive {d : ℕ} (A : Coeff d)
    (w : {ι : Type} → [Fintype ι] → (P : ι → Monomial d) →
      (I : Finset ι) → ((i : I) → Fin 3 → Monomial d) → ℝ)
    {ι : Type} [Fintype ι] (P : ι → Monomial d) : ℝ := by
  classical
  exact ∑ I ∈ Finset.univ.filter (fun I : Finset ι => I.Nonempty),
    ∑ S ∈ familySplittingSet P I,
      if IsAdmissible P I S ∧ bridgeDegree P I S = 0 then
        stableTerm A w P I S else 0

/-- Homogeneous index in the stable branch of (I.5.44). -/
def stableSelf (d : ℕ) (α : ℝ) : Coeff d := by
  classical
  exact fun {ι} _ P => ((Fintype.card ι : ℝ) + 1) * α

/-- Regular-variation index of the stable source normalizer. -/
def stableIndex (d : ℕ) (α : ℝ) : Coeff d := by
  classical
  exact fun {ι} _ P =>
    (familyDegree P : ℝ) + (2 * (Fintype.card ι : ℝ) - 1) * α

/-- Driver in the stable signed ODE. -/
def stableODEDrive {d : ℕ} (α : ℝ)
    (w : {ι : Type} → [Fintype ι] → (P : ι → Monomial d) →
      (I : Finset ι) → ((i : I) → Fin 3 → Monomial d) → ℝ) :
    Coeff d → Coeff d := fun A {_ι} _ P => α * splittingDrive A w P

/-- Homogeneous index in the Brownian branch (`α = 2`). -/
def brownianSelf (d : ℕ) : Coeff d := by
  classical
  exact fun {ι} _ P => 2 * ((Fintype.card ι : ℝ) + 1)

/-- Regular-variation index of the Brownian source normalizer. -/
def brownianIndex (d : ℕ) : Coeff d := by
  classical
  exact fun {ι} _ P =>
    (familyDegree P : ℝ) + 2 * (2 * (Fintype.card ι : ℝ) - 1)

/-- Brownian driver: only zero bridge degree survives at leading order. -/
def brownianODEDrive {d : ℕ}
    (w : {ι : Type} → [Fintype ι] → (P : ι → Monomial d) →
      (I : Finset ι) → ((i : I) → Fin 3 → Monomial d) → ℝ) :
    Coeff d → Coeff d := fun A {_ι} _ P => 2 * brownianSplittingDrive A w P

end PercLib.CriticalLRP.I521
