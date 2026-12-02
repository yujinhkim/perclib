/-
Constructive coefficient accounting for the seven-point realization cover.
The 840 realized classes are embedded in the printed 945 budget by an actual
inequality; no equality of the two covers or constants is asserted.
-/
module

public import PercLib.CriticalLRP.Correlation.SixPoint.SevenPoint
public import PercLib.CriticalLRP.Correlation.SixPoint.MixedK2.SixthMoment.Model

/-!
# Seven-point event classes and the 840-to-945 coefficient reduction

The five landing and hub vertices remain inside each of the 840 discrete
realization classes. The total-mass bounds on those classes remain explicit.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal BigOperators
open PercLib.Percolation.Bond
open PercLib.Probability

namespace PercLib.CriticalLRP.TreeExpansion.SevenPoint.Coefficient

open PercLib.CriticalLRP.TreeExpansion.HubK2

variable {V : Type*}

/-- One discrete seven-point shape class, with all five landing and hub vertices
quantified inside the event.  The discrete index has exactly 840 elements. -/
def sevenPointClassSet (T : Fin 7 → V) (a : Fin 15 × Fin 7 × Fin 8) :
    Set (Config V) :=
  ⋃ (c : V), ⋃ (c' : V), ⋃ (u : V), ⋃ (v : V), ⋃ (w : V),
    sevenShapeSet T ⟨a.1, a.2.1, a.2.2, c, c', u, v, w⟩

/-- The union of all realization events is exactly the union of the 840 discrete
classes.  In particular, collecting the internal vertices does not add events. -/
theorem iUnion_sevenShapeSet_eq_iUnion_sevenPointClassSet (T : Fin 7 → V) :
    (⋃ s : SevenIdx V, sevenShapeSet T s) =
      ⋃ a : Fin 15 × Fin 7 × Fin 8, sevenPointClassSet T a := by
  ext ω
  simp only [sevenPointClassSet, Set.mem_iUnion]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨(s.k, s.j, s.i), s.c, s.c', s.u, s.v, s.w, hs⟩
  · rintro ⟨a, c, c', u, v, w, h⟩
    exact ⟨⟨a.1, a.2.1, a.2.2, c, c', u, v, w⟩, h⟩

/-- The proved seven-point cover, regrouped into exactly 840 discrete events. -/
theorem sevenConnSet_subset_sevenPointClassSet [Countable V]
    (o x1 x2 x3 x4 x5 x6 : V) :
    sevenConnSet o x1 x2 x3 x4 x5 x6 ⊆
      ⋃ a : Fin 15 × Fin 7 × Fin 8,
        sevenPointClassSet ![o, x1, x2, x3, x4, x5, x6] a := by
  rw [← iUnion_sevenShapeSet_eq_iUnion_sevenPointClassSet]
  exact sevenConnSet_subset_sevenShape o x1 x2 x3 x4 x5 x6

/-- The exact coefficient decomposition: the 840 realized discrete classes and
105 unallocated slots together exhaust the printed 945 budget. -/
theorem card_realized_add_complement_eq_doubleFactorial :
    Fintype.card (Fin 15 × Fin 7 × Fin 8) +
        Fintype.card (Fin 15 × Fin 7 × Fin 1) = Nat.doubleFactorial 9 := by
  rw [SevenPoint.card_shape_index]
  norm_num [Fintype.card_prod, Nat.doubleFactorial]

end PercLib.CriticalLRP.TreeExpansion.SevenPoint.Coefficient

namespace PercLib.CriticalLRP.TreeExpansion.HubK2

open PercLib.CriticalLRP.TreeExpansion.SevenPoint
open PercLib.CriticalLRP.TreeExpansion.SevenPoint.Coefficient
open PercLib.CriticalLRP.TreeExpansion.FivePoint

variable {V : Type*}

/-- A finite event cover with a uniform summed-mass bound gives the sixth moment
with its actual finite cardinality.  All sums are in `ENNReal`; no finiteness of
the moments or of the per-class masses is assumed. -/
theorem sixth_moment_le_card_of_eventCover [Countable V] [AddCommGroup V]
    {ι : Type*} [Fintype ι] (π : Sym2 V → unitInterval) (o : V) (C : ℝ≥0∞)
    {E : ι → (Fin 6 → V) → Set (Config V)}
    (hcover : ∀ L : Fin 6 → V,
      sixConnSet o (L 0) (L 1) (L 2) (L 3) (L 4) (L 5) ⊆ ⋃ i, E i L)
    (hbound : ∀ i : ι, (∑' L : Fin 6 → V, law π (E i L)) ≤ C) :
    ∫⁻ ω, (PercLib.CriticalLRP.Percolation.cardFun (cluster ω o)) ^ 6 ∂(law π) ≤
      (Fintype.card ι : ℝ≥0∞) * C := by
  rw [SixFold.lintegral_cardFun_six_eq π o]
  calc
    (∑' y, ∑' z, ∑' w, ∑' q, ∑' r, ∑' s,
        law π (conn o y ∩ conn o z ∩ conn o w ∩ conn o q ∩ conn o r ∩ conn o s)) =
        ∑' L : Fin 6 → V, law π (sixConnSet o (L 0) (L 1) (L 2) (L 3) (L 4) (L 5)) :=
      (tsum_fin6 (fun L => law π
        (sixConnSet o (L 0) (L 1) (L 2) (L 3) (L 4) (L 5)))).symm
    _ ≤ ∑' L : Fin 6 → V, law π (⋃ i, E i L) :=
      ENNReal.tsum_le_tsum fun L => measure_mono (hcover L)
    _ ≤ ∑' L : Fin 6 → V, ∑' i : ι, law π (E i L) :=
      ENNReal.tsum_le_tsum fun _ => measure_iUnion_le _
    _ = ∑' i : ι, ∑' L : Fin 6 → V, law π (E i L) := ENNReal.tsum_comm
    _ ≤ ∑' _i : ι, C := ENNReal.tsum_le_tsum hbound
    _ = (Fintype.card ι : ℝ≥0∞) * C := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ]
      simp [nsmul_eq_mul]

/-- The concrete seven-point cover already gives the coefficient 840, provided
only that each of its 840 regrouped classes has the required total mass.  This is
a conditional reduction, not a proof of those per-class BK estimates. -/
theorem sixth_moment_le_840_of_sevenPointBound [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval) (o : V) (C : ℝ≥0∞)
    (hbound : ∀ a : Fin 15 × Fin 7 × Fin 8,
      (∑' L : Fin 6 → V, law π
        (sevenPointClassSet ![o, L 0, L 1, L 2, L 3, L 4, L 5] a)) ≤ C) :
    ∫⁻ ω, (PercLib.CriticalLRP.Percolation.cardFun (cluster ω o)) ^ 6 ∂(law π) ≤
      840 * C := by
  let E : (Fin 15 × Fin 7 × Fin 8) → (Fin 6 → V) → Set (Config V) :=
    fun a L => sevenPointClassSet ![o, L 0, L 1, L 2, L 3, L 4, L 5] a
  have hcover : ∀ L : Fin 6 → V,
      sixConnSet o (L 0) (L 1) (L 2) (L 3) (L 4) (L 5) ⊆ ⋃ a, E a L := by
    intro L
    simpa only [E, sixConnSet, sevenConnSet] using
      sevenConnSet_subset_sevenPointClassSet o (L 0) (L 1) (L 2) (L 3) (L 4) (L 5)
  have h := sixth_moment_le_card_of_eventCover π o C hcover (E := E) (by
    simpa only [E] using hbound)
  rw [SevenPoint.card_shape_index] at h
  norm_num only [Nat.cast_ofNat] at h
  exact h

/-- Printed-constant consequence.  The multiplier changes from 840 to 945 only
by monotonicity; the missing 105 classes are not identified with realized ones. -/
theorem sixth_moment_of_sevenPointBound [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval) (o : V)
    (hbound : ∀ a : Fin 15 × Fin 7 × Fin 8,
      (∑' L : Fin 6 → V, law π
        (sevenPointClassSet ![o, L 0, L 1, L 2, L 3, L 4, L 5] a)) ≤
        secondMoment π o ^ 2 * (∑' x, tau π o x) ^ 5) : SixthMomentLe π o := by
  let C : ℝ≥0∞ := secondMoment π o ^ 2 * (∑' x, tau π o x) ^ 5
  have h840 := sixth_moment_le_840_of_sevenPointBound π o C hbound
  have hcoef : (840 : ℝ≥0∞) * C ≤ 945 * C := by
    exact mul_le_mul' (by norm_num) le_rfl
  have h := h840.trans hcoef
  simpa only [C, SixthMomentLe, secondMoment, firstMoment, ← firstMoment_eq,
    mul_assoc] using h

end PercLib.CriticalLRP.TreeExpansion.HubK2

namespace PercLib.CriticalLRP.SixthMoment

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.TreeExpansion.HubK2
open PercLib.CriticalLRP.TreeExpansion.FivePoint
open PercLib.CriticalLRP.TreeExpansion.SevenPoint.Coefficient

variable (M : SourceModelData)

/-- Cutoff-law form of the 840-to-945 reduction.  The only premise is the total
mass estimate for each regrouped seven-point class, at every nonnegative radius. -/
theorem sixthMomentMixed_of_sevenPointBound
    (hbound : ∀ (r : ℝ), 0 ≤ r → ∀ a : Fin 15 × Fin 7 × Fin 8,
      (∑' L : Fin 6 → M.V, law (M.cutProb r)
        (sevenPointClassSet ![0, L 0, L 1, L 2, L 3, L 4, L 5] a)) ≤
        secondMoment (M.cutProb r) (0 : M.V) ^ 2
          * (∑' x, tau (M.cutProb r) (0 : M.V) x) ^ 5) :
    PercLib.CriticalLRP.CaseTwo.SixthMomentMixed M := by
  intro r hr
  have habs : SixthMomentLe (M.cutProb r) (0 : M.V) :=
    sixth_moment_of_sevenPointBound (M.cutProb r) (0 : M.V) (hbound r hr)
  rw [M.cutMoment_eq_lintegral_cardFun r 6 0, M.cutMoment_eq_lintegral_cardFun r 2 0,
    M.cutMoment_eq_lintegral_cardFun r 1 0]
  simp only [pow_one]
  exact habs

set_option linter.hashCommand false in
#print axioms sixthMomentMixed_of_sevenPointBound

end PercLib.CriticalLRP.SixthMoment

set_option linter.hashCommand false

namespace PercLib.CriticalLRP.TreeExpansion.SevenPoint.Coefficient
#print axioms iUnion_sevenShapeSet_eq_iUnion_sevenPointClassSet
#print axioms card_realized_add_complement_eq_doubleFactorial
#print axioms sevenConnSet_subset_sevenPointClassSet
end PercLib.CriticalLRP.TreeExpansion.SevenPoint.Coefficient
#print axioms PercLib.CriticalLRP.TreeExpansion.HubK2.sixth_moment_le_card_of_eventCover
#print axioms PercLib.CriticalLRP.TreeExpansion.HubK2.sixth_moment_le_840_of_sevenPointBound
#print axioms PercLib.CriticalLRP.TreeExpansion.HubK2.sixth_moment_of_sevenPointBound
