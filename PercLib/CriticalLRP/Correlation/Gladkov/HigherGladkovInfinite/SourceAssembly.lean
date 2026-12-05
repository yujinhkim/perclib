/-
Corrected source assembly for Hutchcroft Lemma I.5.10.

The printed two-alternative statement is refuted at the actual cutoff law.
The valid repair retains every ordered partition into three nonempty blocks.
This module also covers arbitrary intensities and all coincidence patterns of
an ordered quadruple, rather than silently restricting the source quantifier
to four pairwise-distinct terminals at the critical intensity.
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.HigherGladkovInfinite.Main

/-! # Corrected I.5.10 on the source cutoff family -/

set_option autoImplicit false

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov.Higher

open MeasureTheory Set Filter PercLib.Probability
open PercLib.Percolation.Bond
open PercLib.CriticalLRP.Correlation.Gladkov
open PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS
open scoped ENNReal NNReal BigOperators

noncomputable section

variable {V : Type*}

/-- A probability squared is bounded by the same probability.  This is the
degenerate boundary of the three-partition statement: no nonempty partition
into three blocks is fabricated when fewer than three terminals are distinct. -/
theorem law_jointConn_sq_le_self [Countable V] (p : Sym2 V → unitInterval)
    (A : Finset V) :
    law p (jointConn (↑A : Set V)) ^ 2 ≤ law p (jointConn (↑A : Set V)) := by
  have hp : law p (jointConn (↑A : Set V)) ≤ 1 := by
    calc
      law p (jointConn (↑A : Set V)) ≤ law p Set.univ :=
        measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  rw [pow_two]
  simpa using mul_le_mul (le_refl (law p (jointConn (↑A : Set V)))) hp bot_le bot_le

/-- The common-constant full-partition estimate for three or four distinct
terminals.  At three terminals it is the general higher-Gladkov theorem; at
four it is the sharper finite-assembly constant `54`.  Every ordered
three-nonempty-block partition remains on the right. -/
theorem higherGladkov_sq_le_54_threePartitionMajorant_of_three_le_card_le_four
    [Countable V] [DecidableEq V] (p : Sym2 V → unitInterval)
    (A : Finset V) (root : V) (hroot : root ∈ A)
    (hthree : 3 ≤ A.card) (hfour : A.card ≤ 4) :
    law p (jointConn (↑A : Set V)) ^ 2 ≤ 54 * threePartitionMajorant p A := by
  have hc : A.card = 3 ∨ A.card = 4 := by omega
  rcases hc with hc | hc
  · have h := higherGladkov_sq_le_majorant_countable_native p A root hroot hthree
    norm_num [hc] at h
    calc
      law p (jointConn (↑A : Set V)) ^ 2 ≤ 8 * higherGladkovMajorant p A root := h
      _ ≤ 54 * higherGladkovMajorant p A root := by gcongr; norm_num
      _ ≤ 54 * threePartitionMajorant p A := by
        exact mul_le_mul (le_refl 54)
          (higherGladkovMajorant_le_threePartitionMajorant p A root hroot) bot_le bot_le
  · exact higherGladkov_four_sq_le_54_threePartitionMajorant_countable_native
      p A root hroot hc

/-- All terminal sets occurring in an ordered four-point event satisfy this
single corrected comparison.  If there are at least three distinct terminals,
the full `54` partition bound is stronger than the displayed maximum.  In the
remaining coincidence cases, the second entry supplies the elementary
probability bound. -/
theorem higherGladkov_sq_le_max_threePartitionMajorant_self_of_card_le_four
    [Countable V] [DecidableEq V] (p : Sym2 V → unitInterval)
    (root : V) (A : Finset V) (hroot : root ∈ A) (hfour : A.card ≤ 4) :
    law p (jointConn (↑A : Set V)) ^ 2 ≤
      max (54 * threePartitionMajorant p A) (law p (jointConn (↑A : Set V))) := by
  by_cases hthree : 3 ≤ A.card
  · exact (higherGladkov_sq_le_54_threePartitionMajorant_of_three_le_card_le_four
      p A root hroot hthree hfour).trans (le_max_left _ _)
  · exact (law_jointConn_sq_le_self p A).trans (le_max_right _ _)

/-- **Corrected source assembly for I.5.10.**  For every normalized source
model, intensity `β`, cutoff radius `r`, and ordered quadruple `x,y,z,w`, let
`A = {x,y,z,w}` and let `P` be the probability that all points of `A` are
connected under the actual loop-safe cutoff law.

The conjunction proves (i) the full ordered three-partition bound, with
constant `54`, whenever at least three terminals are distinct, and (ii) the
universal corrected bound `P² ≤ max (54 * majorant) P`, which also covers all
coincident quadruples.  Thus no raw source tuple is omitted and no partition
shape is deleted.  The critical-intensity theorem already in production is
the special case `β = M.betaCrit`. -/
theorem SourceModelData_higherGladkov_orderedFour_corrected
    (M : PercLib.CriticalLRP.Orchestration.SourceModelData)
    (β : ℝ≥0) (r : ℝ) (x y z w : M.V) :
    let p : Sym2 M.V → unitInterval :=
      bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) β
    let A : Finset M.V := {x, y, z, w}
    (3 ≤ A.card → law p (jointConn (↑A : Set M.V)) ^ 2 ≤
      54 * threePartitionMajorant p A) ∧
    law p (jointConn (↑A : Set M.V)) ^ 2 ≤
      max (54 * threePartitionMajorant p A) (law p (jointConn (↑A : Set M.V))) := by
  dsimp only
  have hroot : x ∈ ({x, y, z, w} : Finset M.V) := by simp
  exact ⟨fun hthree =>
      higherGladkov_sq_le_54_threePartitionMajorant_of_three_le_card_le_four
        _ _ x hroot hthree Finset.card_le_four,
    higherGladkov_sq_le_max_threePartitionMajorant_self_of_card_le_four
      _ x _ hroot Finset.card_le_four⟩

/-- The corrected four-distinct-terminal statement at an arbitrary source
intensity, not only at `M.betaCrit`. -/
theorem SourceModelData_higherGladkov_four_distinct_corrected
    (M : PercLib.CriticalLRP.Orchestration.SourceModelData)
    (β : ℝ≥0) (r : ℝ) (x y z w : M.V)
    (hcard : ({x, y, z, w} : Finset M.V).card = 4) :
    let p : Sym2 M.V → unitInterval :=
      bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) β
    let A : Finset M.V := {x, y, z, w}
    law p (jointConn (↑A : Set M.V)) ^ 2 ≤ 54 * threePartitionMajorant p A := by
  exact (SourceModelData_higherGladkov_orderedFour_corrected M β r x y z w).1
    (by omega)

end

end PercLib.CriticalLRP.Correlation.Gladkov.Higher
