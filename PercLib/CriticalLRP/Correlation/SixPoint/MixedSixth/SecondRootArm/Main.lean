/- Exact realization and all-label evaluation for the j = 0, i = 2 class. -/
module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.SecondRootArm.Defs

/-!
# Attachment-terminal transport for the second root-arm class

The proof keeps all nine walks and their concatenated-edge `Nodup` witness.  It
only exchanges the two attachment walks and the corresponding terminal labels;
the two landing events then become exactly the RootArm landing events.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal BigOperators
open PercLib.Percolation.Bond
open PercLib.CriticalLRP.TreeExpansion.FivePoint

namespace PercLib.CriticalLRP.SixPoint.MixedSixth

open PercLib.CriticalLRP.TreeExpansion.SixPoint
open PercLib.CriticalLRP.TreeExpansion.SevenPoint

variable {V : Type*}

/-- Exchanging the final two edge lists preserves global nodupness. -/
theorem secondRootArm_nodup_swap {α : Type*}
    (a b c d e f g h i : List α)
    (h9 : (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h ++ i).Nodup) :
    (a ++ b ++ c ++ d ++ e ++ f ++ g ++ i ++ h).Nodup := by
  classical
  have hp : (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h ++ i).Perm
      (a ++ b ++ c ++ d ++ e ++ f ++ g ++ i ++ h) := by
    rw [List.perm_iff_count]
    intro x
    simp only [List.count_append]
    omega
  exact hp.nodup h9

/-- Transport a literal `j = 0`, `i = 2` witness to RootArm's `j = 2`, `i = 0`
interface.  Only `Q,Q'` and the last two terminal labels are exchanged. -/
theorem secondRootArm_to_rootArm {G : SimpleGraph V} (k : Fin 15)
    (T : Fin 7 → V) (c c' u v w : V)
    (h : SevenShape G k 0 2 c' c u v w T) :
    SevenShape G k 2 0 c c' u v w (swapLastTwo T) := by
  unfold SevenShape at h ⊢
  rw [swapLastTwo_pat T k 0, swapLastTwo_pat T k 1, swapLastTwo_pat T k 2,
    swapLastTwo_pat T k 3, swapLastTwo_pat T k 4, swapLastTwo_fifth_slot,
    swapLastTwo_sixth_slot]
  obtain ⟨p0, p1, p2, p3, p4, s1, s2, Q, Q', h9, hc, hc'⟩ := h
  change c' ∈ p0.support at hc
  change c ∈ p2.support at hc'
  refine ⟨p0, p1, p2, p3, p4, s1, s2, Q', Q, ?_, hc', hc⟩
  exact secondRootArm_nodup_swap _ _ _ _ _ _ _ _ _ h9

/-- The literal class embeds in RootArm after exchanging attachment terminals. -/
theorem secondRootArmEventK_subset_rootArm [Countable V]
    (k : Fin 15) (T : Fin 7 → V) (v c u : V) :
    secondRootArmEventK k T v c u ⊆
      rootArmEventK k (swapLastTwo T) v c u := by
  intro ω hω
  simp only [secondRootArmEventK, Set.mem_iUnion, Set.mem_ofPred_eq] at hω
  obtain ⟨w, c', hω⟩ := hω
  simp only [rootArmEventK, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨w, c', secondRootArm_to_rootArm k T c c' u v w hω⟩

/-- Pointwise BK bound at every one of the fifteen terminal labellings. -/
theorem secondRootArmEventK_le_prod [Countable V] (π : Sym2 V → unitInterval)
    (k : Fin 15) (T : Fin 7 → V) (v c u : V) :
    law π (secondRootArmEventK k T v c u) ≤
      secondRootArmProd π
        (T (lift6 (lift5 (pat k 0)))) (T (lift6 (lift5 (pat k 1))))
        (T (lift6 (lift5 (pat k 2)))) (T (lift6 (lift5 (pat k 3))))
        (T (lift6 (lift5 (pat k 4)))) (T (lift6 5)) (T 6) v c u := by
  calc
    law π (secondRootArmEventK k T v c u) ≤
        law π (rootArmEventK k (swapLastTwo T) v c u) :=
      measure_mono (secondRootArmEventK_subset_rootArm k T v c u)
    _ ≤ rootArmProd π
        (swapLastTwo T (lift6 (lift5 (pat k 0))))
        (swapLastTwo T (lift6 (lift5 (pat k 1))))
        (swapLastTwo T (lift6 (lift5 (pat k 2))))
        (swapLastTwo T (lift6 (lift5 (pat k 3))))
        (swapLastTwo T (lift6 (lift5 (pat k 4))))
        (swapLastTwo T (lift6 5)) (swapLastTwo T 6) v c u :=
      rootArmEventK_le_prod π k (swapLastTwo T) v c u
    _ = _ := by simp only [secondRootArmProd, rootArmProd, swapLastTwo_pat,
      swapLastTwo_fifth_slot, swapLastTwo_sixth_slot]

/-- The pointwise bound after bundling the six free terminal sums. -/
theorem secondRootArmEventK_le_prod_fin6 [Countable V] [Zero V]
    (π : Sym2 V → unitInterval) (k : Fin 15) :
    (∑' L : Fin 6 → V, ∑' v, ∑' c, ∑' u,
        law π (secondRootArmEventK k (rootVec L) v c u)) ≤
      ∑' L : Fin 6 → V, secondRootArmSlot π
        (rootVec L (lift6 (lift5 (pat k 0))))
        (rootVec L (lift6 (lift5 (pat k 1))))
        (rootVec L (lift6 (lift5 (pat k 2))))
        (rootVec L (lift6 (lift5 (pat k 3))))
        (rootVec L (lift6 (lift5 (pat k 4))))
        (rootVec L (lift6 5)) (rootVec L 6) := by
  simp only [secondRootArmSlot]
  exact ENNReal.tsum_le_tsum fun L => ENNReal.tsum_le_tsum fun v =>
    ENNReal.tsum_le_tsum fun c => ENNReal.tsum_le_tsum fun u =>
      secondRootArmEventK_le_prod π k (rootVec L) v c u

/-- **All fifteen labellings of the `j = 0`, `i = 2` mixed-sixth class.**
The exact bound is `(E|K|²)²(E|K|)^5`, with no moment-finiteness premise. -/
theorem secondRootArmEventK_tsum_le [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (k : Fin 15) :
    (∑' L : Fin 6 → V, ∑' v, ∑' c, ∑' u,
        law π (secondRootArmEventK k (rootVec L) v c u)) ≤
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  let F : (Fin 6 → V) → ℝ≥0∞ := fun L =>
    ∑' v, ∑' c, ∑' u, law π (rootArmEventK k (rootVec L) v c u)
  calc
    (∑' L : Fin 6 → V, ∑' v, ∑' c, ∑' u,
        law π (secondRootArmEventK k (rootVec L) v c u)) ≤
        ∑' L : Fin 6 → V, F (swapLastFree L) := by
      refine ENNReal.tsum_le_tsum fun L => ENNReal.tsum_le_tsum fun v =>
        ENNReal.tsum_le_tsum fun c => ENNReal.tsum_le_tsum fun u => ?_
      have h : law π (secondRootArmEventK k (rootVec L) v c u) ≤
          law π (rootArmEventK k (swapLastTwo (rootVec L)) v c u) :=
        measure_mono (secondRootArmEventK_subset_rootArm k (rootVec L) v c u)
      rw [swapLastTwo_rootVec] at h
      exact h
    _ = ∑' L : Fin 6 → V, F L :=
      Equiv.tsum_eq swapLastFreeEquiv F
    _ ≤ (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
      simpa only [F] using rootArmEventK_tsum_le π hq k

set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.secondRootArm_to_rootArm
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.secondRootArmEventK_le_prod
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.secondRootArmEventK_tsum_le

end PercLib.CriticalLRP.SixPoint.MixedSixth
