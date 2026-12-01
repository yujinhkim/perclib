/-
Accepted and independently rebuilt from Ultramath `smx54j170`, member `m2`.
Production review base `deb0ac22d0d6f02ea59b04ca385bde26cf2a619c`;
reviewed scratch sources under `.ultramath/smx54j170/m2/`,
with unchanged production-relative paths.
-/

/- All fifteen terminal labellings of the j = 2, i = 0 mixed-sixth class. -/
module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.FirstSpine.Main
public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.RootArm.Realization

/-!
Bounded root-arm-attachment assembly

Finite reindexing covers every terminal label of this literal `SevenShape` class.  The
exact first-spine evaluations are applied after exchanging terminal roles `b₁,s`; the
`i = 0` realization itself is the separately proved root-arm certificate.  There is no
moment-finiteness assumption and no claim about the other attachment positions or the
full 945-shape moment.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal BigOperators
open PercLib.Percolation.Bond
open PercLib.Probability
open PercLib.CriticalLRP.TreeExpansion.FivePoint

namespace PercLib.CriticalLRP.SixPoint.MixedSixth

open PercLib.CriticalLRP.TreeExpansion
open PercLib.CriticalLRP.TreeExpansion.SixPoint
open PercLib.CriticalLRP.TreeExpansion.SevenPoint

variable {V : Type*}

/-- The pointwise bound after bundling the six free terminal sums. -/
theorem rootArmEventK_le_prod_fin6 [Countable V] [Zero V] (π : Sym2 V → unitInterval)
    (k : Fin 15) :
    (∑' L : Fin 6 → V, ∑' v, ∑' c, ∑' u,
        law π (rootArmEventK k (rootVec L) v c u)) ≤
      ∑' L : Fin 6 → V, rootArmSlot π
        (rootVec L (lift6 (lift5 (pat k 0)))) (rootVec L (lift6 (lift5 (pat k 1))))
        (rootVec L (lift6 (lift5 (pat k 2)))) (rootVec L (lift6 (lift5 (pat k 3))))
        (rootVec L (lift6 (lift5 (pat k 4)))) (rootVec L (lift6 5)) (rootVec L 6) := by
  simp only [rootArmSlot]
  exact ENNReal.tsum_le_tsum fun L => ENNReal.tsum_le_tsum fun v =>
    ENNReal.tsum_le_tsum fun c => ENNReal.tsum_le_tsum fun u =>
      rootArmEventK_le_prod π k (rootVec L) v c u

/-- **All fifteen labellings of the root-arm mixed-sixth class.**  At first split
`j = 2` and second split `i = 0`, every rooted labelled event has total mass at most
`(E|K|²)² (E|K|)^5`. -/
theorem rootArmEventK_tsum_le [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (k : Fin 15) :
    (∑' L : Fin 6 → V, ∑' v, ∑' c, ∑' u,
        law π (rootArmEventK k (rootVec L) v c u)) ≤
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  fin_cases k
  · refine (rootArmEventK_le_prod_fin6 π 0).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6,
      rootArmSlot_eq_firstSpine_swap] using
      (firstSpineSlot_tsum_root_chain_fin6_reindex π hq 0
        (![0, 5, 2, 3, 4, 1] : Fin 6 → Fin 6) (by decide))
  · refine (rootArmEventK_le_prod_fin6 π 1).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6,
      rootArmSlot_eq_firstSpine_swap] using
      (firstSpineSlot_tsum_root_chain_fin6_reindex π hq 0
        (![0, 5, 1, 3, 4, 2] : Fin 6 → Fin 6) (by decide))
  · refine (rootArmEventK_le_prod_fin6 π 2).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6,
      rootArmSlot_eq_firstSpine_swap] using
      (firstSpineSlot_tsum_root_chain_fin6_reindex π hq 0
        (![0, 5, 1, 2, 4, 3] : Fin 6 → Fin 6) (by decide))
  · refine (rootArmEventK_le_prod_fin6 π 3).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6,
      rootArmSlot_eq_firstSpine_swap] using
      (firstSpineSlot_tsum_fin6_reindex π hq 0
        (![5, 0, 2, 3, 4, 1] : Fin 6 → Fin 6) (by decide))
  · refine (rootArmEventK_le_prod_fin6 π 4).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6,
      rootArmSlot_eq_firstSpine_swap] using
      (firstSpineSlot_tsum_fin6_reindex π hq 0
        (![5, 0, 1, 3, 4, 2] : Fin 6 → Fin 6) (by decide))
  · refine (rootArmEventK_le_prod_fin6 π 5).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6,
      rootArmSlot_eq_firstSpine_swap] using
      (firstSpineSlot_tsum_fin6_reindex π hq 0
        (![5, 0, 1, 2, 4, 3] : Fin 6 → Fin 6) (by decide))
  · refine (rootArmEventK_le_prod_fin6 π 6).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6,
      rootArmSlot_eq_firstSpine_swap] using
      (firstSpineSlot_tsum_fin6_reindex π hq 0
        (![5, 1, 2, 3, 4, 0] : Fin 6 → Fin 6) (by decide))
  · refine (rootArmEventK_le_prod_fin6 π 7).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6,
      rootArmSlot_eq_firstSpine_swap] using
      (firstSpineSlot_tsum_fin6_reindex π hq 0
        (![5, 1, 0, 3, 4, 2] : Fin 6 → Fin 6) (by decide))
  · refine (rootArmEventK_le_prod_fin6 π 8).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6,
      rootArmSlot_eq_firstSpine_swap] using
      (firstSpineSlot_tsum_fin6_reindex π hq 0
        (![5, 1, 0, 2, 4, 3] : Fin 6 → Fin 6) (by decide))
  · refine (rootArmEventK_le_prod_fin6 π 9).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6,
      rootArmSlot_eq_firstSpine_swap] using
      (firstSpineSlot_tsum_fin6_reindex π hq 0
        (![5, 2, 1, 3, 4, 0] : Fin 6 → Fin 6) (by decide))
  · refine (rootArmEventK_le_prod_fin6 π 10).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6,
      rootArmSlot_eq_firstSpine_swap] using
      (firstSpineSlot_tsum_fin6_reindex π hq 0
        (![5, 2, 0, 3, 4, 1] : Fin 6 → Fin 6) (by decide))
  · refine (rootArmEventK_le_prod_fin6 π 11).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6,
      rootArmSlot_eq_firstSpine_swap] using
      (firstSpineSlot_tsum_fin6_reindex π hq 0
        (![5, 2, 0, 1, 4, 3] : Fin 6 → Fin 6) (by decide))
  · refine (rootArmEventK_le_prod_fin6 π 12).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6,
      rootArmSlot_eq_firstSpine_swap] using
      (firstSpineSlot_tsum_fin6_reindex π hq 0
        (![5, 3, 1, 2, 4, 0] : Fin 6 → Fin 6) (by decide))
  · refine (rootArmEventK_le_prod_fin6 π 13).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6,
      rootArmSlot_eq_firstSpine_swap] using
      (firstSpineSlot_tsum_fin6_reindex π hq 0
        (![5, 3, 0, 2, 4, 1] : Fin 6 → Fin 6) (by decide))
  · refine (rootArmEventK_le_prod_fin6 π 14).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6,
      rootArmSlot_eq_firstSpine_swap] using
      (firstSpineSlot_tsum_fin6_reindex π hq 0
        (![5, 3, 0, 1, 4, 2] : Fin 6 → Fin 6) (by decide))

set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.rootArmEventK_le_prod_fin6
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.rootArmEventK_tsum_le

end PercLib.CriticalLRP.SixPoint.MixedSixth
