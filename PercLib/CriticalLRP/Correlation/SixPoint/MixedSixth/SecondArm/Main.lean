/-
Accepted and independently rebuilt from Ultramath `smx52mqyn`, member `m4`.
Production review base `2aa944bc412e387592af74a505c0c93eb3896598`;
reviewed source archive `SecondArm-packet.tar.gz`, item `SecondArm/Main.lean`.

-/

module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.SecondArm.Realization
public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.SecondArm.Evaluation

/-!
# All fifteen labellings of the same-arm second attachment

The literal `j = 2`, `i = 2` event has two possible orders along `p₂`.  Each ordered
mass is at most `(E|K|²)²(E|K|)^5`; hence the unordered class has the explicit bound
`2 * (E|K|²)²(E|K|)^5`.  This is one bounded class only, not the full mixed sixth
moment or the complete 945-shape assembly.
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

/-- The pointwise two-order bound after bundling all six terminal sums. -/
theorem secondArmEventK_le_add_prod_fin6 [Countable V] [Zero V]
    (π : Sym2 V → unitInterval) (k : Fin 15) :
    (∑' L : Fin 6 → V, ∑' v, ∑' c, ∑' c',
        law π (secondArmEventK k (rootVec L) v c c')) ≤
      ∑' L : Fin 6 → V,
        ((secondArmForwardSlot π
          (rootVec L (lift6 (lift5 (pat k 0)))) (rootVec L (lift6 (lift5 (pat k 1))))
          (rootVec L (lift6 (lift5 (pat k 2)))) (rootVec L (lift6 (lift5 (pat k 3))))
          (rootVec L (lift6 (lift5 (pat k 4)))) (rootVec L (lift6 5)) (rootVec L 6)) +
        (secondArmBackwardSlot π
          (rootVec L (lift6 (lift5 (pat k 0)))) (rootVec L (lift6 (lift5 (pat k 1))))
          (rootVec L (lift6 (lift5 (pat k 2)))) (rootVec L (lift6 (lift5 (pat k 3))))
          (rootVec L (lift6 (lift5 (pat k 4)))) (rootVec L (lift6 5)) (rootVec L 6))) := by
  calc
    _ ≤ ∑' L : Fin 6 → V, ∑' v, ∑' c, ∑' c',
        (secondArmForwardProd π
          (rootVec L (lift6 (lift5 (pat k 0)))) (rootVec L (lift6 (lift5 (pat k 1))))
          (rootVec L (lift6 (lift5 (pat k 2)))) (rootVec L (lift6 (lift5 (pat k 3))))
          (rootVec L (lift6 (lift5 (pat k 4)))) (rootVec L (lift6 5)) (rootVec L 6)
          v c c' +
        secondArmBackwardProd π
          (rootVec L (lift6 (lift5 (pat k 0)))) (rootVec L (lift6 (lift5 (pat k 1))))
          (rootVec L (lift6 (lift5 (pat k 2)))) (rootVec L (lift6 (lift5 (pat k 3))))
          (rootVec L (lift6 (lift5 (pat k 4)))) (rootVec L (lift6 5)) (rootVec L 6)
          v c c') :=
      ENNReal.tsum_le_tsum fun L => ENNReal.tsum_le_tsum fun v =>
        ENNReal.tsum_le_tsum fun c => ENNReal.tsum_le_tsum fun c' =>
          secondArmEventK_le_add_prod π k (rootVec L) v c c'
    _ = _ := by
      simp only [secondArmForwardSlot, secondArmBackwardSlot, ENNReal.tsum_add]

/-- **All fifteen labellings of the same-arm mixed-sixth class.**  The factor `2`
is the retained distinction between the two orders of the two landings on `p₂`.
No moment-finiteness premise is used. -/
theorem secondArmEventK_tsum_le [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (k : Fin 15) :
    (∑' L : Fin 6 → V, ∑' v, ∑' c, ∑' c',
        law π (secondArmEventK k (rootVec L) v c c')) ≤
      2 * ((secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5) := by
  fin_cases k
  · refine (secondArmEventK_le_add_prod_fin6 π 0).trans ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, ENNReal.tsum_add, two_mul] using
      (add_le_add
        (secondArmForwardSlot_tsum_root_chain_fin6_reindex π hq 0
          (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 6) (by decide)).le
        (secondArmBackwardSlot_tsum_root_chain_fin6_reindex π hq 0
          (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 6) (by decide)).le)
  · refine (secondArmEventK_le_add_prod_fin6 π 1).trans ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, ENNReal.tsum_add, two_mul] using
      (add_le_add
        (secondArmForwardSlot_tsum_root_chain_fin6_reindex π hq 0
          (![0, 2, 1, 3, 4, 5] : Fin 6 → Fin 6) (by decide)).le
        (secondArmBackwardSlot_tsum_root_chain_fin6_reindex π hq 0
          (![0, 2, 1, 3, 4, 5] : Fin 6 → Fin 6) (by decide)).le)
  · refine (secondArmEventK_le_add_prod_fin6 π 2).trans ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, ENNReal.tsum_add, two_mul] using
      (add_le_add
        (secondArmForwardSlot_tsum_root_chain_fin6_reindex π hq 0
          (![0, 3, 1, 2, 4, 5] : Fin 6 → Fin 6) (by decide)).le
        (secondArmBackwardSlot_tsum_root_chain_fin6_reindex π hq 0
          (![0, 3, 1, 2, 4, 5] : Fin 6 → Fin 6) (by decide)).le)
  · refine (secondArmEventK_le_add_prod_fin6 π 3).trans ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, ENNReal.tsum_add, two_mul] using
      (add_le_add
        (secondArmForwardSlot_tsum_fin6_reindex π hq 0
          (![1, 0, 2, 3, 4, 5] : Fin 6 → Fin 6) (by decide)).le
        (secondArmBackwardSlot_tsum_fin6_reindex π hq 0
          (![1, 0, 2, 3, 4, 5] : Fin 6 → Fin 6) (by decide)).le)
  · refine (secondArmEventK_le_add_prod_fin6 π 4).trans ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, ENNReal.tsum_add, two_mul] using
      (add_le_add
        (secondArmForwardSlot_tsum_fin6_reindex π hq 0
          (![2, 0, 1, 3, 4, 5] : Fin 6 → Fin 6) (by decide)).le
        (secondArmBackwardSlot_tsum_fin6_reindex π hq 0
          (![2, 0, 1, 3, 4, 5] : Fin 6 → Fin 6) (by decide)).le)
  · refine (secondArmEventK_le_add_prod_fin6 π 5).trans ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, ENNReal.tsum_add, two_mul] using
      (add_le_add
        (secondArmForwardSlot_tsum_fin6_reindex π hq 0
          (![3, 0, 1, 2, 4, 5] : Fin 6 → Fin 6) (by decide)).le
        (secondArmBackwardSlot_tsum_fin6_reindex π hq 0
          (![3, 0, 1, 2, 4, 5] : Fin 6 → Fin 6) (by decide)).le)
  · refine (secondArmEventK_le_add_prod_fin6 π 6).trans ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, ENNReal.tsum_add, two_mul] using
      (add_le_add
        (secondArmForwardSlot_tsum_fin6_reindex π hq 0
          (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 6) (by decide)).le
        (secondArmBackwardSlot_tsum_fin6_reindex π hq 0
          (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 6) (by decide)).le)
  · refine (secondArmEventK_le_add_prod_fin6 π 7).trans ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, ENNReal.tsum_add, two_mul] using
      (add_le_add
        (secondArmForwardSlot_tsum_fin6_reindex π hq 0
          (![2, 1, 0, 3, 4, 5] : Fin 6 → Fin 6) (by decide)).le
        (secondArmBackwardSlot_tsum_fin6_reindex π hq 0
          (![2, 1, 0, 3, 4, 5] : Fin 6 → Fin 6) (by decide)).le)
  · refine (secondArmEventK_le_add_prod_fin6 π 8).trans ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, ENNReal.tsum_add, two_mul] using
      (add_le_add
        (secondArmForwardSlot_tsum_fin6_reindex π hq 0
          (![3, 1, 0, 2, 4, 5] : Fin 6 → Fin 6) (by decide)).le
        (secondArmBackwardSlot_tsum_fin6_reindex π hq 0
          (![3, 1, 0, 2, 4, 5] : Fin 6 → Fin 6) (by decide)).le)
  · refine (secondArmEventK_le_add_prod_fin6 π 9).trans ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, ENNReal.tsum_add, two_mul] using
      (add_le_add
        (secondArmForwardSlot_tsum_fin6_reindex π hq 0
          (![0, 2, 1, 3, 4, 5] : Fin 6 → Fin 6) (by decide)).le
        (secondArmBackwardSlot_tsum_fin6_reindex π hq 0
          (![0, 2, 1, 3, 4, 5] : Fin 6 → Fin 6) (by decide)).le)
  · refine (secondArmEventK_le_add_prod_fin6 π 10).trans ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, ENNReal.tsum_add, two_mul] using
      (add_le_add
        (secondArmForwardSlot_tsum_fin6_reindex π hq 0
          (![1, 2, 0, 3, 4, 5] : Fin 6 → Fin 6) (by decide)).le
        (secondArmBackwardSlot_tsum_fin6_reindex π hq 0
          (![1, 2, 0, 3, 4, 5] : Fin 6 → Fin 6) (by decide)).le)
  · refine (secondArmEventK_le_add_prod_fin6 π 11).trans ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, ENNReal.tsum_add, two_mul] using
      (add_le_add
        (secondArmForwardSlot_tsum_fin6_reindex π hq 0
          (![3, 2, 0, 1, 4, 5] : Fin 6 → Fin 6) (by decide)).le
        (secondArmBackwardSlot_tsum_fin6_reindex π hq 0
          (![3, 2, 0, 1, 4, 5] : Fin 6 → Fin 6) (by decide)).le)
  · refine (secondArmEventK_le_add_prod_fin6 π 12).trans ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, ENNReal.tsum_add, two_mul] using
      (add_le_add
        (secondArmForwardSlot_tsum_fin6_reindex π hq 0
          (![0, 3, 1, 2, 4, 5] : Fin 6 → Fin 6) (by decide)).le
        (secondArmBackwardSlot_tsum_fin6_reindex π hq 0
          (![0, 3, 1, 2, 4, 5] : Fin 6 → Fin 6) (by decide)).le)
  · refine (secondArmEventK_le_add_prod_fin6 π 13).trans ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, ENNReal.tsum_add, two_mul] using
      (add_le_add
        (secondArmForwardSlot_tsum_fin6_reindex π hq 0
          (![1, 3, 0, 2, 4, 5] : Fin 6 → Fin 6) (by decide)).le
        (secondArmBackwardSlot_tsum_fin6_reindex π hq 0
          (![1, 3, 0, 2, 4, 5] : Fin 6 → Fin 6) (by decide)).le)
  · refine (secondArmEventK_le_add_prod_fin6 π 14).trans ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, ENNReal.tsum_add, two_mul] using
      (add_le_add
        (secondArmForwardSlot_tsum_fin6_reindex π hq 0
          (![2, 3, 0, 1, 4, 5] : Fin 6 → Fin 6) (by decide)).le
        (secondArmBackwardSlot_tsum_fin6_reindex π hq 0
          (![2, 3, 0, 1, 4, 5] : Fin 6 → Fin 6) (by decide)).le)

set_option linter.hashCommand false in
#print axioms secondArmEventK_le_add_prod_fin6
set_option linter.hashCommand false in
#print axioms secondArmEventK_tsum_le

end PercLib.CriticalLRP.SixPoint.MixedSixth
