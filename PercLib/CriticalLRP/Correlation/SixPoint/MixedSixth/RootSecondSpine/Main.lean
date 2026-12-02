/-
All fifteen terminal labellings for the literal j = 0, i = 6 class.
New work in Ultramath `smx5l86pc`, member `m2`, direction `d3`.
-/
module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.RootSecondSpine.Evaluation

/-!
Bounded root-arm/second-spine mixed-sixth assembly

Only the literal `j = 0, i = 6` class is summed here. No coefficient-cover or full
sixth-moment assertion is made.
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

/-- Pattern-permuted root-joint evaluation, bundled over `Fin 6 → V`. -/
theorem rootSecondSpineSlot_tsum_fin6_perm [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (o : V)
    (σ : Equiv.Perm (Fin 6)) :
    (∑' L : Fin 6 → V, rootSecondSpineSlot π o
      (L (σ 0)) (L (σ 1)) (L (σ 2)) (L (σ 3)) (L (σ 4)) (L (σ 5))) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  calc
    _ = ∑' L : Fin 6 → V, rootSecondSpineSlot π o (L 0) (L 1) (L 2) (L 3) (L 4) (L 5) :=
      PercLib.CriticalLRP.TreeExpansion.HubK2.tsum_fin6_perm σ _
    _ = ∑' b1, ∑' b2, ∑' b3, ∑' b4, ∑' t, ∑' s,
        rootSecondSpineSlot π o b1 b2 b3 b4 t s :=
      PercLib.CriticalLRP.TreeExpansion.HubK2.tsum_fin6 _
    _ = _ := rootSecondSpineSlot_tsum π hq o

/-- Pattern-permuted root-chain evaluation, bundled over `Fin 6 → V`. -/
theorem rootSecondSpineSlot_tsum_root_chain_fin6_perm [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (r : V)
    (σ : Equiv.Perm (Fin 6)) :
    (∑' L : Fin 6 → V, rootSecondSpineSlot π (L (σ 0)) (L (σ 1)) r
      (L (σ 2)) (L (σ 3)) (L (σ 4)) (L (σ 5))) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  calc
    _ = ∑' L : Fin 6 → V, rootSecondSpineSlot π (L 0) (L 1) r (L 2) (L 3) (L 4) (L 5) :=
      PercLib.CriticalLRP.TreeExpansion.HubK2.tsum_fin6_perm σ _
    _ = ∑' b0, ∑' b1, ∑' b3, ∑' b4, ∑' t, ∑' s,
        rootSecondSpineSlot π b0 b1 r b3 b4 t s :=
      PercLib.CriticalLRP.TreeExpansion.HubK2.tsum_fin6 _
    _ = _ := rootSecondSpineSlot_tsum_root_chain π hq r

/-- Plain-function version of `rootSecondSpineSlot_tsum_fin6_perm`. -/
theorem rootSecondSpineSlot_tsum_fin6_reindex [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (o : V)
    (f : Fin 6 → Fin 6) (hf : Function.Bijective f) :
    (∑' L : Fin 6 → V, rootSecondSpineSlot π o
      (L (f 0)) (L (f 1)) (L (f 2)) (L (f 3)) (L (f 4)) (L (f 5))) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 :=
  rootSecondSpineSlot_tsum_fin6_perm π hq o (Equiv.ofBijective f hf)

/-- Plain-function version of `rootSecondSpineSlot_tsum_root_chain_fin6_perm`. -/
theorem rootSecondSpineSlot_tsum_root_chain_fin6_reindex [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (r : V)
    (f : Fin 6 → Fin 6) (hf : Function.Bijective f) :
    (∑' L : Fin 6 → V, rootSecondSpineSlot π (L (f 0)) (L (f 1)) r
      (L (f 2)) (L (f 3)) (L (f 4)) (L (f 5))) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 :=
  rootSecondSpineSlot_tsum_root_chain_fin6_perm π hq r (Equiv.ofBijective f hf)

/-- The pointwise bound after bundling the six free terminal sums. -/
theorem rootSecondSpineEventK_le_prod_fin6 [Countable V] [Zero V] (π : Sym2 V → unitInterval)
    (k : Fin 15) :
    (∑' L : Fin 6 → V, ∑' u, ∑' v, ∑' c',
        law π (rootSecondSpineEventK k (rootVec L) u v c')) ≤
      ∑' L : Fin 6 → V, rootSecondSpineSlot π
        (rootVec L (lift6 (lift5 (pat k 0)))) (rootVec L (lift6 (lift5 (pat k 1))))
        (rootVec L (lift6 (lift5 (pat k 2)))) (rootVec L (lift6 (lift5 (pat k 3))))
        (rootVec L (lift6 (lift5 (pat k 4)))) (rootVec L (lift6 5)) (rootVec L 6) := by
  simp only [rootSecondSpineSlot]
  exact ENNReal.tsum_le_tsum fun L => ENNReal.tsum_le_tsum fun u =>
    ENNReal.tsum_le_tsum fun v => ENNReal.tsum_le_tsum fun c' =>
      rootSecondSpineEventK_le_prod π k (rootVec L) u v c'

/-- **All fifteen labellings of the bounded mixed-sixth shape.**  At first split
`j = 0` and second split `i = 6`, every rooted labelled event has total mass at most
`(E|K|²)² (E|K|)^5`.  This covers the whole second-spine-attachment class, not the other
second-attachment positions. -/
theorem rootSecondSpineEventK_tsum_le [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (k : Fin 15) :
    (∑' L : Fin 6 → V, ∑' u, ∑' v, ∑' c',
        law π (rootSecondSpineEventK k (rootVec L) u v c')) ≤
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  fin_cases k
  · refine (rootSecondSpineEventK_le_prod_fin6 π 0).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, rootSecondSpineSlot] using
      (rootSecondSpineSlot_tsum_root_chain_fin6_reindex π hq 0
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (rootSecondSpineEventK_le_prod_fin6 π 1).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, rootSecondSpineSlot] using
      (rootSecondSpineSlot_tsum_root_chain_fin6_reindex π hq 0
        (![0, 2, 1, 3, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (rootSecondSpineEventK_le_prod_fin6 π 2).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, rootSecondSpineSlot] using
      (rootSecondSpineSlot_tsum_root_chain_fin6_reindex π hq 0
        (![0, 3, 1, 2, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (rootSecondSpineEventK_le_prod_fin6 π 3).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, rootSecondSpineSlot] using
      (rootSecondSpineSlot_tsum_fin6_reindex π hq 0
        (![1, 0, 2, 3, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (rootSecondSpineEventK_le_prod_fin6 π 4).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, rootSecondSpineSlot] using
      (rootSecondSpineSlot_tsum_fin6_reindex π hq 0
        (![2, 0, 1, 3, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (rootSecondSpineEventK_le_prod_fin6 π 5).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, rootSecondSpineSlot] using
      (rootSecondSpineSlot_tsum_fin6_reindex π hq 0
        (![3, 0, 1, 2, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (rootSecondSpineEventK_le_prod_fin6 π 6).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, rootSecondSpineSlot] using
      (rootSecondSpineSlot_tsum_fin6_reindex π hq 0
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (rootSecondSpineEventK_le_prod_fin6 π 7).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, rootSecondSpineSlot] using
      (rootSecondSpineSlot_tsum_fin6_reindex π hq 0
        (![2, 1, 0, 3, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (rootSecondSpineEventK_le_prod_fin6 π 8).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, rootSecondSpineSlot] using
      (rootSecondSpineSlot_tsum_fin6_reindex π hq 0
        (![3, 1, 0, 2, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (rootSecondSpineEventK_le_prod_fin6 π 9).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, rootSecondSpineSlot] using
      (rootSecondSpineSlot_tsum_fin6_reindex π hq 0
        (![0, 2, 1, 3, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (rootSecondSpineEventK_le_prod_fin6 π 10).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, rootSecondSpineSlot] using
      (rootSecondSpineSlot_tsum_fin6_reindex π hq 0
        (![1, 2, 0, 3, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (rootSecondSpineEventK_le_prod_fin6 π 11).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, rootSecondSpineSlot] using
      (rootSecondSpineSlot_tsum_fin6_reindex π hq 0
        (![3, 2, 0, 1, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (rootSecondSpineEventK_le_prod_fin6 π 12).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, rootSecondSpineSlot] using
      (rootSecondSpineSlot_tsum_fin6_reindex π hq 0
        (![0, 3, 1, 2, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (rootSecondSpineEventK_le_prod_fin6 π 13).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, rootSecondSpineSlot] using
      (rootSecondSpineSlot_tsum_fin6_reindex π hq 0
        (![1, 3, 0, 2, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (rootSecondSpineEventK_le_prod_fin6 π 14).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, rootSecondSpineSlot] using
      (rootSecondSpineSlot_tsum_fin6_reindex π hq 0
        (![2, 3, 0, 1, 4, 5] : Fin 6 → Fin 6) (by decide))

set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.rootSecondSpineEvent_collapsed
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.rootSecondSpine_cert_of_walks
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.rootSecondSpineEventK_subset_cert
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.rootSecondSpineEventK_le_prod
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.rootSecondSpineSlot_peel
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.rootSecondSpineSlot_peel_chain
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.rootSecondSpineSlot_tsum
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.rootSecondSpineSlot_tsum_root_chain
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.rootSecondSpineSlot_tsum_fin6_perm
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.rootSecondSpineSlot_tsum_root_chain_fin6_perm
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.rootSecondSpineSlot_tsum_fin6_reindex
set_option linter.hashCommand false in
#print axioms
  PercLib.CriticalLRP.SixPoint.MixedSixth.rootSecondSpineSlot_tsum_root_chain_fin6_reindex
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.rootSecondSpineEventK_le_prod_fin6
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.rootSecondSpineEventK_tsum_le

end PercLib.CriticalLRP.SixPoint.MixedSixth
