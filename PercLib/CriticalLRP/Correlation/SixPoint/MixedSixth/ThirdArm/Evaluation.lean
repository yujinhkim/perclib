/- Exact finite reindexing and peel evaluations for the j = 2, i = 3 diagram. -/
module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.ThirdArm.Realization

/-!
The third-arm slot is the fourth-arm slot with coordinates `b₃,b₄` exchanged.  Composing
with the explicit finite permutation `thirdArmSwap34` therefore gives both exact peel
evaluations from their completed fourth-arm counterparts.  All identities are in `ℝ≥0∞`;
no moment is assumed finite.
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
theorem thirdArmSlot_tsum_fin6_reindex [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (o : V)
    (f : Fin 6 → Fin 6) (hf : Function.Bijective f) :
    (∑' L : Fin 6 → V, thirdArmSlot π o
      (L (f 0)) (L (f 1)) (L (f 2)) (L (f 3)) (L (f 4)) (L (f 5))) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  have hcomp : Function.Bijective (f ∘ thirdArmSwap34) :=
    hf.comp thirdArmSwap34_bijective
  simpa [Function.comp_def, thirdArmSlot_eq_fourthArmSlot_swap, thirdArmSwap34] using
    (fourthArmSlot_tsum_fin6_reindex π hq o (f ∘ thirdArmSwap34) hcomp)

/-- Permutation form of `thirdArmSlot_tsum_fin6_reindex`. -/
theorem thirdArmSlot_tsum_fin6_perm [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (o : V)
    (σ : Equiv.Perm (Fin 6)) :
    (∑' L : Fin 6 → V, thirdArmSlot π o
      (L (σ 0)) (L (σ 1)) (L (σ 2)) (L (σ 3)) (L (σ 4)) (L (σ 5))) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 :=
  thirdArmSlot_tsum_fin6_reindex π hq o σ σ.bijective

/-- Pattern-permuted root-chain evaluation, bundled over `Fin 6 → V`. -/
theorem thirdArmSlot_tsum_root_chain_fin6_reindex [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (r : V)
    (f : Fin 6 → Fin 6) (hf : Function.Bijective f) :
    (∑' L : Fin 6 → V, thirdArmSlot π (L (f 0)) (L (f 1)) r
      (L (f 2)) (L (f 3)) (L (f 4)) (L (f 5))) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  have hcomp : Function.Bijective (f ∘ thirdArmSwap34) :=
    hf.comp thirdArmSwap34_bijective
  simpa [Function.comp_def, thirdArmSlot_eq_fourthArmSlot_swap, thirdArmSwap34] using
    (fourthArmSlot_tsum_root_chain_fin6_reindex π hq r (f ∘ thirdArmSwap34) hcomp)

/-- Permutation form of the root-chain evaluation. -/
theorem thirdArmSlot_tsum_root_chain_fin6_perm [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (r : V)
    (σ : Equiv.Perm (Fin 6)) :
    (∑' L : Fin 6 → V, thirdArmSlot π (L (σ 0)) (L (σ 1)) r
      (L (σ 2)) (L (σ 3)) (L (σ 4)) (L (σ 5))) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 :=
  thirdArmSlot_tsum_root_chain_fin6_reindex π hq r σ σ.bijective

/-- Unbundled source-order evaluation at a root on the first joint. -/
theorem thirdArmSlot_tsum [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (o : V) :
    (∑' b1, ∑' b2, ∑' b3, ∑' b4, ∑' t, ∑' s,
      thirdArmSlot π o b1 b2 b3 b4 t s) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  calc
    _ = ∑' L : Fin 6 → V, thirdArmSlot π o (L 0) (L 1) (L 2) (L 3) (L 4) (L 5) :=
      (PercLib.CriticalLRP.TreeExpansion.HubK2.tsum_fin6 _).symm
    _ = _ := by
      simpa using (thirdArmSlot_tsum_fin6_reindex π hq o (id : Fin 6 → Fin 6)
        Function.bijective_id)

/-- Unbundled source-order evaluation when the root is at `b2`, on the residual chain. -/
theorem thirdArmSlot_tsum_root_chain [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (r : V) :
    (∑' b0, ∑' b1, ∑' b3, ∑' b4, ∑' t, ∑' s,
      thirdArmSlot π b0 b1 r b3 b4 t s) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  calc
    _ = ∑' L : Fin 6 → V, thirdArmSlot π (L 0) (L 1) r (L 2) (L 3) (L 4) (L 5) :=
      (PercLib.CriticalLRP.TreeExpansion.HubK2.tsum_fin6 _).symm
    _ = _ := by
      simpa using (thirdArmSlot_tsum_root_chain_fin6_reindex π hq r (id : Fin 6 → Fin 6)
        Function.bijective_id)

set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.thirdArmSlot_tsum_fin6_reindex
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.thirdArmSlot_tsum_root_chain_fin6_reindex
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.thirdArmSlot_tsum
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.thirdArmSlot_tsum_root_chain

end PercLib.CriticalLRP.SixPoint.MixedSixth
