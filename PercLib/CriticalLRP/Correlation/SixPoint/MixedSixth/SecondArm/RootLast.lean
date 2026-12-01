/-
Accepted and independently rebuilt from Ultramath `smx52mqyn`, member `m4`.
Production review base `2aa944bc412e387592af74a505c0c93eb3896598`;
reviewed source archive `SecondArm-packet.tar.gz`, item `SecondArm/RootLast.lean`.

-/

module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.SecondArm.Defs

/-!
# Residual-second evaluation with the root on the last attachment

The existing residual-second root-chain lemma fixes `b₂`.  The same-arm transports
instead place the root on `s`.  This file proves that exact evaluation by peeling the
leaves `t,b₂`, the two joint pairs, and then `v,c,c'`.  All sums are in `ℝ≥0∞`.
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

/-- Exact residual-second peel with `s = r`.  The summation order is
`c',c,v,b4,b3,b1,b0,b2,t`. -/
theorem residualSecondSlot_peel_root_last [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (r : V) :
    (∑' c', ∑' c, ∑' v, ∑' b4, ∑' b3, ∑' b1, ∑' b0, ∑' b2, ∑' t,
        residualSecondProd π b0 b1 b2 b3 b4 t r v c c') =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  classical
  set X : ℝ≥0∞ := ∑' x, tau π 0 x with hX
  have ht : ∀ c' c v b4 b3 b1 b0 b2 : V,
      (∑' t, residualSecondProd π b0 b1 b2 b3 b4 t r v c c') =
        jointP π b0 b1 v * (jointP π b3 b4 v *
          (tau π b2 c * (tau π c v * (tau π c' c * (tau π r c' * X))))) := by
    intro c' c v b4 b3 b1 b0 b2
    rw [show (∑' t, residualSecondProd π b0 b1 b2 b3 b4 t r v c c') =
        ∑' t, (jointP π b0 b1 v * (jointP π b3 b4 v *
          (tau π b2 c * (tau π c v * (tau π c' c * tau π r c'))))) * tau π t c' from
      tsum_congr fun t => by simp only [residualSecondProd]; ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq c']
    rw [← hX]
    ring
  have hb2 : ∀ c' c v b4 b3 b1 b0 : V,
      (∑' b2, jointP π b0 b1 v * (jointP π b3 b4 v *
          (tau π b2 c * (tau π c v * (tau π c' c * (tau π r c' * X)))))) =
        jointP π b0 b1 v * (jointP π b3 b4 v *
          (tau π c v * (tau π c' c * (tau π r c' * X ^ 2)))) := by
    intro c' c v b4 b3 b1 b0
    rw [show (∑' b2, jointP π b0 b1 v * (jointP π b3 b4 v *
        (tau π b2 c * (tau π c v * (tau π c' c * (tau π r c' * X)))))) =
        ∑' b2, (jointP π b0 b1 v * (jointP π b3 b4 v *
          (tau π c v * (tau π c' c * (tau π r c' * X))))) * tau π b2 c from
      tsum_congr fun b2 => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq c]
    rw [← hX]
    ring
  have hb01 : ∀ c' c v b4 b3 : V,
      (∑' b1, ∑' b0, jointP π b0 b1 v * (jointP π b3 b4 v *
          (tau π c v * (tau π c' c * (tau π r c' * X ^ 2))))) =
        jointP π b3 b4 v * (secondMoment π 0 *
          (tau π c v * (tau π c' c * (tau π r c' * X ^ 2)))) := by
    intro c' c v b4 b3
    rw [show (∑' b1, ∑' b0, jointP π b0 b1 v * (jointP π b3 b4 v *
        (tau π c v * (tau π c' c * (tau π r c' * X ^ 2))))) =
        ∑' b1, ∑' b0, (jointP π b3 b4 v *
          (tau π c v * (tau π c' c * (tau π r c' * X ^ 2)))) * jointP π b0 b1 v from
      tsum_congr fun b1 => tsum_congr fun b0 => by ring]
    simp only [ENNReal.tsum_mul_left]
    rw [show (∑' b1, ∑' b0, jointP π b0 b1 v) = ∑' a, ∑' b, jointP π a b v from
      ENNReal.tsum_comm]
    rw [← secondMoment_eq π v, secondMoment_root_independent π hq v]
    ring
  have hb34 : ∀ c' c v : V,
      (∑' b4, ∑' b3, jointP π b3 b4 v * (secondMoment π 0 *
          (tau π c v * (tau π c' c * (tau π r c' * X ^ 2))))) =
        secondMoment π 0 * (secondMoment π 0 *
          (tau π c v * (tau π c' c * (tau π r c' * X ^ 2)))) := by
    intro c' c v
    rw [show (∑' b4, ∑' b3, jointP π b3 b4 v * (secondMoment π 0 *
        (tau π c v * (tau π c' c * (tau π r c' * X ^ 2))))) =
        ∑' b4, ∑' b3, (secondMoment π 0 *
          (tau π c v * (tau π c' c * (tau π r c' * X ^ 2)))) * jointP π b3 b4 v from
      tsum_congr fun b4 => tsum_congr fun b3 => by ring]
    simp only [ENNReal.tsum_mul_left]
    rw [show (∑' b4, ∑' b3, jointP π b3 b4 v) = ∑' a, ∑' b, jointP π a b v from
      ENNReal.tsum_comm]
    rw [← secondMoment_eq π v, secondMoment_root_independent π hq v]
    ring
  have hv : ∀ c' c : V,
      (∑' v, secondMoment π 0 * (secondMoment π 0 *
          (tau π c v * (tau π c' c * (tau π r c' * X ^ 2))))) =
        secondMoment π 0 * (secondMoment π 0 *
          (tau π c' c * (tau π r c' * X ^ 3))) := by
    intro c' c
    rw [show (∑' v, secondMoment π 0 * (secondMoment π 0 *
        (tau π c v * (tau π c' c * (tau π r c' * X ^ 2))))) =
        ∑' v, (secondMoment π 0 * (secondMoment π 0 *
          (tau π c' c * (tau π r c' * X ^ 2)))) * tau π c v from
      tsum_congr fun v => by ring]
    rw [ENNReal.tsum_mul_left, tau_row π hq c]
    rw [← hX]
    ring
  have hc : ∀ c' : V,
      (∑' c, secondMoment π 0 * (secondMoment π 0 *
          (tau π c' c * (tau π r c' * X ^ 3)))) =
        secondMoment π 0 * (secondMoment π 0 * (tau π r c' * X ^ 4)) := by
    intro c'
    rw [show (∑' c, secondMoment π 0 * (secondMoment π 0 *
        (tau π c' c * (tau π r c' * X ^ 3)))) =
        ∑' c, (secondMoment π 0 * (secondMoment π 0 *
          (tau π r c' * X ^ 3))) * tau π c' c from
      tsum_congr fun c => by ring]
    rw [ENNReal.tsum_mul_left, tau_row π hq c']
    rw [← hX]
    ring
  have hc' : (∑' c', secondMoment π 0 * (secondMoment π 0 * (tau π r c' * X ^ 4))) =
      secondMoment π 0 * (secondMoment π 0 * X ^ 5) := by
    rw [show (∑' c', secondMoment π 0 * (secondMoment π 0 * (tau π r c' * X ^ 4))) =
        ∑' c', (secondMoment π 0 * (secondMoment π 0 * X ^ 4)) * tau π r c' from
      tsum_congr fun c' => by ring]
    rw [ENNReal.tsum_mul_left, tau_row π hq r]
    rw [← hX]
    ring
  rw [tsum_congr fun c' => tsum_congr fun c => tsum_congr fun v =>
      tsum_congr fun b4 => tsum_congr fun b3 => tsum_congr fun b1 =>
      tsum_congr fun b0 => tsum_congr fun b2 => ht c' c v b4 b3 b1 b0 b2]
  rw [tsum_congr fun c' => tsum_congr fun c => tsum_congr fun v =>
      tsum_congr fun b4 => tsum_congr fun b3 => tsum_congr fun b1 =>
      tsum_congr fun b0 => hb2 c' c v b4 b3 b1 b0]
  rw [tsum_congr fun c' => tsum_congr fun c => tsum_congr fun v =>
      tsum_congr fun b4 => tsum_congr fun b3 => hb01 c' c v b4 b3]
  rw [tsum_congr fun c' => tsum_congr fun c => tsum_congr fun v => hb34 c' c v]
  rw [tsum_congr fun c' => tsum_congr fun c => hv c' c]
  rw [tsum_congr fun c' => hc c']
  rw [hc']
  ring

/-- Source terminal order with the terminal `s` fixed at `r`. -/
theorem residualSecondSlot_tsum_root_last [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (r : V) :
    (∑' b0, ∑' b1, ∑' b2, ∑' b3, ∑' b4, ∑' t,
      residualSecondSlot π b0 b1 b2 b3 b4 t r) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  refine Eq.trans ?_ (residualSecondSlot_peel_root_last π hq r)
  simp only [residualSecondSlot]
  exact (tsum_nine_perm
    secondArmRootLastPerm
    (H := fun y0 y1 y2 y3 y4 y5 y6 y7 y8 =>
      residualSecondProd π y0 y1 y2 y3 y4 y5 r y6 y7 y8)).symm

/-- Finite-terminal permutation form of the root-last evaluation. -/
theorem residualSecondSlot_tsum_root_last_fin6_perm [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (r : V)
    (σ : Equiv.Perm (Fin 6)) :
    (∑' L : Fin 6 → V, residualSecondSlot π
      (L (σ 0)) (L (σ 1)) (L (σ 2)) (L (σ 3)) (L (σ 4)) (L (σ 5)) r) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  calc
    _ = ∑' L : Fin 6 → V, residualSecondSlot π
        (L 0) (L 1) (L 2) (L 3) (L 4) (L 5) r :=
      PercLib.CriticalLRP.TreeExpansion.HubK2.tsum_fin6_perm σ _
    _ = ∑' b0, ∑' b1, ∑' b2, ∑' b3, ∑' b4, ∑' t,
        residualSecondSlot π b0 b1 b2 b3 b4 t r :=
      PercLib.CriticalLRP.TreeExpansion.HubK2.tsum_fin6 _
    _ = _ := residualSecondSlot_tsum_root_last π hq r

/-- Plain-function version of `residualSecondSlot_tsum_root_last_fin6_perm`. -/
theorem residualSecondSlot_tsum_root_last_fin6_reindex [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (r : V)
    (f : Fin 6 → Fin 6) (hf : Function.Bijective f) :
    (∑' L : Fin 6 → V, residualSecondSlot π
      (L (f 0)) (L (f 1)) (L (f 2)) (L (f 3)) (L (f 4)) (L (f 5)) r) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 :=
  residualSecondSlot_tsum_root_last_fin6_perm π hq r (Equiv.ofBijective f hf)

set_option linter.hashCommand false in
#print axioms residualSecondSlot_tsum_root_last

end PercLib.CriticalLRP.SixPoint.MixedSixth
