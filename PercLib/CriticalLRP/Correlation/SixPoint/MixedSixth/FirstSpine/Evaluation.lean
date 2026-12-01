/-
Accepted and independently rebuilt from Ultramath `smx44ymlk`, member `m6`.
Production review base `1970065a79e6ee1752b40ff93d4b3c0c48410518`;
reviewed scratch source `.ultramath/smx44ymlk/m6/FirstSpine/Evaluation.lean`.
-/
module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.FirstSpine.Defs

/-!
Peel evaluations for the first-spine diagram

The two joint pairs evaluate to native second moments and the five residual links to
susceptibilities, both when the origin is on a joint and when it is on the residual chain.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal BigOperators
open PercLib.Percolation.Bond
open PercLib.Probability
open PercLib.CriticalLRP.TreeExpansion
open PercLib.CriticalLRP.TreeExpansion.FivePoint

namespace PercLib.CriticalLRP.SixPoint.MixedSixth

variable {V : Type*}

/-- Exact peel at a root on the joint centred at `c'`. The summation order is
`c',b1,v,b3,b4,c,b2,t,s`. -/
theorem firstSpineSlot_peel [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (o : V) :
    (∑' c', ∑' b1, ∑' v, ∑' b3, ∑' b4, ∑' c, ∑' b2, ∑' t, ∑' s,
        firstSpineProd π o b1 b2 b3 b4 t s v c c') =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  classical
  set X : ℝ≥0∞ := ∑' x, tau π 0 x with hX
  have hs : ∀ c' b1 v b3 b4 c b2 t : V,
      (∑' s, firstSpineProd π o b1 b2 b3 b4 t s v c c') =
        jointP π b3 b4 v * (jointP π o b1 c' *
          (tau π b2 c * (tau π c v * (tau π t c * (tau π v c' * X))))) := by
    intro c' b1 v b3 b4 c b2 t
    rw [show (∑' s, firstSpineProd π o b1 b2 b3 b4 t s v c c') =
        ∑' s, (jointP π b3 b4 v * (jointP π o b1 c' *
          (tau π b2 c * (tau π c v * (tau π t c * tau π v c'))))) * tau π s c' from
      tsum_congr fun s => by simp only [firstSpineProd]; ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq c', ← hX]
    ring
  have ht : ∀ c' b1 v b3 b4 c b2 : V,
      (∑' t, jointP π b3 b4 v * (jointP π o b1 c' *
          (tau π b2 c * (tau π c v * (tau π t c * (tau π v c' * X)))))) =
        jointP π b3 b4 v * (jointP π o b1 c' *
          (tau π b2 c * (tau π c v * (tau π v c' * X ^ 2)))) := by
    intro c' b1 v b3 b4 c b2
    rw [show (∑' t, jointP π b3 b4 v * (jointP π o b1 c' *
        (tau π b2 c * (tau π c v * (tau π t c * (tau π v c' * X)))))) =
        ∑' t, (jointP π b3 b4 v * (jointP π o b1 c' *
          (tau π b2 c * (tau π c v * (tau π v c' * X))))) * tau π t c from
      tsum_congr fun t => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq c, ← hX]
    ring
  have hb2 : ∀ c' b1 v b3 b4 c : V,
      (∑' b2, jointP π b3 b4 v * (jointP π o b1 c' *
          (tau π b2 c * (tau π c v * (tau π v c' * X ^ 2))))) =
        jointP π b3 b4 v * (jointP π o b1 c' *
          (tau π c v * (tau π v c' * X ^ 3))) := by
    intro c' b1 v b3 b4 c
    rw [show (∑' b2, jointP π b3 b4 v * (jointP π o b1 c' *
        (tau π b2 c * (tau π c v * (tau π v c' * X ^ 2))))) =
        ∑' b2, (jointP π b3 b4 v * (jointP π o b1 c' *
          (tau π c v * (tau π v c' * X ^ 2)))) * tau π b2 c from
      tsum_congr fun b2 => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq c, ← hX]
    ring
  have hc : ∀ c' b1 v b3 b4 : V,
      (∑' c, jointP π b3 b4 v * (jointP π o b1 c' *
          (tau π c v * (tau π v c' * X ^ 3)))) =
        jointP π b3 b4 v * (jointP π o b1 c' * (tau π v c' * X ^ 4)) := by
    intro c' b1 v b3 b4
    rw [show (∑' c, jointP π b3 b4 v * (jointP π o b1 c' *
        (tau π c v * (tau π v c' * X ^ 3)))) =
        ∑' c, (jointP π b3 b4 v * (jointP π o b1 c' * (tau π v c' * X ^ 3))) *
          tau π c v from tsum_congr fun c => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq v, ← hX]
    ring
  have hb34 : ∀ c' b1 v : V,
      (∑' b3, ∑' b4, jointP π b3 b4 v *
          (jointP π o b1 c' * (tau π v c' * X ^ 4))) =
        jointP π o b1 c' * (secondMoment π 0 * (tau π v c' * X ^ 4)) := by
    intro c' b1 v
    rw [show (∑' b3, ∑' b4, jointP π b3 b4 v *
        (jointP π o b1 c' * (tau π v c' * X ^ 4))) =
        ∑' b3, ∑' b4, (jointP π o b1 c' * (tau π v c' * X ^ 4)) *
          jointP π b3 b4 v from
      tsum_congr fun b3 => tsum_congr fun b4 => by ring]
    simp only [ENNReal.tsum_mul_left]
    rw [← secondMoment_eq π v, secondMoment_root_independent π hq v]
    ring
  have hv : ∀ c' b1 : V,
      (∑' v, jointP π o b1 c' * (secondMoment π 0 * (tau π v c' * X ^ 4))) =
        jointP π o b1 c' * (secondMoment π 0 * X ^ 5) := by
    intro c' b1
    rw [show (∑' v, jointP π o b1 c' * (secondMoment π 0 * (tau π v c' * X ^ 4))) =
        ∑' v, (jointP π o b1 c' * (secondMoment π 0 * X ^ 4)) * tau π v c' from
      tsum_congr fun v => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq c', ← hX]
    ring
  have hb1c' : (∑' c', ∑' b1, jointP π o b1 c' * (secondMoment π 0 * X ^ 5)) =
      secondMoment π 0 * (secondMoment π 0 * X ^ 5) := by
    rw [show (∑' c', ∑' b1, jointP π o b1 c' * (secondMoment π 0 * X ^ 5)) =
        ∑' c', ∑' b1, (secondMoment π 0 * X ^ 5) * jointP π o b1 c' from
      tsum_congr fun c' => tsum_congr fun b1 => by ring]
    simp only [ENNReal.tsum_mul_left]
    rw [show (∑' c', ∑' b1, jointP π o b1 c') = secondMoment π 0 from
      tsum_jointP_centre π hq o]
    ring
  rw [tsum_congr fun c' => tsum_congr fun b1 => tsum_congr fun v =>
      tsum_congr fun b3 => tsum_congr fun b4 => tsum_congr fun c =>
      tsum_congr fun b2 => tsum_congr fun t => hs c' b1 v b3 b4 c b2 t]
  rw [tsum_congr fun c' => tsum_congr fun b1 => tsum_congr fun v =>
      tsum_congr fun b3 => tsum_congr fun b4 => tsum_congr fun c =>
      tsum_congr fun b2 => ht c' b1 v b3 b4 c b2]
  rw [tsum_congr fun c' => tsum_congr fun b1 => tsum_congr fun v =>
      tsum_congr fun b3 => tsum_congr fun b4 => tsum_congr fun c => hb2 c' b1 v b3 b4 c]
  rw [tsum_congr fun c' => tsum_congr fun b1 => tsum_congr fun v =>
      tsum_congr fun b3 => tsum_congr fun b4 => hc c' b1 v b3 b4]
  rw [tsum_congr fun c' => tsum_congr fun b1 => tsum_congr fun v => hb34 c' b1 v]
  rw [tsum_congr fun c' => tsum_congr fun b1 => hv c' b1]
  rw [hb1c']
  ring

set_option maxHeartbeats 800000 in
-- Definitional reduction of the explicit nine-coordinate permutation is expensive.
/-- The source-order free-terminal sum at a root on a joint. -/
theorem firstSpineSlot_tsum [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (o : V) :
    (∑' b1, ∑' b2, ∑' b3, ∑' b4, ∑' t, ∑' s,
      firstSpineSlot π o b1 b2 b3 b4 t s) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  refine Eq.trans ?_ (firstSpineSlot_peel π hq o)
  simp only [firstSpineSlot]
  exact tsum_nine_perm firstSpinePerm
    (H := fun y0 y1 y2 y3 y4 y5 y6 y7 y8 =>
      firstSpineProd π o y1 y6 y3 y4 y7 y8 y2 y5 y0)

/-- Exact peel when the root is at `b2`, on the residual chain. The summation order is
`c,v,b3,b4,c',b0,b1,t,s`. -/
theorem firstSpineSlot_peel_chain [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (r : V) :
    (∑' c, ∑' v, ∑' b3, ∑' b4, ∑' c', ∑' b0, ∑' b1, ∑' t, ∑' s,
        firstSpineProd π b0 b1 r b3 b4 t s v c c') =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  classical
  set X : ℝ≥0∞ := ∑' x, tau π 0 x with hX
  have hs : ∀ c v b3 b4 c' b0 b1 t : V,
      (∑' s, firstSpineProd π b0 b1 r b3 b4 t s v c c') =
        jointP π b3 b4 v * (jointP π b0 b1 c' *
          (tau π r c * (tau π c v * (tau π t c * (tau π v c' * X))))) := by
    intro c v b3 b4 c' b0 b1 t
    rw [show (∑' s, firstSpineProd π b0 b1 r b3 b4 t s v c c') =
        ∑' s, (jointP π b3 b4 v * (jointP π b0 b1 c' *
          (tau π r c * (tau π c v * (tau π t c * tau π v c'))))) * tau π s c' from
      tsum_congr fun s => by simp only [firstSpineProd]; ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq c', ← hX]
    ring
  have ht : ∀ c v b3 b4 c' b0 b1 : V,
      (∑' t, jointP π b3 b4 v * (jointP π b0 b1 c' *
          (tau π r c * (tau π c v * (tau π t c * (tau π v c' * X)))))) =
        jointP π b3 b4 v * (jointP π b0 b1 c' *
          (tau π r c * (tau π c v * (tau π v c' * X ^ 2)))) := by
    intro c v b3 b4 c' b0 b1
    rw [show (∑' t, jointP π b3 b4 v * (jointP π b0 b1 c' *
        (tau π r c * (tau π c v * (tau π t c * (tau π v c' * X)))))) =
        ∑' t, (jointP π b3 b4 v * (jointP π b0 b1 c' *
          (tau π r c * (tau π c v * (tau π v c' * X))))) * tau π t c from
      tsum_congr fun t => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq c, ← hX]
    ring
  have hb01 : ∀ c v b3 b4 c' : V,
      (∑' b0, ∑' b1, jointP π b3 b4 v * (jointP π b0 b1 c' *
          (tau π r c * (tau π c v * (tau π v c' * X ^ 2))))) =
        jointP π b3 b4 v * (secondMoment π 0 *
          (tau π r c * (tau π c v * (tau π v c' * X ^ 2)))) := by
    intro c v b3 b4 c'
    rw [show (∑' b0, ∑' b1, jointP π b3 b4 v * (jointP π b0 b1 c' *
        (tau π r c * (tau π c v * (tau π v c' * X ^ 2))))) =
        ∑' b0, ∑' b1, (jointP π b3 b4 v *
          (tau π r c * (tau π c v * (tau π v c' * X ^ 2)))) * jointP π b0 b1 c' from
      tsum_congr fun b0 => tsum_congr fun b1 => by ring]
    simp only [ENNReal.tsum_mul_left]
    rw [← secondMoment_eq π c', secondMoment_root_independent π hq c']
    ring
  have hc' : ∀ c v b3 b4 : V,
      (∑' c', jointP π b3 b4 v * (secondMoment π 0 *
          (tau π r c * (tau π c v * (tau π v c' * X ^ 2))))) =
        jointP π b3 b4 v * (secondMoment π 0 * (tau π r c * (tau π c v * X ^ 3))) := by
    intro c v b3 b4
    rw [show (∑' c', jointP π b3 b4 v * (secondMoment π 0 *
        (tau π r c * (tau π c v * (tau π v c' * X ^ 2))))) =
        ∑' c', (jointP π b3 b4 v * (secondMoment π 0 *
          (tau π r c * (tau π c v * X ^ 2)))) * tau π v c' from
      tsum_congr fun c' => by ring]
    rw [ENNReal.tsum_mul_left, tau_row π hq v, ← hX]
    ring
  have hb34 : ∀ c v : V,
      (∑' b3, ∑' b4, jointP π b3 b4 v *
          (secondMoment π 0 * (tau π r c * (tau π c v * X ^ 3)))) =
        secondMoment π 0 * (secondMoment π 0 * (tau π r c * (tau π c v * X ^ 3))) := by
    intro c v
    rw [show (∑' b3, ∑' b4, jointP π b3 b4 v *
        (secondMoment π 0 * (tau π r c * (tau π c v * X ^ 3)))) =
        ∑' b3, ∑' b4, (secondMoment π 0 * (tau π r c * (tau π c v * X ^ 3))) *
          jointP π b3 b4 v from
      tsum_congr fun b3 => tsum_congr fun b4 => by ring]
    simp only [ENNReal.tsum_mul_left]
    rw [← secondMoment_eq π v, secondMoment_root_independent π hq v]
    ring
  have hv : ∀ c : V,
      (∑' v, secondMoment π 0 * (secondMoment π 0 * (tau π r c * (tau π c v * X ^ 3)))) =
        secondMoment π 0 * (secondMoment π 0 * (tau π r c * X ^ 4)) := by
    intro c
    rw [show (∑' v, secondMoment π 0 * (secondMoment π 0 *
        (tau π r c * (tau π c v * X ^ 3)))) =
        ∑' v, (secondMoment π 0 * (secondMoment π 0 * (tau π r c * X ^ 3))) * tau π c v from
      tsum_congr fun v => by ring]
    rw [ENNReal.tsum_mul_left, tau_row π hq c, ← hX]
    ring
  have hc : (∑' c, secondMoment π 0 * (secondMoment π 0 * (tau π r c * X ^ 4))) =
      secondMoment π 0 * (secondMoment π 0 * X ^ 5) := by
    rw [show (∑' c, secondMoment π 0 * (secondMoment π 0 * (tau π r c * X ^ 4))) =
        ∑' c, (secondMoment π 0 * (secondMoment π 0 * X ^ 4)) * tau π r c from
      tsum_congr fun c => by ring]
    rw [ENNReal.tsum_mul_left, tau_row π hq r, ← hX]
    ring
  rw [tsum_congr fun c => tsum_congr fun v => tsum_congr fun b3 => tsum_congr fun b4 =>
      tsum_congr fun c' => tsum_congr fun b0 => tsum_congr fun b1 => tsum_congr fun t =>
        hs c v b3 b4 c' b0 b1 t]
  rw [tsum_congr fun c => tsum_congr fun v => tsum_congr fun b3 => tsum_congr fun b4 =>
      tsum_congr fun c' => tsum_congr fun b0 => tsum_congr fun b1 => ht c v b3 b4 c' b0 b1]
  rw [tsum_congr fun c => tsum_congr fun v => tsum_congr fun b3 => tsum_congr fun b4 =>
      tsum_congr fun c' => hb01 c v b3 b4 c']
  rw [tsum_congr fun c => tsum_congr fun v => tsum_congr fun b3 => tsum_congr fun b4 =>
      hc' c v b3 b4]
  rw [tsum_congr fun c => tsum_congr fun v => hb34 c v]
  rw [tsum_congr fun c => hv c]
  rw [hc]
  ring

set_option maxHeartbeats 800000 in
-- Definitional reduction of the explicit nine-coordinate permutation is expensive.
/-- Root-on-chain form of `firstSpineSlot_tsum`. -/
theorem firstSpineSlot_tsum_root_chain [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (r : V) :
    (∑' b0, ∑' b1, ∑' b3, ∑' b4, ∑' t, ∑' s,
      firstSpineSlot π b0 b1 r b3 b4 t s) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  refine Eq.trans ?_ (firstSpineSlot_peel_chain π hq r)
  simp only [firstSpineSlot]
  exact tsum_nine_perm firstSpineChainPerm
    (H := fun y0 y1 y2 y3 y4 y5 y6 y7 y8 =>
      firstSpineProd π y5 y6 r y2 y3 y7 y8 y1 y0 y4)

end PercLib.CriticalLRP.SixPoint.MixedSixth
