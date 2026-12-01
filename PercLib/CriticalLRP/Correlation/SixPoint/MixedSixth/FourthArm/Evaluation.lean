/- Exact peel evaluations for the j = 2, i = 4 mixed-sixth diagram. -/
module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.FourthArm.Realization

/-!
Both root roles are evaluated.  The two joint pairs give native second moments and the
five residual links give susceptibilities.  All identities are in `ℝ≥0∞`; no moment is
assumed finite.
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

variable {V : Type*}

/-- Exact peel at a root on the first joint.  The summation order is
`v,b1,w,b4,s,c,b2,t,b3`. -/
theorem fourthArmSlot_peel [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (o : V) :
    (∑' v, ∑' b1, ∑' w, ∑' b4, ∑' s, ∑' c, ∑' b2, ∑' t, ∑' b3,
        fourthArmProd π o b1 b2 b3 b4 t s v w c) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  classical
  set X : ℝ≥0∞ := ∑' x, tau π 0 x with hX
  have hb3 : ∀ v b1 w b4 s c b2 t : V,
      (∑' b3, fourthArmProd π o b1 b2 b3 b4 t s v w c) =
        jointP π o b1 v * (jointP π b4 s w *
          (tau π b2 c * (tau π c v * (tau π t c * (tau π v w * X))))) := by
    intro v b1 w b4 s c b2 t
    rw [show (∑' b3, fourthArmProd π o b1 b2 b3 b4 t s v w c) =
        ∑' b3, (jointP π o b1 v * (jointP π b4 s w *
          (tau π b2 c * (tau π c v * (tau π t c * tau π v w))))) * tau π b3 w from
      tsum_congr fun b3 => by simp only [fourthArmProd]; ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq w, ← hX]
    ring
  have ht : ∀ v b1 w b4 s c b2 : V,
      (∑' t, jointP π o b1 v * (jointP π b4 s w *
          (tau π b2 c * (tau π c v * (tau π t c * (tau π v w * X)))))) =
        jointP π o b1 v * (jointP π b4 s w *
          (tau π b2 c * (tau π c v * (tau π v w * X ^ 2)))) := by
    intro v b1 w b4 s c b2
    rw [show (∑' t, jointP π o b1 v * (jointP π b4 s w *
        (tau π b2 c * (tau π c v * (tau π t c * (tau π v w * X)))))) =
        ∑' t, (jointP π o b1 v * (jointP π b4 s w *
          (tau π b2 c * (tau π c v * (tau π v w * X))))) * tau π t c from
      tsum_congr fun t => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq c, ← hX]
    ring
  have hb2 : ∀ v b1 w b4 s c : V,
      (∑' b2, jointP π o b1 v * (jointP π b4 s w *
          (tau π b2 c * (tau π c v * (tau π v w * X ^ 2))))) =
        jointP π o b1 v * (jointP π b4 s w *
          (tau π c v * (tau π v w * X ^ 3))) := by
    intro v b1 w b4 s c
    rw [show (∑' b2, jointP π o b1 v * (jointP π b4 s w *
        (tau π b2 c * (tau π c v * (tau π v w * X ^ 2))))) =
        ∑' b2, (jointP π o b1 v * (jointP π b4 s w *
          (tau π c v * (tau π v w * X ^ 2)))) * tau π b2 c from
      tsum_congr fun b2 => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq c, ← hX]
    ring
  have hc : ∀ v b1 w b4 s : V,
      (∑' c, jointP π o b1 v * (jointP π b4 s w *
          (tau π c v * (tau π v w * X ^ 3)))) =
        jointP π o b1 v * (jointP π b4 s w * (tau π v w * X ^ 4)) := by
    intro v b1 w b4 s
    rw [show (∑' c, jointP π o b1 v * (jointP π b4 s w *
        (tau π c v * (tau π v w * X ^ 3)))) =
        ∑' c, (jointP π o b1 v * (jointP π b4 s w * (tau π v w * X ^ 3))) *
          tau π c v from tsum_congr fun c => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq v, ← hX]
    ring
  have hb4s : ∀ v b1 w : V,
      (∑' b4, ∑' s, jointP π o b1 v *
          (jointP π b4 s w * (tau π v w * X ^ 4))) =
        jointP π o b1 v * (secondMoment π 0 * (tau π v w * X ^ 4)) := by
    intro v b1 w
    rw [show (∑' b4, ∑' s, jointP π o b1 v *
        (jointP π b4 s w * (tau π v w * X ^ 4))) =
        ∑' b4, ∑' s, (jointP π o b1 v * (tau π v w * X ^ 4)) *
          jointP π b4 s w from
      tsum_congr fun b4 => tsum_congr fun s => by ring]
    simp only [ENNReal.tsum_mul_left]
    rw [← secondMoment_eq π w, secondMoment_root_independent π hq w]
    ring
  have hw : ∀ v b1 : V,
      (∑' w, jointP π o b1 v * (secondMoment π 0 * (tau π v w * X ^ 4))) =
        jointP π o b1 v * (secondMoment π 0 * X ^ 5) := by
    intro v b1
    rw [show (∑' w, jointP π o b1 v * (secondMoment π 0 * (tau π v w * X ^ 4))) =
        ∑' w, (jointP π o b1 v * (secondMoment π 0 * X ^ 4)) * tau π v w from
      tsum_congr fun w => by ring]
    rw [ENNReal.tsum_mul_left, tau_row π hq v, ← hX]
    ring
  have hb1v : (∑' v, ∑' b1, jointP π o b1 v * (secondMoment π 0 * X ^ 5)) =
      secondMoment π 0 * (secondMoment π 0 * X ^ 5) := by
    rw [show (∑' v, ∑' b1, jointP π o b1 v * (secondMoment π 0 * X ^ 5)) =
        ∑' v, ∑' b1, (secondMoment π 0 * X ^ 5) * jointP π o b1 v from
      tsum_congr fun v => tsum_congr fun b1 => by ring]
    simp only [ENNReal.tsum_mul_left]
    rw [show (∑' v, ∑' b1, jointP π o b1 v) = secondMoment π 0 from
      tsum_jointP_centre π hq o]
    ring
  rw [tsum_congr fun v => tsum_congr fun b1 => tsum_congr fun w => tsum_congr fun b4 =>
      tsum_congr fun s => tsum_congr fun c => tsum_congr fun b2 => tsum_congr fun t =>
        hb3 v b1 w b4 s c b2 t]
  rw [tsum_congr fun v => tsum_congr fun b1 => tsum_congr fun w => tsum_congr fun b4 =>
      tsum_congr fun s => tsum_congr fun c => tsum_congr fun b2 => ht v b1 w b4 s c b2]
  rw [tsum_congr fun v => tsum_congr fun b1 => tsum_congr fun w => tsum_congr fun b4 =>
      tsum_congr fun s => tsum_congr fun c => hb2 v b1 w b4 s c]
  rw [tsum_congr fun v => tsum_congr fun b1 => tsum_congr fun w => tsum_congr fun b4 =>
      tsum_congr fun s => hc v b1 w b4 s]
  rw [tsum_congr fun v => tsum_congr fun b1 => tsum_congr fun w => hb4s v b1 w]
  rw [tsum_congr fun v => tsum_congr fun b1 => hw v b1]
  rw [hb1v]
  ring

set_option maxHeartbeats 800000 in
-- Definitional reduction of the explicit nine-coordinate permutation is expensive.
/-- The source-order free-terminal sum at a root on the first joint. -/
theorem fourthArmSlot_tsum [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (o : V) :
    (∑' b1, ∑' b2, ∑' b3, ∑' b4, ∑' t, ∑' s,
      fourthArmSlot π o b1 b2 b3 b4 t s) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  refine Eq.trans ?_ (fourthArmSlot_peel π hq o)
  simp only [fourthArmSlot]
  exact tsum_nine_perm fourthArmPerm
    (H := fun y0 y1 y2 y3 y4 y5 y6 y7 y8 =>
      fourthArmProd π o y1 y6 y8 y3 y7 y4 y0 y2 y5)

/-- Exact peel when the root is at `b2`, on the residual chain.  The summation order is
`c,v,b0,b1,w,b4,s,t,b3`. -/
theorem fourthArmSlot_peel_chain [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (r : V) :
    (∑' c, ∑' v, ∑' b0, ∑' b1, ∑' w, ∑' b4, ∑' s, ∑' t, ∑' b3,
        fourthArmProd π b0 b1 r b3 b4 t s v w c) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  classical
  set X : ℝ≥0∞ := ∑' x, tau π 0 x with hX
  have hb3 : ∀ c v b0 b1 w b4 s t : V,
      (∑' b3, fourthArmProd π b0 b1 r b3 b4 t s v w c) =
        jointP π b0 b1 v * (jointP π b4 s w *
          (tau π r c * (tau π c v * (tau π t c * (tau π v w * X))))) := by
    intro c v b0 b1 w b4 s t
    rw [show (∑' b3, fourthArmProd π b0 b1 r b3 b4 t s v w c) =
        ∑' b3, (jointP π b0 b1 v * (jointP π b4 s w *
          (tau π r c * (tau π c v * (tau π t c * tau π v w))))) * tau π b3 w from
      tsum_congr fun b3 => by simp only [fourthArmProd]; ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq w, ← hX]
    ring
  have ht : ∀ c v b0 b1 w b4 s : V,
      (∑' t, jointP π b0 b1 v * (jointP π b4 s w *
          (tau π r c * (tau π c v * (tau π t c * (tau π v w * X)))))) =
        jointP π b0 b1 v * (jointP π b4 s w *
          (tau π r c * (tau π c v * (tau π v w * X ^ 2)))) := by
    intro c v b0 b1 w b4 s
    rw [show (∑' t, jointP π b0 b1 v * (jointP π b4 s w *
        (tau π r c * (tau π c v * (tau π t c * (tau π v w * X)))))) =
        ∑' t, (jointP π b0 b1 v * (jointP π b4 s w *
          (tau π r c * (tau π c v * (tau π v w * X))))) * tau π t c from
      tsum_congr fun t => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq c, ← hX]
    ring
  have hb4s : ∀ c v b0 b1 w : V,
      (∑' b4, ∑' s, jointP π b0 b1 v * (jointP π b4 s w *
          (tau π r c * (tau π c v * (tau π v w * X ^ 2))))) =
        jointP π b0 b1 v * (secondMoment π 0 *
          (tau π r c * (tau π c v * (tau π v w * X ^ 2)))) := by
    intro c v b0 b1 w
    rw [show (∑' b4, ∑' s, jointP π b0 b1 v * (jointP π b4 s w *
        (tau π r c * (tau π c v * (tau π v w * X ^ 2))))) =
        ∑' b4, ∑' s, (jointP π b0 b1 v *
          (tau π r c * (tau π c v * (tau π v w * X ^ 2)))) * jointP π b4 s w from
      tsum_congr fun b4 => tsum_congr fun s => by ring]
    simp only [ENNReal.tsum_mul_left]
    rw [← secondMoment_eq π w, secondMoment_root_independent π hq w]
    ring
  have hw : ∀ c v b0 b1 : V,
      (∑' w, jointP π b0 b1 v * (secondMoment π 0 *
          (tau π r c * (tau π c v * (tau π v w * X ^ 2))))) =
        jointP π b0 b1 v * (secondMoment π 0 * (tau π r c * (tau π c v * X ^ 3))) := by
    intro c v b0 b1
    rw [show (∑' w, jointP π b0 b1 v * (secondMoment π 0 *
        (tau π r c * (tau π c v * (tau π v w * X ^ 2))))) =
        ∑' w, (jointP π b0 b1 v * (secondMoment π 0 *
          (tau π r c * (tau π c v * X ^ 2)))) * tau π v w from
      tsum_congr fun w => by ring]
    rw [ENNReal.tsum_mul_left, tau_row π hq v, ← hX]
    ring
  have hb01 : ∀ c v : V,
      (∑' b0, ∑' b1, jointP π b0 b1 v * (secondMoment π 0 *
          (tau π r c * (tau π c v * X ^ 3)))) =
        secondMoment π 0 * (secondMoment π 0 * (tau π r c * (tau π c v * X ^ 3))) := by
    intro c v
    rw [show (∑' b0, ∑' b1, jointP π b0 b1 v * (secondMoment π 0 *
        (tau π r c * (tau π c v * X ^ 3)))) =
        ∑' b0, ∑' b1, (secondMoment π 0 * (tau π r c * (tau π c v * X ^ 3))) *
          jointP π b0 b1 v from
      tsum_congr fun b0 => tsum_congr fun b1 => by ring]
    simp only [ENNReal.tsum_mul_left]
    rw [← secondMoment_eq π v, secondMoment_root_independent π hq v]
    ring
  have hv : ∀ c : V,
      (∑' v, secondMoment π 0 * (secondMoment π 0 * (tau π r c * (tau π c v * X ^ 3)))) =
        secondMoment π 0 * (secondMoment π 0 * (tau π r c * X ^ 4)) := by
    intro c
    rw [show (∑' v, secondMoment π 0 * (secondMoment π 0 *
        (tau π r c * (tau π c v * X ^ 3)))) =
        ∑' v, (secondMoment π 0 * (secondMoment π 0 * (tau π r c * X ^ 3))) *
          tau π c v from tsum_congr fun v => by ring]
    rw [ENNReal.tsum_mul_left, tau_row π hq c, ← hX]
    ring
  have hc : (∑' c, secondMoment π 0 * (secondMoment π 0 * (tau π r c * X ^ 4))) =
      secondMoment π 0 * (secondMoment π 0 * X ^ 5) := by
    rw [show (∑' c, secondMoment π 0 * (secondMoment π 0 * (tau π r c * X ^ 4))) =
        ∑' c, (secondMoment π 0 * (secondMoment π 0 * X ^ 4)) * tau π r c from
      tsum_congr fun c => by ring]
    rw [ENNReal.tsum_mul_left, tau_row π hq r, ← hX]
    ring
  rw [tsum_congr fun c => tsum_congr fun v => tsum_congr fun b0 => tsum_congr fun b1 =>
      tsum_congr fun w => tsum_congr fun b4 => tsum_congr fun s => tsum_congr fun t =>
        hb3 c v b0 b1 w b4 s t]
  rw [tsum_congr fun c => tsum_congr fun v => tsum_congr fun b0 => tsum_congr fun b1 =>
      tsum_congr fun w => tsum_congr fun b4 => tsum_congr fun s => ht c v b0 b1 w b4 s]
  rw [tsum_congr fun c => tsum_congr fun v => tsum_congr fun b0 => tsum_congr fun b1 =>
      tsum_congr fun w => hb4s c v b0 b1 w]
  rw [tsum_congr fun c => tsum_congr fun v => tsum_congr fun b0 => tsum_congr fun b1 =>
      hw c v b0 b1]
  rw [tsum_congr fun c => tsum_congr fun v => hb01 c v]
  rw [tsum_congr fun c => hv c]
  rw [hc]
  ring

set_option maxHeartbeats 800000 in
-- Definitional reduction of the explicit nine-coordinate permutation is expensive.
/-- Root-on-chain form of `fourthArmSlot_tsum`. -/
theorem fourthArmSlot_tsum_root_chain [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (r : V) :
    (∑' b0, ∑' b1, ∑' b3, ∑' b4, ∑' t, ∑' s,
      fourthArmSlot π b0 b1 r b3 b4 t s) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  refine Eq.trans ?_ (fourthArmSlot_peel_chain π hq r)
  simp only [fourthArmSlot]
  exact tsum_nine_perm fourthArmChainPerm
    (H := fun y0 y1 y2 y3 y4 y5 y6 y7 y8 =>
      fourthArmProd π y2 y3 r y8 y5 y7 y6 y1 y4 y0)

set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.fourthArmSlot_peel
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.fourthArmSlot_tsum
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.fourthArmSlot_peel_chain
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.fourthArmSlot_tsum_root_chain

end PercLib.CriticalLRP.SixPoint.MixedSixth
