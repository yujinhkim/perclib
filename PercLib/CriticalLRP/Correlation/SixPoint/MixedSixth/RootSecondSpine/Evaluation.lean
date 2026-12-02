/- Exact ENNReal evaluations for the literal j = 0, i = 6 mixed-sixth class. -/
module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.RootSecondSpine.Defs

/-!
# Peel evaluations for the root/second-spine diagram

All sums are evaluated in `ℝ≥0∞`. Neither proof assumes finiteness of a
second moment or susceptibility.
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

/-- Exact peel with the root on the first joint. The summation order is
`u,t,b1,v,c',b2,b3,b4,s`. -/
theorem rootSecondSpineSlot_peel [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (o : V) :
    (∑' u, ∑' t, ∑' b1, ∑' v, ∑' c', ∑' b2, ∑' b3, ∑' b4, ∑' s,
        rootSecondSpineProd π o b1 b2 b3 b4 t s u v c') =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  classical
  set X : ℝ≥0∞ := ∑' x, tau π 0 x with hX
  have hs : ∀ u t b1 v b2 c' b3 b4 : V,
      (∑' s, rootSecondSpineProd π o b1 b2 b3 b4 t s u v c') =
        jointP π o t u * (jointP π b3 b4 c' *
          (tau π b2 v * (tau π b1 u * (tau π v c' * (tau π u v * X))))) := by
    intro u t b1 v b2 c' b3 b4
    rw [show (∑' s, rootSecondSpineProd π o b1 b2 b3 b4 t s u v c') =
        ∑' s, (jointP π o t u * (jointP π b3 b4 c' *
          (tau π b2 v * (tau π b1 u * (tau π v c' * tau π u v))))) *
            tau π s c' from
      tsum_congr fun s => by simp only [rootSecondSpineProd]; ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq c', ← hX]
    ring
  have hb34 : ∀ u t b1 v b2 c' : V,
      (∑' b3, ∑' b4, jointP π o t u * (jointP π b3 b4 c' *
        (tau π b2 v * (tau π b1 u * (tau π v c' * (tau π u v * X)))))) =
        jointP π o t u * (secondMoment π 0 *
          (tau π b2 v * (tau π b1 u * (tau π v c' * (tau π u v * X))))) := by
    intro u t b1 v b2 c'
    rw [show (∑' b3, ∑' b4, jointP π o t u * (jointP π b3 b4 c' *
        (tau π b2 v * (tau π b1 u * (tau π v c' * (tau π u v * X)))))) =
        ∑' b3, ∑' b4, (jointP π o t u *
          (tau π b2 v * (tau π b1 u * (tau π v c' * (tau π u v * X))))) *
            jointP π b3 b4 c' from
      tsum_congr fun b3 => tsum_congr fun b4 => by ring]
    simp only [ENNReal.tsum_mul_left]
    rw [← secondMoment_eq π c', secondMoment_root_independent π hq c']
    ring
  have hb2 : ∀ u t b1 v c' : V,
      (∑' b2, jointP π o t u * (secondMoment π 0 *
        (tau π b2 v * (tau π b1 u * (tau π v c' * (tau π u v * X)))))) =
        jointP π o t u * (secondMoment π 0 *
          (tau π b1 u * (tau π v c' * (tau π u v * X ^ 2)))) := by
    intro u t b1 v c'
    rw [show (∑' b2, jointP π o t u * (secondMoment π 0 *
        (tau π b2 v * (tau π b1 u * (tau π v c' * (tau π u v * X)))))) =
        ∑' b2, (jointP π o t u * (secondMoment π 0 *
          (tau π b1 u * (tau π v c' * (tau π u v * X))))) * tau π b2 v from
      tsum_congr fun b2 => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq v, ← hX]
    ring
  have hc' : ∀ u t b1 v : V,
      (∑' c', jointP π o t u * (secondMoment π 0 *
        (tau π b1 u * (tau π v c' * (tau π u v * X ^ 2))))) =
        jointP π o t u * (secondMoment π 0 *
          (tau π b1 u * (tau π u v * X ^ 3))) := by
    intro u t b1 v
    rw [show (∑' c', jointP π o t u * (secondMoment π 0 *
        (tau π b1 u * (tau π v c' * (tau π u v * X ^ 2))))) =
        ∑' c', (jointP π o t u * (secondMoment π 0 *
          (tau π b1 u * (tau π u v * X ^ 2)))) * tau π v c' from
      tsum_congr fun c' => by ring]
    rw [ENNReal.tsum_mul_left, tau_row π hq v, ← hX]
    ring
  have hv : ∀ u t b1 : V,
      (∑' v, jointP π o t u * (secondMoment π 0 *
        (tau π b1 u * (tau π u v * X ^ 3)))) =
        jointP π o t u * (secondMoment π 0 * (tau π b1 u * X ^ 4)) := by
    intro u t b1
    rw [show (∑' v, jointP π o t u * (secondMoment π 0 *
        (tau π b1 u * (tau π u v * X ^ 3)))) =
        ∑' v, (jointP π o t u * (secondMoment π 0 * (tau π b1 u * X ^ 3))) *
          tau π u v from tsum_congr fun v => by ring]
    rw [ENNReal.tsum_mul_left, tau_row π hq u, ← hX]
    ring
  have hb1 : ∀ u t : V,
      (∑' b1, jointP π o t u * (secondMoment π 0 * (tau π b1 u * X ^ 4))) =
        jointP π o t u * (secondMoment π 0 * X ^ 5) := by
    intro u t
    rw [show (∑' b1, jointP π o t u * (secondMoment π 0 *
        (tau π b1 u * X ^ 4))) =
        ∑' b1, (jointP π o t u * (secondMoment π 0 * X ^ 4)) * tau π b1 u from
      tsum_congr fun b1 => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq u, ← hX]
    ring
  have hut : (∑' u, ∑' t, jointP π o t u * (secondMoment π 0 * X ^ 5)) =
      secondMoment π 0 * (secondMoment π 0 * X ^ 5) := by
    rw [show (∑' u, ∑' t, jointP π o t u * (secondMoment π 0 * X ^ 5)) =
        ∑' u, ∑' t, (secondMoment π 0 * X ^ 5) * jointP π o t u from
      tsum_congr fun u => tsum_congr fun t => by ring]
    simp only [ENNReal.tsum_mul_left]
    rw [show (∑' u, ∑' t, jointP π o t u) = secondMoment π 0 from
      tsum_jointP_centre π hq o]
    ring
  rw [tsum_congr fun u => tsum_congr fun t => tsum_congr fun b1 => tsum_congr fun v =>
      tsum_congr fun c' => tsum_congr fun b2 => tsum_congr fun b3 =>
        tsum_congr fun b4 => hs u t b1 v b2 c' b3 b4]
  rw [tsum_congr fun u => tsum_congr fun t => tsum_congr fun b1 => tsum_congr fun v =>
      tsum_congr fun c' => tsum_congr fun b2 => hb34 u t b1 v b2 c']
  rw [tsum_congr fun u => tsum_congr fun t => tsum_congr fun b1 =>
      tsum_congr fun v => tsum_congr fun c' => hb2 u t b1 v c']
  rw [tsum_congr fun u => tsum_congr fun t => tsum_congr fun b1 =>
      tsum_congr fun v => hc' u t b1 v]
  rw [tsum_congr fun u => tsum_congr fun t => tsum_congr fun b1 => hv u t b1]
  rw [tsum_congr fun u => tsum_congr fun t => hb1 u t]
  rw [hut]
  ring

set_option maxHeartbeats 800000 in
-- Definitional reduction of the explicit nine-coordinate permutation is expensive.
/-- The source-order free-terminal sum at a root on the first joint. -/
theorem rootSecondSpineSlot_tsum [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (o : V) :
    (∑' b1, ∑' b2, ∑' b3, ∑' b4, ∑' t, ∑' s,
      rootSecondSpineSlot π o b1 b2 b3 b4 t s) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  refine Eq.trans ?_ (rootSecondSpineSlot_peel π hq o)
  simp only [rootSecondSpineSlot]
  exact tsum_nine_perm rootSecondSpinePerm
    (H := fun y0 y1 y2 y3 y4 y5 y6 y7 y8 =>
      rootSecondSpineProd π o y2 y5 y6 y7 y1 y8 y0 y3 y4)

/-- Exact peel with the root at `b2`. The summation order is
`v,c',s,u,b1,o,t,b3,b4`. -/
theorem rootSecondSpineSlot_peel_chain [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (r : V) :
    (∑' v, ∑' c', ∑' s, ∑' u, ∑' b1, ∑' o, ∑' t, ∑' b3, ∑' b4,
        rootSecondSpineProd π o b1 r b3 b4 t s u v c') =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  classical
  set X : ℝ≥0∞ := ∑' x, tau π 0 x with hX
  have hb34 : ∀ v c' s u b1 o t : V,
      (∑' b3, ∑' b4, rootSecondSpineProd π o b1 r b3 b4 t s u v c') =
        jointP π o t u * (secondMoment π 0 *
          (tau π r v * (tau π b1 u * (tau π s c' *
            (tau π v c' * tau π u v))))) := by
    intro v c' s u b1 o t
    rw [show (∑' b3, ∑' b4, rootSecondSpineProd π o b1 r b3 b4 t s u v c') =
        ∑' b3, ∑' b4, (jointP π o t u *
          (tau π r v * (tau π b1 u * (tau π s c' *
            (tau π v c' * tau π u v))))) * jointP π b3 b4 c' from
      tsum_congr fun b3 => tsum_congr fun b4 => by
        simp only [rootSecondSpineProd]; ring]
    simp only [ENNReal.tsum_mul_left]
    rw [← secondMoment_eq π c', secondMoment_root_independent π hq c']
    ring
  have hot : ∀ v c' s u b1 : V,
      (∑' o, ∑' t, jointP π o t u * (secondMoment π 0 *
        (tau π r v * (tau π b1 u * (tau π s c' *
          (tau π v c' * tau π u v)))))) =
        secondMoment π 0 * (secondMoment π 0 *
          (tau π r v * (tau π b1 u * (tau π s c' *
            (tau π v c' * tau π u v))))) := by
    intro v c' s u b1
    rw [show (∑' o, ∑' t, jointP π o t u * (secondMoment π 0 *
        (tau π r v * (tau π b1 u * (tau π s c' *
          (tau π v c' * tau π u v)))))) =
        ∑' o, ∑' t, (secondMoment π 0 *
          (tau π r v * (tau π b1 u * (tau π s c' *
            (tau π v c' * tau π u v))))) * jointP π o t u from
      tsum_congr fun o => tsum_congr fun t => by ring]
    simp only [ENNReal.tsum_mul_left]
    rw [← secondMoment_eq π u, secondMoment_root_independent π hq u]
    ring
  have hb1 : ∀ v c' s u : V,
      (∑' b1, secondMoment π 0 * (secondMoment π 0 *
        (tau π r v * (tau π b1 u * (tau π s c' *
          (tau π v c' * tau π u v)))))) =
        secondMoment π 0 * (secondMoment π 0 *
          (tau π r v * (tau π s c' * (tau π v c' * (tau π u v * X))))) := by
    intro v c' s u
    rw [show (∑' b1, secondMoment π 0 * (secondMoment π 0 *
        (tau π r v * (tau π b1 u * (tau π s c' *
          (tau π v c' * tau π u v)))))) =
        ∑' b1, (secondMoment π 0 * (secondMoment π 0 *
          (tau π r v * (tau π s c' * (tau π v c' * tau π u v))))) *
            tau π b1 u from tsum_congr fun b1 => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq u, ← hX]
    ring
  have hu : ∀ v c' s : V,
      (∑' u, secondMoment π 0 * (secondMoment π 0 *
        (tau π r v * (tau π s c' * (tau π v c' * (tau π u v * X)))))) =
        secondMoment π 0 * (secondMoment π 0 *
          (tau π r v * (tau π s c' * (tau π v c' * X ^ 2)))) := by
    intro v c' s
    rw [show (∑' u, secondMoment π 0 * (secondMoment π 0 *
        (tau π r v * (tau π s c' * (tau π v c' * (tau π u v * X)))))) =
        ∑' u, (secondMoment π 0 * (secondMoment π 0 *
          (tau π r v * (tau π s c' * (tau π v c' * X))))) * tau π u v from
      tsum_congr fun u => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq v, ← hX]
    ring
  have hs : ∀ v c' : V,
      (∑' s, secondMoment π 0 * (secondMoment π 0 *
        (tau π r v * (tau π s c' * (tau π v c' * X ^ 2))))) =
        secondMoment π 0 * (secondMoment π 0 *
          (tau π r v * (tau π v c' * X ^ 3))) := by
    intro v c'
    rw [show (∑' s, secondMoment π 0 * (secondMoment π 0 *
        (tau π r v * (tau π s c' * (tau π v c' * X ^ 2))))) =
        ∑' s, (secondMoment π 0 * (secondMoment π 0 *
          (tau π r v * (tau π v c' * X ^ 2)))) * tau π s c' from
      tsum_congr fun s => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq c', ← hX]
    ring
  have hc' : ∀ v : V,
      (∑' c', secondMoment π 0 * (secondMoment π 0 *
        (tau π r v * (tau π v c' * X ^ 3)))) =
        secondMoment π 0 * (secondMoment π 0 * (tau π r v * X ^ 4)) := by
    intro v
    rw [show (∑' c', secondMoment π 0 * (secondMoment π 0 *
        (tau π r v * (tau π v c' * X ^ 3)))) =
        ∑' c', (secondMoment π 0 * (secondMoment π 0 * (tau π r v * X ^ 3))) *
          tau π v c' from tsum_congr fun c' => by ring]
    rw [ENNReal.tsum_mul_left, tau_row π hq v, ← hX]
    ring
  have hv : (∑' v, secondMoment π 0 * (secondMoment π 0 *
      (tau π r v * X ^ 4))) = secondMoment π 0 * (secondMoment π 0 * X ^ 5) := by
    rw [show (∑' v, secondMoment π 0 * (secondMoment π 0 * (tau π r v * X ^ 4))) =
        ∑' v, (secondMoment π 0 * (secondMoment π 0 * X ^ 4)) * tau π r v from
      tsum_congr fun v => by ring]
    rw [ENNReal.tsum_mul_left, tau_row π hq r, ← hX]
    ring
  rw [tsum_congr fun v => tsum_congr fun c' => tsum_congr fun s => tsum_congr fun u =>
      tsum_congr fun b1 => tsum_congr fun o => tsum_congr fun t => hb34 v c' s u b1 o t]
  rw [tsum_congr fun v => tsum_congr fun c' => tsum_congr fun s => tsum_congr fun u =>
      tsum_congr fun b1 => hot v c' s u b1]
  rw [tsum_congr fun v => tsum_congr fun c' => tsum_congr fun s =>
      tsum_congr fun u => hb1 v c' s u]
  rw [tsum_congr fun v => tsum_congr fun c' => tsum_congr fun s => hu v c' s]
  rw [tsum_congr fun v => tsum_congr fun c' => hs v c']
  rw [tsum_congr fun v => hc' v]
  rw [hv]
  ring

set_option maxHeartbeats 800000 in
-- Definitional reduction of the explicit nine-coordinate permutation is expensive.
/-- Root-at-`b2` form of `rootSecondSpineSlot_tsum`. -/
theorem rootSecondSpineSlot_tsum_root_chain [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (r : V) :
    (∑' b0, ∑' b1, ∑' b3, ∑' b4, ∑' t, ∑' s,
      rootSecondSpineSlot π b0 b1 r b3 b4 t s) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  refine Eq.trans ?_ (rootSecondSpineSlot_peel_chain π hq r)
  simp only [rootSecondSpineSlot]
  exact tsum_nine_perm rootSecondSpineChainPerm
    (H := fun y0 y1 y2 y3 y4 y5 y6 y7 y8 =>
      rootSecondSpineProd π y5 y4 r y7 y8 y6 y2 y3 y0 y1)

end PercLib.CriticalLRP.SixPoint.MixedSixth
