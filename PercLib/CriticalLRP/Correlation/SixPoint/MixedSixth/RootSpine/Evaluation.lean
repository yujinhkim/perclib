/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Ultramath `smx5its8m`, member `m7`, direction `d1`.
Exact ENNReal evaluations for the literal j = 0, i = 5 mixed-sixth class.
-/
module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.RootSpine.Defs

/-!
# Peel evaluations for the root-spine diagram

The first proof peels from the residual leaf `b₂` towards the rooted joint. The second
peels from both joints towards the fixed residual root `b₂`. All steps are exact extended
nonnegative real identities; no moment-finiteness assumption is used.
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

/-- Exact peel with a root on the first joint. The summation order is
`u,t,b1,c',s,v,b3,b4,b2`. -/
theorem rootSpineSlot_peel [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (o : V) :
    (∑' u, ∑' t, ∑' b1, ∑' c', ∑' s, ∑' v, ∑' b3, ∑' b4, ∑' b2,
        rootSpineProd π o b1 b2 b3 b4 t s u v c') =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  classical
  set X : ℝ≥0∞ := ∑' x, tau π 0 x with hX
  have hb2 : ∀ u t b1 c' s v b3 b4 : V,
      (∑' b2, rootSpineProd π o b1 b2 b3 b4 t s u v c') =
        jointP π o t u * (jointP π b3 b4 v *
          (tau π b1 u * (tau π u c' * (tau π s c' * (tau π c' v * X))))) := by
    intro u t b1 c' s v b3 b4
    rw [show (∑' b2, rootSpineProd π o b1 b2 b3 b4 t s u v c') =
        ∑' b2, (jointP π o t u * (jointP π b3 b4 v *
          (tau π b1 u * (tau π u c' * (tau π s c' * tau π c' v))))) * tau π b2 v from
      tsum_congr fun b2 => by simp only [rootSpineProd]; ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq v, ← hX]
    ring
  have hb34 : ∀ u t b1 c' s v : V,
      (∑' b3, ∑' b4, jointP π o t u * (jointP π b3 b4 v *
        (tau π b1 u * (tau π u c' * (tau π s c' * (tau π c' v * X)))))) =
        jointP π o t u * (secondMoment π 0 *
          (tau π b1 u * (tau π u c' * (tau π s c' * (tau π c' v * X))))) := by
    intro u t b1 c' s v
    rw [show (∑' b3, ∑' b4, jointP π o t u * (jointP π b3 b4 v *
        (tau π b1 u * (tau π u c' * (tau π s c' * (tau π c' v * X)))))) =
        ∑' b3, ∑' b4, (jointP π o t u *
          (tau π b1 u * (tau π u c' * (tau π s c' * (tau π c' v * X))))) *
            jointP π b3 b4 v from
      tsum_congr fun b3 => tsum_congr fun b4 => by ring]
    simp only [ENNReal.tsum_mul_left]
    rw [← secondMoment_eq π v, secondMoment_root_independent π hq v]
    ring
  have hv : ∀ u t b1 c' s : V,
      (∑' v, jointP π o t u * (secondMoment π 0 *
        (tau π b1 u * (tau π u c' * (tau π s c' * (tau π c' v * X)))))) =
        jointP π o t u * (secondMoment π 0 *
          (tau π b1 u * (tau π u c' * (tau π s c' * X ^ 2)))) := by
    intro u t b1 c' s
    rw [show (∑' v, jointP π o t u * (secondMoment π 0 *
        (tau π b1 u * (tau π u c' * (tau π s c' * (tau π c' v * X)))))) =
        ∑' v, (jointP π o t u * (secondMoment π 0 *
          (tau π b1 u * (tau π u c' * (tau π s c' * X))))) * tau π c' v from
      tsum_congr fun v => by ring]
    rw [ENNReal.tsum_mul_left, tau_row π hq c', ← hX]
    ring
  have hs : ∀ u t b1 c' : V,
      (∑' s, jointP π o t u * (secondMoment π 0 *
        (tau π b1 u * (tau π u c' * (tau π s c' * X ^ 2))))) =
        jointP π o t u * (secondMoment π 0 *
          (tau π b1 u * (tau π u c' * X ^ 3))) := by
    intro u t b1 c'
    rw [show (∑' s, jointP π o t u * (secondMoment π 0 *
        (tau π b1 u * (tau π u c' * (tau π s c' * X ^ 2))))) =
        ∑' s, (jointP π o t u * (secondMoment π 0 *
          (tau π b1 u * (tau π u c' * X ^ 2)))) * tau π s c' from
      tsum_congr fun s => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq c', ← hX]
    ring
  have hc' : ∀ u t b1 : V,
      (∑' c', jointP π o t u * (secondMoment π 0 *
        (tau π b1 u * (tau π u c' * X ^ 3)))) =
        jointP π o t u * (secondMoment π 0 * (tau π b1 u * X ^ 4)) := by
    intro u t b1
    rw [show (∑' c', jointP π o t u * (secondMoment π 0 *
        (tau π b1 u * (tau π u c' * X ^ 3)))) =
        ∑' c', (jointP π o t u * (secondMoment π 0 * (tau π b1 u * X ^ 3))) *
          tau π u c' from tsum_congr fun c' => by ring]
    rw [ENNReal.tsum_mul_left, tau_row π hq u, ← hX]
    ring
  have hb1 : ∀ u t : V,
      (∑' b1, jointP π o t u * (secondMoment π 0 * (tau π b1 u * X ^ 4))) =
        jointP π o t u * (secondMoment π 0 * X ^ 5) := by
    intro u t
    rw [show (∑' b1, jointP π o t u * (secondMoment π 0 * (tau π b1 u * X ^ 4))) =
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
  rw [tsum_congr fun u => tsum_congr fun t => tsum_congr fun b1 => tsum_congr fun c' =>
      tsum_congr fun s => tsum_congr fun v => tsum_congr fun b3 => tsum_congr fun b4 =>
        hb2 u t b1 c' s v b3 b4]
  rw [tsum_congr fun u => tsum_congr fun t => tsum_congr fun b1 => tsum_congr fun c' =>
      tsum_congr fun s => tsum_congr fun v => hb34 u t b1 c' s v]
  rw [tsum_congr fun u => tsum_congr fun t => tsum_congr fun b1 => tsum_congr fun c' =>
      tsum_congr fun s => hv u t b1 c' s]
  rw [tsum_congr fun u => tsum_congr fun t => tsum_congr fun b1 =>
      tsum_congr fun c' => hs u t b1 c']
  rw [tsum_congr fun u => tsum_congr fun t => tsum_congr fun b1 => hc' u t b1]
  rw [tsum_congr fun u => tsum_congr fun t => hb1 u t]
  rw [hut]
  ring

set_option maxHeartbeats 800000 in
-- Definitional reduction of the explicit nine-coordinate permutation is expensive.
/-- The source-order free-terminal sum at a root on the first joint. -/
theorem rootSpineSlot_tsum [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (o : V) :
    (∑' b1, ∑' b2, ∑' b3, ∑' b4, ∑' t, ∑' s,
      rootSpineSlot π o b1 b2 b3 b4 t s) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  refine Eq.trans ?_ (rootSpineSlot_peel π hq o)
  simp only [rootSpineSlot]
  exact tsum_nine_perm rootSpinePerm
    (H := fun y0 y1 y2 y3 y4 y5 y6 y7 y8 =>
      rootSpineProd π o y2 y8 y6 y7 y1 y4 y0 y5 y3)

/-- Exact peel with the root at `b2`, on the residual chain. The summation order is
`v,c',s,u,b1,o,t,b3,b4`. -/
theorem rootSpineSlot_peel_chain [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (r : V) :
    (∑' v, ∑' c', ∑' s, ∑' u, ∑' b1, ∑' o, ∑' t, ∑' b3, ∑' b4,
        rootSpineProd π o b1 r b3 b4 t s u v c') =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  classical
  set X : ℝ≥0∞ := ∑' x, tau π 0 x with hX
  have hb34 : ∀ v c' s u b1 o t : V,
      (∑' b3, ∑' b4, rootSpineProd π o b1 r b3 b4 t s u v c') =
        jointP π o t u * (secondMoment π 0 *
          (tau π b1 u * (tau π u c' * (tau π s c' * (tau π c' v * tau π r v))))) := by
    intro v c' s u b1 o t
    rw [show (∑' b3, ∑' b4, rootSpineProd π o b1 r b3 b4 t s u v c') =
        ∑' b3, ∑' b4, (jointP π o t u *
          (tau π b1 u * (tau π u c' * (tau π s c' * (tau π c' v * tau π r v))))) *
            jointP π b3 b4 v from
      tsum_congr fun b3 => tsum_congr fun b4 => by simp only [rootSpineProd]; ring]
    simp only [ENNReal.tsum_mul_left]
    rw [← secondMoment_eq π v, secondMoment_root_independent π hq v]
    ring
  have hot : ∀ v c' s u b1 : V,
      (∑' o, ∑' t, jointP π o t u * (secondMoment π 0 *
        (tau π b1 u * (tau π u c' * (tau π s c' * (tau π c' v * tau π r v)))))) =
        secondMoment π 0 * (secondMoment π 0 *
          (tau π b1 u * (tau π u c' * (tau π s c' * (tau π c' v * tau π r v))))) := by
    intro v c' s u b1
    rw [show (∑' o, ∑' t, jointP π o t u * (secondMoment π 0 *
        (tau π b1 u * (tau π u c' * (tau π s c' * (tau π c' v * tau π r v)))))) =
        ∑' o, ∑' t, (secondMoment π 0 *
          (tau π b1 u * (tau π u c' * (tau π s c' * (tau π c' v * tau π r v))))) *
            jointP π o t u from
      tsum_congr fun o => tsum_congr fun t => by ring]
    simp only [ENNReal.tsum_mul_left]
    rw [← secondMoment_eq π u, secondMoment_root_independent π hq u]
    ring
  have hb1 : ∀ v c' s u : V,
      (∑' b1, secondMoment π 0 * (secondMoment π 0 *
        (tau π b1 u * (tau π u c' * (tau π s c' * (tau π c' v * tau π r v)))))) =
        secondMoment π 0 * (secondMoment π 0 *
          (tau π u c' * (tau π s c' * (tau π c' v * (tau π r v * X))))) := by
    intro v c' s u
    rw [show (∑' b1, secondMoment π 0 * (secondMoment π 0 *
        (tau π b1 u * (tau π u c' * (tau π s c' * (tau π c' v * tau π r v)))))) =
        ∑' b1, (secondMoment π 0 * (secondMoment π 0 *
          (tau π u c' * (tau π s c' * (tau π c' v * tau π r v))))) * tau π b1 u from
      tsum_congr fun b1 => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq u, ← hX]
    ring
  have hu : ∀ v c' s : V,
      (∑' u, secondMoment π 0 * (secondMoment π 0 *
        (tau π u c' * (tau π s c' * (tau π c' v * (tau π r v * X)))))) =
        secondMoment π 0 * (secondMoment π 0 *
          (tau π s c' * (tau π c' v * (tau π r v * X ^ 2)))) := by
    intro v c' s
    rw [show (∑' u, secondMoment π 0 * (secondMoment π 0 *
        (tau π u c' * (tau π s c' * (tau π c' v * (tau π r v * X)))))) =
        ∑' u, (secondMoment π 0 * (secondMoment π 0 *
          (tau π s c' * (tau π c' v * (tau π r v * X))))) * tau π u c' from
      tsum_congr fun u => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq c', ← hX]
    ring
  have hs : ∀ v c' : V,
      (∑' s, secondMoment π 0 * (secondMoment π 0 *
        (tau π s c' * (tau π c' v * (tau π r v * X ^ 2))))) =
        secondMoment π 0 * (secondMoment π 0 *
          (tau π c' v * (tau π r v * X ^ 3))) := by
    intro v c'
    rw [show (∑' s, secondMoment π 0 * (secondMoment π 0 *
        (tau π s c' * (tau π c' v * (tau π r v * X ^ 2))))) =
        ∑' s, (secondMoment π 0 * (secondMoment π 0 *
          (tau π c' v * (tau π r v * X ^ 2)))) * tau π s c' from
      tsum_congr fun s => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq c', ← hX]
    ring
  have hc' : ∀ v : V,
      (∑' c', secondMoment π 0 * (secondMoment π 0 *
        (tau π c' v * (tau π r v * X ^ 3)))) =
        secondMoment π 0 * (secondMoment π 0 * (tau π r v * X ^ 4)) := by
    intro v
    rw [show (∑' c', secondMoment π 0 * (secondMoment π 0 *
        (tau π c' v * (tau π r v * X ^ 3)))) =
        ∑' c', (secondMoment π 0 * (secondMoment π 0 * (tau π r v * X ^ 3))) *
          tau π c' v from tsum_congr fun c' => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq v, ← hX]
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
/-- Root-on-residual-chain form of `rootSpineSlot_tsum`. -/
theorem rootSpineSlot_tsum_root_chain [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (r : V) :
    (∑' b0, ∑' b1, ∑' b3, ∑' b4, ∑' t, ∑' s,
      rootSpineSlot π b0 b1 r b3 b4 t s) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  refine Eq.trans ?_ (rootSpineSlot_peel_chain π hq r)
  simp only [rootSpineSlot]
  exact tsum_nine_perm rootSpineChainPerm
    (H := fun y0 y1 y2 y3 y4 y5 y6 y7 y8 =>
      rootSpineProd π y5 y4 r y7 y8 y6 y2 y3 y0 y1)

end PercLib.CriticalLRP.SixPoint.MixedSixth
