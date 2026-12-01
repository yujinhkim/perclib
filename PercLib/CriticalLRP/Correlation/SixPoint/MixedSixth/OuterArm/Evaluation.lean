/-
New work in Ultramath `smx57g043`, member `m1`.
Production review base `aede80a19b766338aed92a30e2ae13c91edf967c`.
-/

module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.OuterArm.Realization

/-!
# Exact outer-arm evaluations

Provenance: new proofs in `smx57g043/m1`. The two joint factors evaluate through
the established native second-moment identities and the five links through the
established two-point row/column identities. No moment-finiteness premise occurs.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal BigOperators
open PercLib.Percolation.Bond
open PercLib.CriticalLRP.TreeExpansion.FivePoint

namespace PercLib.CriticalLRP.SixPoint.MixedSixth

variable {V : Type*}

/-- Exact peel with root `o`; the nested order is
`u,t,v,b2,w,b4,s,b1,b3`. -/
theorem outerArmSlot_peel [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (o : V) :
    (∑' u, ∑' t, ∑' v, ∑' b2, ∑' w, ∑' b4, ∑' s, ∑' b1, ∑' b3,
        outerArmProd π o b1 b2 b3 b4 t s u v w) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  classical
  set X : ℝ≥0∞ := ∑' x, tau π 0 x with hX
  have hb3 : ∀ u t v b2 w b4 s b1 : V,
      (∑' b3, outerArmProd π o b1 b2 b3 b4 t s u v w) =
        jointP π o t u * (jointP π b4 s w *
          (tau π b2 v * (tau π b1 u * (tau π u v * (tau π v w * X))))) := by
    intro u t v b2 w b4 s b1
    rw [show (∑' b3, outerArmProd π o b1 b2 b3 b4 t s u v w) =
        ∑' b3, (jointP π o t u * (jointP π b4 s w *
          (tau π b2 v * (tau π b1 u * (tau π u v * tau π v w))))) * tau π b3 w from
      tsum_congr fun b3 => by simp only [outerArmProd]; ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq w, ← hX]
    ring
  have hb1 : ∀ u t v b2 w b4 s : V,
      (∑' b1, jointP π o t u * (jointP π b4 s w *
          (tau π b2 v * (tau π b1 u * (tau π u v * (tau π v w * X)))))) =
        jointP π o t u * (jointP π b4 s w *
          (tau π b2 v * (tau π u v * (tau π v w * X ^ 2)))) := by
    intro u t v b2 w b4 s
    rw [show (∑' b1, jointP π o t u * (jointP π b4 s w *
          (tau π b2 v * (tau π b1 u * (tau π u v * (tau π v w * X)))))) =
        ∑' b1, (jointP π o t u * (jointP π b4 s w *
          (tau π b2 v * (tau π u v * (tau π v w * X))))) * tau π b1 u from
      tsum_congr fun b1 => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq u, ← hX]
    ring
  have hb4s : ∀ u t v b2 w : V,
      (∑' b4, ∑' s, jointP π o t u * (jointP π b4 s w *
          (tau π b2 v * (tau π u v * (tau π v w * X ^ 2))))) =
        jointP π o t u * (secondMoment π 0 *
          (tau π b2 v * (tau π u v * (tau π v w * X ^ 2)))) := by
    intro u t v b2 w
    rw [show (∑' b4, ∑' s, jointP π o t u * (jointP π b4 s w *
          (tau π b2 v * (tau π u v * (tau π v w * X ^ 2))))) =
        ∑' b4, ∑' s, (jointP π o t u *
          (tau π b2 v * (tau π u v * (tau π v w * X ^ 2)))) * jointP π b4 s w from
      tsum_congr fun b4 => tsum_congr fun s => by ring]
    simp only [ENNReal.tsum_mul_left]
    rw [← secondMoment_eq π w, secondMoment_root_independent π hq w]
    ring
  have hw : ∀ u t v b2 : V,
      (∑' w, jointP π o t u * (secondMoment π 0 *
          (tau π b2 v * (tau π u v * (tau π v w * X ^ 2))))) =
        jointP π o t u * (secondMoment π 0 *
          (tau π b2 v * (tau π u v * X ^ 3))) := by
    intro u t v b2
    rw [show (∑' w, jointP π o t u * (secondMoment π 0 *
          (tau π b2 v * (tau π u v * (tau π v w * X ^ 2))))) =
        ∑' w, (jointP π o t u * (secondMoment π 0 *
          (tau π b2 v * (tau π u v * X ^ 2)))) * tau π v w from
      tsum_congr fun w => by ring]
    rw [ENNReal.tsum_mul_left, tau_row π hq v, ← hX]
    ring
  have hb2 : ∀ u t v : V,
      (∑' b2, jointP π o t u * (secondMoment π 0 *
          (tau π b2 v * (tau π u v * X ^ 3)))) =
        jointP π o t u * (secondMoment π 0 * (tau π u v * X ^ 4)) := by
    intro u t v
    rw [show (∑' b2, jointP π o t u * (secondMoment π 0 *
          (tau π b2 v * (tau π u v * X ^ 3)))) =
        ∑' b2, (jointP π o t u * (secondMoment π 0 *
          (tau π u v * X ^ 3))) * tau π b2 v from
      tsum_congr fun b2 => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq v, ← hX]
    ring
  have hv : ∀ u t : V,
      (∑' v, jointP π o t u * (secondMoment π 0 * (tau π u v * X ^ 4))) =
        jointP π o t u * (secondMoment π 0 * X ^ 5) := by
    intro u t
    rw [show (∑' v, jointP π o t u * (secondMoment π 0 * (tau π u v * X ^ 4))) =
        ∑' v, (jointP π o t u * (secondMoment π 0 * X ^ 4)) * tau π u v from
      tsum_congr fun v => by ring]
    rw [ENNReal.tsum_mul_left, tau_row π hq u, ← hX]
    ring
  have hut : (∑' u, ∑' t, jointP π o t u * (secondMoment π 0 * X ^ 5)) =
      secondMoment π 0 * (secondMoment π 0 * X ^ 5) := by
    rw [show (∑' u, ∑' t, jointP π o t u * (secondMoment π 0 * X ^ 5)) =
        ∑' u, ∑' t, (secondMoment π 0 * X ^ 5) * jointP π o t u from
      tsum_congr fun u => tsum_congr fun t => by ring]
    simp only [ENNReal.tsum_mul_left]
    rw [tsum_jointP_centre π hq o]
    ring
  rw [tsum_congr fun u => tsum_congr fun t => tsum_congr fun v => tsum_congr fun b2 =>
      tsum_congr fun w => tsum_congr fun b4 => tsum_congr fun s => tsum_congr fun b1 =>
        hb3 u t v b2 w b4 s b1]
  rw [tsum_congr fun u => tsum_congr fun t => tsum_congr fun v => tsum_congr fun b2 =>
      tsum_congr fun w => tsum_congr fun b4 => tsum_congr fun s => hb1 u t v b2 w b4 s]
  rw [tsum_congr fun u => tsum_congr fun t => tsum_congr fun v => tsum_congr fun b2 =>
      tsum_congr fun w => hb4s u t v b2 w]
  rw [tsum_congr fun u => tsum_congr fun t => tsum_congr fun v => tsum_congr fun b2 =>
      hw u t v b2]
  rw [tsum_congr fun u => tsum_congr fun t => tsum_congr fun v => hb2 u t v]
  rw [tsum_congr fun u => tsum_congr fun t => hv u t]
  rw [hut]
  ring

set_option maxHeartbeats 800000 in
-- Definitional reduction of the explicit nine-coordinate permutation is expensive.
/-- Source-order free-terminal sum with the root at `o`. -/
theorem outerArmSlot_tsum [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (o : V) :
    (∑' b1, ∑' b2, ∑' b3, ∑' b4, ∑' t, ∑' s,
      outerArmSlot π o b1 b2 b3 b4 t s) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  refine Eq.trans ?_ (outerArmSlot_peel π hq o)
  simp only [outerArmSlot]
  exact tsum_nine_perm outerArmPerm
    (H := fun y0 y1 y2 y3 y4 y5 y6 y7 y8 =>
      outerArmProd π o y7 y3 y8 y5 y1 y6 y0 y2 y4)

/-- Exact peel with root `b2`; the nested order is
`v,u,o,t,w,b4,s,b1,b3`. -/
theorem outerArmSlot_peel_chain [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (r : V) :
    (∑' v, ∑' u, ∑' o, ∑' t, ∑' w, ∑' b4, ∑' s, ∑' b1, ∑' b3,
        outerArmProd π o b1 r b3 b4 t s u v w) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  classical
  set X : ℝ≥0∞ := ∑' x, tau π 0 x with hX
  have hb3 : ∀ v u o t w b4 s b1 : V,
      (∑' b3, outerArmProd π o b1 r b3 b4 t s u v w) =
        jointP π o t u * (jointP π b4 s w *
          (tau π r v * (tau π b1 u * (tau π u v * (tau π v w * X))))) := by
    intro v u o t w b4 s b1
    rw [show (∑' b3, outerArmProd π o b1 r b3 b4 t s u v w) =
        ∑' b3, (jointP π o t u * (jointP π b4 s w *
          (tau π r v * (tau π b1 u * (tau π u v * tau π v w))))) * tau π b3 w from
      tsum_congr fun b3 => by simp only [outerArmProd]; ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq w, ← hX]
    ring
  have hb1 : ∀ v u o t w b4 s : V,
      (∑' b1, jointP π o t u * (jointP π b4 s w *
          (tau π r v * (tau π b1 u * (tau π u v * (tau π v w * X)))))) =
        jointP π o t u * (jointP π b4 s w *
          (tau π r v * (tau π u v * (tau π v w * X ^ 2)))) := by
    intro v u o t w b4 s
    rw [show (∑' b1, jointP π o t u * (jointP π b4 s w *
          (tau π r v * (tau π b1 u * (tau π u v * (tau π v w * X)))))) =
        ∑' b1, (jointP π o t u * (jointP π b4 s w *
          (tau π r v * (tau π u v * (tau π v w * X))))) * tau π b1 u from
      tsum_congr fun b1 => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq u, ← hX]
    ring
  have hb4s : ∀ v u o t w : V,
      (∑' b4, ∑' s, jointP π o t u * (jointP π b4 s w *
          (tau π r v * (tau π u v * (tau π v w * X ^ 2))))) =
        jointP π o t u * (secondMoment π 0 *
          (tau π r v * (tau π u v * (tau π v w * X ^ 2)))) := by
    intro v u o t w
    rw [show (∑' b4, ∑' s, jointP π o t u * (jointP π b4 s w *
          (tau π r v * (tau π u v * (tau π v w * X ^ 2))))) =
        ∑' b4, ∑' s, (jointP π o t u *
          (tau π r v * (tau π u v * (tau π v w * X ^ 2)))) * jointP π b4 s w from
      tsum_congr fun b4 => tsum_congr fun s => by ring]
    simp only [ENNReal.tsum_mul_left]
    rw [← secondMoment_eq π w, secondMoment_root_independent π hq w]
    ring
  have hw : ∀ v u o t : V,
      (∑' w, jointP π o t u * (secondMoment π 0 *
          (tau π r v * (tau π u v * (tau π v w * X ^ 2))))) =
        jointP π o t u * (secondMoment π 0 *
          (tau π r v * (tau π u v * X ^ 3))) := by
    intro v u o t
    rw [show (∑' w, jointP π o t u * (secondMoment π 0 *
          (tau π r v * (tau π u v * (tau π v w * X ^ 2))))) =
        ∑' w, (jointP π o t u * (secondMoment π 0 *
          (tau π r v * (tau π u v * X ^ 2)))) * tau π v w from
      tsum_congr fun w => by ring]
    rw [ENNReal.tsum_mul_left, tau_row π hq v, ← hX]
    ring
  have hot : ∀ v u : V,
      (∑' o, ∑' t, jointP π o t u * (secondMoment π 0 *
          (tau π r v * (tau π u v * X ^ 3)))) =
        secondMoment π 0 * (secondMoment π 0 *
          (tau π r v * (tau π u v * X ^ 3))) := by
    intro v u
    rw [show (∑' o, ∑' t, jointP π o t u * (secondMoment π 0 *
          (tau π r v * (tau π u v * X ^ 3)))) =
        ∑' o, ∑' t, (secondMoment π 0 * (tau π r v * (tau π u v * X ^ 3))) *
          jointP π o t u from
      tsum_congr fun o => tsum_congr fun t => by ring]
    simp only [ENNReal.tsum_mul_left]
    rw [← secondMoment_eq π u, secondMoment_root_independent π hq u]
    ring
  have hu : ∀ v : V,
      (∑' u, secondMoment π 0 * (secondMoment π 0 *
          (tau π r v * (tau π u v * X ^ 3)))) =
        secondMoment π 0 * (secondMoment π 0 * (tau π r v * X ^ 4)) := by
    intro v
    rw [show (∑' u, secondMoment π 0 * (secondMoment π 0 *
          (tau π r v * (tau π u v * X ^ 3)))) =
        ∑' u, (secondMoment π 0 * (secondMoment π 0 * (tau π r v * X ^ 3))) *
          tau π u v from tsum_congr fun u => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq v, ← hX]
    ring
  have hv : (∑' v, secondMoment π 0 * (secondMoment π 0 * (tau π r v * X ^ 4))) =
      secondMoment π 0 * (secondMoment π 0 * X ^ 5) := by
    rw [show (∑' v, secondMoment π 0 * (secondMoment π 0 * (tau π r v * X ^ 4))) =
        ∑' v, (secondMoment π 0 * (secondMoment π 0 * X ^ 4)) * tau π r v from
      tsum_congr fun v => by ring]
    rw [ENNReal.tsum_mul_left, tau_row π hq r, ← hX]
    ring
  rw [tsum_congr fun v => tsum_congr fun u => tsum_congr fun o => tsum_congr fun t =>
      tsum_congr fun w => tsum_congr fun b4 => tsum_congr fun s => tsum_congr fun b1 =>
        hb3 v u o t w b4 s b1]
  rw [tsum_congr fun v => tsum_congr fun u => tsum_congr fun o => tsum_congr fun t =>
      tsum_congr fun w => tsum_congr fun b4 => tsum_congr fun s => hb1 v u o t w b4 s]
  rw [tsum_congr fun v => tsum_congr fun u => tsum_congr fun o => tsum_congr fun t =>
      tsum_congr fun w => hb4s v u o t w]
  rw [tsum_congr fun v => tsum_congr fun u => tsum_congr fun o => tsum_congr fun t =>
      hw v u o t]
  rw [tsum_congr fun v => tsum_congr fun u => hot v u]
  rw [tsum_congr fun v => hu v]
  rw [hv]
  ring

set_option maxHeartbeats 800000 in
-- Definitional reduction of the root-chain permutation needs the same larger limit.
/-- Source-order free-terminal sum with the root at `b2`. -/
theorem outerArmSlot_tsum_root_chain [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (r : V) :
    (∑' o, ∑' b1, ∑' b3, ∑' b4, ∑' t, ∑' s,
      outerArmSlot π o b1 r b3 b4 t s) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  refine Eq.trans ?_ (outerArmSlot_peel_chain π hq r)
  simp only [outerArmSlot]
  exact tsum_nine_perm outerArmChainPerm
    (H := fun y0 y1 y2 y3 y4 y5 y6 y7 y8 =>
      outerArmProd π y2 y7 r y8 y5 y3 y6 y1 y0 y4)

set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.outerArmSlot_peel
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.outerArmSlot_tsum
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.outerArmSlot_peel_chain
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.outerArmSlot_tsum_root_chain

end PercLib.CriticalLRP.SixPoint.MixedSixth
