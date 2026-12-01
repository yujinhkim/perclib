/-
Accepted and independently rebuilt from Ultramath `smx55p1yd`, member `m8`.
Production review base `deb0ac22d0d6f02ea59b04ca385bde26cf2a619c`;
current integration base `d815821c3bab8ba642a7df757c35b6f3bf54bcc9`.
Reviewed scratch sources in `.ultramath/smx55p1yd/m8/`.
-/

module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.SiblingArm.Realization

/-!
# Exact sibling-arm evaluations

Provenance: new proofs in `smx55p1yd/m8`.  The joint factors evaluate only through
the established native second-moment identities; no moment-finiteness premise is used.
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

/-- Exact peel with the root at `o`.  The nested order is
`u,t,v,w,b2,b3,b4,b1,s`. -/
theorem siblingArmSlot_peel [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (o : V) :
    (∑' u, ∑' t, ∑' v, ∑' w, ∑' b2, ∑' b3, ∑' b4, ∑' b1, ∑' s,
        siblingArmProd π o b1 b2 b3 b4 t s u v w) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  classical
  set X : ℝ≥0∞ := ∑' x, tau π 0 x with hX
  have hb1s : ∀ b2 b3 b4 t u v w : V,
      (∑' b1, ∑' s, siblingArmProd π o b1 b2 b3 b4 t s u v w) =
        jointP π o t u * (secondMoment π 0 *
          (tau π b2 v * (tau π b3 w * (tau π b4 w * (tau π u v * tau π v w))))) := by
    intro b2 b3 b4 t u v w
    rw [show (∑' b1, ∑' s, siblingArmProd π o b1 b2 b3 b4 t s u v w) =
        ∑' b1, ∑' s, (jointP π o t u *
          (tau π b2 v * (tau π b3 w * (tau π b4 w * (tau π u v * tau π v w))))) *
            jointP π b1 s u from
      tsum_congr fun b1 => tsum_congr fun s => by simp only [siblingArmProd]; ring]
    simp only [ENNReal.tsum_mul_left]
    rw [← secondMoment_eq π u, secondMoment_root_independent π hq u]
    ring
  have hb4 : ∀ b2 b3 t u v w : V,
      (∑' b4, jointP π o t u * (secondMoment π 0 *
          (tau π b2 v * (tau π b3 w * (tau π b4 w * (tau π u v * tau π v w)))))) =
        jointP π o t u * (secondMoment π 0 *
          (tau π b2 v * (tau π b3 w * (X * (tau π u v * tau π v w))))) := by
    intro b2 b3 t u v w
    rw [show (∑' b4, jointP π o t u * (secondMoment π 0 *
          (tau π b2 v * (tau π b3 w * (tau π b4 w * (tau π u v * tau π v w)))))) =
        ∑' b4, (jointP π o t u * (secondMoment π 0 *
          (tau π b2 v * (tau π b3 w * (tau π u v * tau π v w))))) * tau π b4 w from
      tsum_congr fun b4 => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq w, ← hX]
    ring
  have hb3 : ∀ b2 t u v w : V,
      (∑' b3, jointP π o t u * (secondMoment π 0 *
          (tau π b2 v * (tau π b3 w * (X * (tau π u v * tau π v w)))))) =
        jointP π o t u * (secondMoment π 0 *
          (tau π b2 v * (X ^ 2 * (tau π u v * tau π v w)))) := by
    intro b2 t u v w
    rw [show (∑' b3, jointP π o t u * (secondMoment π 0 *
          (tau π b2 v * (tau π b3 w * (X * (tau π u v * tau π v w)))))) =
        ∑' b3, (jointP π o t u * (secondMoment π 0 *
          (tau π b2 v * (X * (tau π u v * tau π v w))))) * tau π b3 w from
      tsum_congr fun b3 => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq w, ← hX]
    ring
  have hb2 : ∀ t u v w : V,
      (∑' b2, jointP π o t u * (secondMoment π 0 *
          (tau π b2 v * (X ^ 2 * (tau π u v * tau π v w))))) =
        jointP π o t u * (secondMoment π 0 * (X ^ 3 * (tau π u v * tau π v w))) := by
    intro t u v w
    rw [show (∑' b2, jointP π o t u * (secondMoment π 0 *
          (tau π b2 v * (X ^ 2 * (tau π u v * tau π v w))))) =
        ∑' b2, (jointP π o t u * (secondMoment π 0 *
          (X ^ 2 * (tau π u v * tau π v w)))) * tau π b2 v from
      tsum_congr fun b2 => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq v, ← hX]
    ring
  have hw : ∀ t u v : V,
      (∑' w, jointP π o t u * (secondMoment π 0 * (X ^ 3 * (tau π u v * tau π v w)))) =
        jointP π o t u * (secondMoment π 0 * (tau π u v * X ^ 4)) := by
    intro t u v
    rw [show (∑' w, jointP π o t u * (secondMoment π 0 *
          (X ^ 3 * (tau π u v * tau π v w)))) =
        ∑' w, (jointP π o t u * (secondMoment π 0 * (X ^ 3 * tau π u v))) * tau π v w from
      tsum_congr fun w => by ring]
    rw [ENNReal.tsum_mul_left, tau_row π hq v, ← hX]
    ring
  have hv : ∀ t u : V,
      (∑' v, jointP π o t u * (secondMoment π 0 * (tau π u v * X ^ 4))) =
        jointP π o t u * (secondMoment π 0 * X ^ 5) := by
    intro t u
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
  rw [tsum_congr fun u => tsum_congr fun t => tsum_congr fun v => tsum_congr fun w =>
      tsum_congr fun b2 => tsum_congr fun b3 => tsum_congr fun b4 => hb1s b2 b3 b4 t u v w]
  rw [tsum_congr fun u => tsum_congr fun t => tsum_congr fun v => tsum_congr fun w =>
      tsum_congr fun b2 => tsum_congr fun b3 => hb4 b2 b3 t u v w]
  rw [tsum_congr fun u => tsum_congr fun t => tsum_congr fun v => tsum_congr fun w =>
      tsum_congr fun b2 => hb3 b2 t u v w]
  rw [tsum_congr fun u => tsum_congr fun t => tsum_congr fun v => tsum_congr fun w =>
      hb2 t u v w]
  rw [tsum_congr fun u => tsum_congr fun t => tsum_congr fun v => hw t u v]
  rw [tsum_congr fun u => tsum_congr fun t => hv t u]
  rw [hut]
  ring

set_option maxHeartbeats 800000 in
-- Definitional reduction of the explicit nine-coordinate permutation is expensive.
/-- Source-order free-terminal sum with the root at `o`. -/
theorem siblingArmSlot_tsum [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (o : V) :
    (∑' b1, ∑' b2, ∑' b3, ∑' b4, ∑' t, ∑' s,
      siblingArmSlot π o b1 b2 b3 b4 t s) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  refine Eq.trans ?_ (siblingArmSlot_peel π hq o)
  simp only [siblingArmSlot]
  exact tsum_nine_perm siblingArmPerm
    (H := fun y0 y1 y2 y3 y4 y5 y6 y7 y8 =>
      siblingArmProd π o y7 y4 y5 y6 y1 y8 y0 y2 y3)

/-- Exact peel with the root at `b2`.  The nested order is
`v,w,u,b3,b4,o,t,b1,s`. -/
theorem siblingArmSlot_peel_chain [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (r : V) :
    (∑' v, ∑' w, ∑' u, ∑' b3, ∑' b4, ∑' o, ∑' t, ∑' b1, ∑' s,
        siblingArmProd π o b1 r b3 b4 t s u v w) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  classical
  set X : ℝ≥0∞ := ∑' x, tau π 0 x with hX
  have hb1s : ∀ o b3 b4 t u v w : V,
      (∑' b1, ∑' s, siblingArmProd π o b1 r b3 b4 t s u v w) =
        jointP π o t u * (secondMoment π 0 *
          (tau π r v * (tau π b3 w * (tau π b4 w * (tau π u v * tau π v w))))) := by
    intro o b3 b4 t u v w
    rw [show (∑' b1, ∑' s, siblingArmProd π o b1 r b3 b4 t s u v w) =
        ∑' b1, ∑' s, (jointP π o t u *
          (tau π r v * (tau π b3 w * (tau π b4 w * (tau π u v * tau π v w))))) *
            jointP π b1 s u from
      tsum_congr fun b1 => tsum_congr fun s => by simp only [siblingArmProd]; ring]
    simp only [ENNReal.tsum_mul_left]
    rw [← secondMoment_eq π u, secondMoment_root_independent π hq u]
    ring
  have hot : ∀ b3 b4 u v w : V,
      (∑' o, ∑' t, jointP π o t u * (secondMoment π 0 *
          (tau π r v * (tau π b3 w * (tau π b4 w * (tau π u v * tau π v w)))))) =
        secondMoment π 0 * (secondMoment π 0 *
          (tau π r v * (tau π b3 w * (tau π b4 w * (tau π u v * tau π v w))))) := by
    intro b3 b4 u v w
    rw [show (∑' o, ∑' t, jointP π o t u * (secondMoment π 0 *
          (tau π r v * (tau π b3 w * (tau π b4 w * (tau π u v * tau π v w)))))) =
        ∑' o, ∑' t, (secondMoment π 0 *
          (tau π r v * (tau π b3 w * (tau π b4 w * (tau π u v * tau π v w))))) *
            jointP π o t u from
      tsum_congr fun o => tsum_congr fun t => by ring]
    simp only [ENNReal.tsum_mul_left]
    rw [← secondMoment_eq π u, secondMoment_root_independent π hq u]
    ring
  have hb4 : ∀ b3 u v w : V,
      (∑' b4, secondMoment π 0 * (secondMoment π 0 *
          (tau π r v * (tau π b3 w * (tau π b4 w * (tau π u v * tau π v w)))))) =
        secondMoment π 0 * (secondMoment π 0 *
          (tau π r v * (tau π b3 w * (X * (tau π u v * tau π v w))))) := by
    intro b3 u v w
    rw [show (∑' b4, secondMoment π 0 * (secondMoment π 0 *
          (tau π r v * (tau π b3 w * (tau π b4 w * (tau π u v * tau π v w)))))) =
        ∑' b4, (secondMoment π 0 * (secondMoment π 0 *
          (tau π r v * (tau π b3 w * (tau π u v * tau π v w))))) * tau π b4 w from
      tsum_congr fun b4 => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq w, ← hX]
    ring
  have hb3 : ∀ u v w : V,
      (∑' b3, secondMoment π 0 * (secondMoment π 0 *
          (tau π r v * (tau π b3 w * (X * (tau π u v * tau π v w)))))) =
        secondMoment π 0 * (secondMoment π 0 *
          (tau π r v * (X ^ 2 * (tau π u v * tau π v w)))) := by
    intro u v w
    rw [show (∑' b3, secondMoment π 0 * (secondMoment π 0 *
          (tau π r v * (tau π b3 w * (X * (tau π u v * tau π v w)))))) =
        ∑' b3, (secondMoment π 0 * (secondMoment π 0 *
          (tau π r v * (X * (tau π u v * tau π v w))))) * tau π b3 w from
      tsum_congr fun b3 => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq w, ← hX]
    ring
  have hu : ∀ v w : V,
      (∑' u, secondMoment π 0 * (secondMoment π 0 *
          (tau π r v * (X ^ 2 * (tau π u v * tau π v w))))) =
        secondMoment π 0 * (secondMoment π 0 * (tau π r v * (tau π v w * X ^ 3))) := by
    intro v w
    rw [show (∑' u, secondMoment π 0 * (secondMoment π 0 *
          (tau π r v * (X ^ 2 * (tau π u v * tau π v w))))) =
        ∑' u, (secondMoment π 0 * (secondMoment π 0 *
          (tau π r v * (X ^ 2 * tau π v w)))) * tau π u v from
      tsum_congr fun u => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq v, ← hX]
    ring
  have hw : ∀ v : V,
      (∑' w, secondMoment π 0 * (secondMoment π 0 * (tau π r v * (tau π v w * X ^ 3)))) =
        secondMoment π 0 * (secondMoment π 0 * (tau π r v * X ^ 4)) := by
    intro v
    rw [show (∑' w, secondMoment π 0 * (secondMoment π 0 *
          (tau π r v * (tau π v w * X ^ 3)))) =
        ∑' w, (secondMoment π 0 * (secondMoment π 0 * (tau π r v * X ^ 3))) * tau π v w from
      tsum_congr fun w => by ring]
    rw [ENNReal.tsum_mul_left, tau_row π hq v, ← hX]
    ring
  have hv : (∑' v, secondMoment π 0 * (secondMoment π 0 * (tau π r v * X ^ 4))) =
      secondMoment π 0 * (secondMoment π 0 * X ^ 5) := by
    rw [show (∑' v, secondMoment π 0 * (secondMoment π 0 * (tau π r v * X ^ 4))) =
        ∑' v, (secondMoment π 0 * (secondMoment π 0 * X ^ 4)) * tau π r v from
      tsum_congr fun v => by ring]
    rw [ENNReal.tsum_mul_left, tau_row π hq r, ← hX]
    ring
  rw [tsum_congr fun v => tsum_congr fun w => tsum_congr fun u => tsum_congr fun b3 =>
      tsum_congr fun b4 => tsum_congr fun o => tsum_congr fun t => hb1s o b3 b4 t u v w]
  rw [tsum_congr fun v => tsum_congr fun w => tsum_congr fun u => tsum_congr fun b3 =>
      tsum_congr fun b4 => hot b3 b4 u v w]
  rw [tsum_congr fun v => tsum_congr fun w => tsum_congr fun u => tsum_congr fun b3 =>
      hb4 b3 u v w]
  rw [tsum_congr fun v => tsum_congr fun w => tsum_congr fun u => hb3 u v w]
  rw [tsum_congr fun v => tsum_congr fun w => hu v w]
  rw [tsum_congr fun v => hw v]
  rw [hv]
  ring

set_option maxHeartbeats 800000 in
-- Definitional reduction of the explicit nine-coordinate permutation is expensive.
/-- Source-order free-terminal sum with the root at `b2`. -/
theorem siblingArmSlot_tsum_root_chain [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (r : V) :
    (∑' o, ∑' b1, ∑' b3, ∑' b4, ∑' t, ∑' s,
      siblingArmSlot π o b1 r b3 b4 t s) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  refine Eq.trans ?_ (siblingArmSlot_peel_chain π hq r)
  simp only [siblingArmSlot]
  simpa [siblingArmChainPerm] using (tsum_nine_perm siblingArmChainPerm
    (H := fun y0 y1 y2 y3 y4 y5 y6 y7 y8 =>
      siblingArmProd π y5 y7 r y3 y4 y6 y8 y2 y0 y1))

/-- Exact peel with the root at `b3`.  The nested order is
`w,v,u,b4,b2,o,t,b1,s`. -/
theorem siblingArmSlot_peel_outer [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (r : V) :
    (∑' w, ∑' v, ∑' u, ∑' b4, ∑' b2, ∑' o, ∑' t, ∑' b1, ∑' s,
        siblingArmProd π o b1 b2 r b4 t s u v w) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  classical
  set X : ℝ≥0∞ := ∑' x, tau π 0 x with hX
  have hb1s : ∀ o b2 b4 t u v w : V,
      (∑' b1, ∑' s, siblingArmProd π o b1 b2 r b4 t s u v w) =
        jointP π o t u * (secondMoment π 0 *
          (tau π b2 v * (tau π r w * (tau π b4 w * (tau π u v * tau π v w))))) := by
    intro o b2 b4 t u v w
    rw [show (∑' b1, ∑' s, siblingArmProd π o b1 b2 r b4 t s u v w) =
        ∑' b1, ∑' s, (jointP π o t u *
          (tau π b2 v * (tau π r w * (tau π b4 w * (tau π u v * tau π v w))))) *
            jointP π b1 s u from
      tsum_congr fun b1 => tsum_congr fun s => by simp only [siblingArmProd]; ring]
    simp only [ENNReal.tsum_mul_left]
    rw [← secondMoment_eq π u, secondMoment_root_independent π hq u]
    ring
  have hot : ∀ b2 b4 u v w : V,
      (∑' o, ∑' t, jointP π o t u * (secondMoment π 0 *
          (tau π b2 v * (tau π r w * (tau π b4 w * (tau π u v * tau π v w)))))) =
        secondMoment π 0 * (secondMoment π 0 *
          (tau π b2 v * (tau π r w * (tau π b4 w * (tau π u v * tau π v w))))) := by
    intro b2 b4 u v w
    rw [show (∑' o, ∑' t, jointP π o t u * (secondMoment π 0 *
          (tau π b2 v * (tau π r w * (tau π b4 w * (tau π u v * tau π v w)))))) =
        ∑' o, ∑' t, (secondMoment π 0 *
          (tau π b2 v * (tau π r w * (tau π b4 w * (tau π u v * tau π v w))))) *
            jointP π o t u from
      tsum_congr fun o => tsum_congr fun t => by ring]
    simp only [ENNReal.tsum_mul_left]
    rw [← secondMoment_eq π u, secondMoment_root_independent π hq u]
    ring
  have hb2 : ∀ b4 u v w : V,
      (∑' b2, secondMoment π 0 * (secondMoment π 0 *
          (tau π b2 v * (tau π r w * (tau π b4 w * (tau π u v * tau π v w)))))) =
        secondMoment π 0 * (secondMoment π 0 *
          (X * (tau π r w * (tau π b4 w * (tau π u v * tau π v w))))) := by
    intro b4 u v w
    rw [show (∑' b2, secondMoment π 0 * (secondMoment π 0 *
          (tau π b2 v * (tau π r w * (tau π b4 w * (tau π u v * tau π v w)))))) =
        ∑' b2, (secondMoment π 0 * (secondMoment π 0 *
          (tau π r w * (tau π b4 w * (tau π u v * tau π v w))))) * tau π b2 v from
      tsum_congr fun b2 => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq v, ← hX]
    ring
  have hb4 : ∀ u v w : V,
      (∑' b4, secondMoment π 0 * (secondMoment π 0 *
          (X * (tau π r w * (tau π b4 w * (tau π u v * tau π v w)))))) =
        secondMoment π 0 * (secondMoment π 0 *
          (X ^ 2 * (tau π r w * (tau π u v * tau π v w)))) := by
    intro u v w
    rw [show (∑' b4, secondMoment π 0 * (secondMoment π 0 *
          (X * (tau π r w * (tau π b4 w * (tau π u v * tau π v w)))))) =
        ∑' b4, (secondMoment π 0 * (secondMoment π 0 *
          (X * (tau π r w * (tau π u v * tau π v w))))) * tau π b4 w from
      tsum_congr fun b4 => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq w, ← hX]
    ring
  have hu : ∀ v w : V,
      (∑' u, secondMoment π 0 * (secondMoment π 0 *
          (X ^ 2 * (tau π r w * (tau π u v * tau π v w))))) =
        secondMoment π 0 * (secondMoment π 0 *
          (X ^ 3 * (tau π r w * tau π v w))) := by
    intro v w
    rw [show (∑' u, secondMoment π 0 * (secondMoment π 0 *
          (X ^ 2 * (tau π r w * (tau π u v * tau π v w))))) =
        ∑' u, (secondMoment π 0 * (secondMoment π 0 *
          (X ^ 2 * (tau π r w * tau π v w)))) * tau π u v from
      tsum_congr fun u => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq v, ← hX]
    ring
  have hv : ∀ w : V,
      (∑' v, secondMoment π 0 * (secondMoment π 0 * (X ^ 3 * (tau π r w * tau π v w)))) =
        secondMoment π 0 * (secondMoment π 0 * (tau π r w * X ^ 4)) := by
    intro w
    rw [show (∑' v, secondMoment π 0 * (secondMoment π 0 *
          (X ^ 3 * (tau π r w * tau π v w)))) =
        ∑' v, (secondMoment π 0 * (secondMoment π 0 * (tau π r w * X ^ 3))) * tau π v w from
      tsum_congr fun v => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq w, ← hX]
    ring
  have hw : (∑' w, secondMoment π 0 * (secondMoment π 0 * (tau π r w * X ^ 4))) =
      secondMoment π 0 * (secondMoment π 0 * X ^ 5) := by
    rw [show (∑' w, secondMoment π 0 * (secondMoment π 0 * (tau π r w * X ^ 4))) =
        ∑' w, (secondMoment π 0 * (secondMoment π 0 * X ^ 4)) * tau π r w from
      tsum_congr fun w => by ring]
    rw [ENNReal.tsum_mul_left, tau_row π hq r, ← hX]
    ring
  rw [tsum_congr fun w => tsum_congr fun v => tsum_congr fun u => tsum_congr fun b4 =>
      tsum_congr fun b2 => tsum_congr fun o => tsum_congr fun t => hb1s o b2 b4 t u v w]
  rw [tsum_congr fun w => tsum_congr fun v => tsum_congr fun u => tsum_congr fun b4 =>
      tsum_congr fun b2 => hot b2 b4 u v w]
  rw [tsum_congr fun w => tsum_congr fun v => tsum_congr fun u => tsum_congr fun b4 =>
      hb2 b4 u v w]
  rw [tsum_congr fun w => tsum_congr fun v => tsum_congr fun u => hb4 u v w]
  rw [tsum_congr fun w => tsum_congr fun v => hu v w]
  rw [tsum_congr fun w => hv w]
  rw [hw]
  ring

set_option maxHeartbeats 800000 in
-- Definitional reduction of the explicit nine-coordinate permutation is expensive.
/-- Source-order free-terminal sum with the root at `b3`. -/
theorem siblingArmSlot_tsum_root_outer [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (r : V) :
    (∑' o, ∑' b1, ∑' b2, ∑' b4, ∑' t, ∑' s,
      siblingArmSlot π o b1 b2 r b4 t s) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  refine Eq.trans ?_ (siblingArmSlot_peel_outer π hq r)
  simp only [siblingArmSlot]
  simpa [siblingArmOuterPerm] using (tsum_nine_perm siblingArmOuterPerm
    (H := fun y0 y1 y2 y3 y4 y5 y6 y7 y8 =>
      siblingArmProd π y5 y7 y4 r y3 y6 y8 y2 y1 y0))

set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.siblingArmSlot_peel
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.siblingArmSlot_tsum
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.siblingArmSlot_tsum_root_chain
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.siblingArmSlot_tsum_root_outer

end PercLib.CriticalLRP.SixPoint.MixedSixth
