/- Exact evaluation of the bounded second-residual-attachment diagram. -/
module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.ResidualSecond.Defs

/-!
Peel evaluations for the residual-second diagram

The two joint pairs evaluate to native second moments and the five residual
links to susceptibilities, including both root roles.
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

/-- Nine nested extended sums as one sum over `Fin 9 → V`. -/
theorem tsum_fin9 [Countable V] (G : (Fin 9 → V) → ℝ≥0∞) :
    (∑' X : Fin 9 → V, G X) =
      ∑' x0, ∑' x1, ∑' x2, ∑' x3, ∑' x4, ∑' x5, ∑' x6, ∑' x7, ∑' x8,
        G ![x0,x1,x2,x3,x4,x5,x6,x7,x8] := by
  rw [← Equiv.tsum_eq fin9Prod.symm G]
  simp only [ENNReal.tsum_prod']
  rfl

/-- A ninefold extended sum is invariant under coordinate permutation. -/
theorem tsum_fin9_perm (σ : Equiv.Perm (Fin 9)) (G : (Fin 9 → V) → ℝ≥0∞) :
    (∑' X : Fin 9 → V, G (fun i => X (σ i))) = ∑' X : Fin 9 → V, G X :=
  Equiv.tsum_eq (Equiv.arrowCongr σ.symm (Equiv.refl V)) G

/-- Nested-sum form of `tsum_fin9_perm`. -/
theorem tsum_nine_perm [Countable V] (σ : Equiv.Perm (Fin 9))
    (H : V → V → V → V → V → V → V → V → V → ℝ≥0∞) :
    (∑' x0, ∑' x1, ∑' x2, ∑' x3, ∑' x4, ∑' x5, ∑' x6, ∑' x7, ∑' x8,
      H (![x0,x1,x2,x3,x4,x5,x6,x7,x8] (σ 0))
        (![x0,x1,x2,x3,x4,x5,x6,x7,x8] (σ 1))
        (![x0,x1,x2,x3,x4,x5,x6,x7,x8] (σ 2))
        (![x0,x1,x2,x3,x4,x5,x6,x7,x8] (σ 3))
        (![x0,x1,x2,x3,x4,x5,x6,x7,x8] (σ 4))
        (![x0,x1,x2,x3,x4,x5,x6,x7,x8] (σ 5))
        (![x0,x1,x2,x3,x4,x5,x6,x7,x8] (σ 6))
        (![x0,x1,x2,x3,x4,x5,x6,x7,x8] (σ 7))
        (![x0,x1,x2,x3,x4,x5,x6,x7,x8] (σ 8))) =
      ∑' x0, ∑' x1, ∑' x2, ∑' x3, ∑' x4, ∑' x5, ∑' x6, ∑' x7, ∑' x8,
        H x0 x1 x2 x3 x4 x5 x6 x7 x8 := by
  calc
    _ = ∑' X : Fin 9 → V, H (X (σ 0)) (X (σ 1)) (X (σ 2)) (X (σ 3))
          (X (σ 4)) (X (σ 5)) (X (σ 6)) (X (σ 7)) (X (σ 8)) :=
      (tsum_fin9 _).symm
    _ = ∑' X : Fin 9 → V, H (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) (X 6) (X 7) (X 8) :=
      tsum_fin9_perm σ
        (G := fun X => H (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) (X 6) (X 7) (X 8))
    _ = _ := tsum_fin9 _

/-- The exact peel at a root on the first joint.  The summation order is
`v,b1,b3,b4,c,c',b2,t,s`.  The five residual sums give one susceptibility each;
the two joint pairs then give the native second moment twice. -/
theorem residualSecondSlot_peel [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (o : V) :
    (∑' v, ∑' b1, ∑' b3, ∑' b4, ∑' c, ∑' c', ∑' b2, ∑' t, ∑' s,
        residualSecondProd π o b1 b2 b3 b4 t s v c c') =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  classical
  set X : ℝ≥0∞ := ∑' x, tau π 0 x with hX
  have hs : ∀ v b1 b3 b4 c c' b2 t : V,
      (∑' s, residualSecondProd π o b1 b2 b3 b4 t s v c c') =
        jointP π o b1 v * (jointP π b3 b4 v *
          (tau π b2 c * (tau π c v * (tau π t c' * (tau π c' c * X))))) := by
    intro v b1 b3 b4 c c' b2 t
    rw [show (∑' s, residualSecondProd π o b1 b2 b3 b4 t s v c c') =
        ∑' s, (jointP π o b1 v * (jointP π b3 b4 v *
          (tau π b2 c * (tau π c v * (tau π t c' * tau π c' c))))) * tau π s c' from
      tsum_congr fun s => by simp only [residualSecondProd]; ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq c']
    rw [← hX]
    ring
  have ht : ∀ v b1 b3 b4 c c' b2 : V,
      (∑' t, jointP π o b1 v * (jointP π b3 b4 v *
          (tau π b2 c * (tau π c v * (tau π t c' * (tau π c' c * X)))))) =
        jointP π o b1 v * (jointP π b3 b4 v *
          (tau π b2 c * (tau π c v * (tau π c' c * X ^ 2)))) := by
    intro v b1 b3 b4 c c' b2
    rw [show (∑' t, jointP π o b1 v * (jointP π b3 b4 v *
        (tau π b2 c * (tau π c v * (tau π t c' * (tau π c' c * X)))))) =
        ∑' t, (jointP π o b1 v * (jointP π b3 b4 v *
          (tau π b2 c * (tau π c v * (tau π c' c * X))))) * tau π t c' from
      tsum_congr fun t => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq c']
    rw [← hX]
    ring
  have hb2 : ∀ v b1 b3 b4 c c' : V,
      (∑' b2, jointP π o b1 v * (jointP π b3 b4 v *
          (tau π b2 c * (tau π c v * (tau π c' c * X ^ 2))))) =
        jointP π o b1 v * (jointP π b3 b4 v *
          (tau π c v * (tau π c' c * X ^ 3))) := by
    intro v b1 b3 b4 c c'
    rw [show (∑' b2, jointP π o b1 v * (jointP π b3 b4 v *
        (tau π b2 c * (tau π c v * (tau π c' c * X ^ 2))))) =
        ∑' b2, (jointP π o b1 v * (jointP π b3 b4 v *
          (tau π c v * (tau π c' c * X ^ 2)))) * tau π b2 c from
      tsum_congr fun b2 => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq c]
    rw [← hX]
    ring
  have hc' : ∀ v b1 b3 b4 c : V,
      (∑' c', jointP π o b1 v * (jointP π b3 b4 v *
          (tau π c v * (tau π c' c * X ^ 3)))) =
        jointP π o b1 v * (jointP π b3 b4 v * (tau π c v * X ^ 4)) := by
    intro v b1 b3 b4 c
    rw [show (∑' c', jointP π o b1 v * (jointP π b3 b4 v *
        (tau π c v * (tau π c' c * X ^ 3)))) =
        ∑' c', (jointP π o b1 v * (jointP π b3 b4 v * (tau π c v * X ^ 3))) *
          tau π c' c from
      tsum_congr fun c' => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq c]
    rw [← hX]
    ring
  have hc : ∀ v b1 b3 b4 : V,
      (∑' c, jointP π o b1 v * (jointP π b3 b4 v * (tau π c v * X ^ 4))) =
        jointP π o b1 v * (jointP π b3 b4 v * X ^ 5) := by
    intro v b1 b3 b4
    rw [show (∑' c, jointP π o b1 v * (jointP π b3 b4 v * (tau π c v * X ^ 4))) =
        ∑' c, (jointP π o b1 v * (jointP π b3 b4 v * X ^ 4)) * tau π c v from
      tsum_congr fun c => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq v]
    rw [← hX]
    ring
  have hb34 : ∀ v b1 : V,
      (∑' b3, ∑' b4, jointP π o b1 v * (jointP π b3 b4 v * X ^ 5)) =
        jointP π o b1 v * (secondMoment π 0 * X ^ 5) := by
    intro v b1
    rw [show (∑' b3, ∑' b4, jointP π o b1 v * (jointP π b3 b4 v * X ^ 5)) =
        ∑' b3, ∑' b4, (jointP π o b1 v * X ^ 5) * jointP π b3 b4 v from
      tsum_congr fun b3 => tsum_congr fun b4 => by ring]
    simp only [ENNReal.tsum_mul_left]
    rw [show (∑' b3, ∑' b4, jointP π b3 b4 v) = secondMoment π v from
      (secondMoment_eq π v).symm]
    rw [secondMoment_root_independent π hq v]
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
  rw [tsum_congr fun v => tsum_congr fun b1 => tsum_congr fun b3 => tsum_congr fun b4 =>
      tsum_congr fun c => tsum_congr fun c' => tsum_congr fun b2 => tsum_congr fun t =>
        hs v b1 b3 b4 c c' b2 t]
  rw [tsum_congr fun v => tsum_congr fun b1 => tsum_congr fun b3 => tsum_congr fun b4 =>
      tsum_congr fun c => tsum_congr fun c' => tsum_congr fun b2 => ht v b1 b3 b4 c c' b2]
  rw [tsum_congr fun v => tsum_congr fun b1 => tsum_congr fun b3 => tsum_congr fun b4 =>
      tsum_congr fun c => tsum_congr fun c' => hb2 v b1 b3 b4 c c']
  rw [tsum_congr fun v => tsum_congr fun b1 => tsum_congr fun b3 => tsum_congr fun b4 =>
      tsum_congr fun c => hc' v b1 b3 b4 c]
  rw [tsum_congr fun v => tsum_congr fun b1 => tsum_congr fun b3 => tsum_congr fun b4 =>
      hc v b1 b3 b4]
  rw [tsum_congr fun v => tsum_congr fun b1 => hb34 v b1]
  rw [hb1v]
  ring

/-- In the source terminal order, the full free-leaf sum is exactly
`(E|K|²)² (E|K|)^5`.  No moment is assumed finite. -/
theorem residualSecondSlot_tsum [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (o : V) :
    (∑' b1, ∑' b2, ∑' b3, ∑' b4, ∑' t, ∑' s,
      residualSecondSlot π o b1 b2 b3 b4 t s) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  refine Eq.trans ?_ (residualSecondSlot_peel π hq o)
  simp only [residualSecondSlot]
  exact tsum_nine_perm residualSecondPerm
    (H := fun y0 y1 y2 y3 y4 y5 y6 y7 y8 =>
      residualSecondProd π o y1 y6 y2 y3 y7 y8 y0 y4 y5)

/-- The root-on-residual-chain peel.  After the two free joint pairs, the landing
point `c'`, the spine centre `v`, and the first landing point `c` each supply one of the
remaining susceptibility factors. -/
theorem residualSecondSlot_peel_chain [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (r : V) :
    (∑' c, ∑' v, ∑' c', ∑' b4, ∑' b3, ∑' b1, ∑' b0, ∑' t, ∑' s,
        residualSecondProd π b0 b1 r b3 b4 t s v c c') =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  classical
  set X : ℝ≥0∞ := ∑' x, tau π 0 x with hX
  have hs : ∀ c v b4 b3 b1 b0 c' t : V,
      (∑' s, residualSecondProd π b0 b1 r b3 b4 t s v c c') =
        jointP π b0 b1 v * (jointP π b3 b4 v *
          (tau π r c * (tau π c v * (tau π t c' * (tau π c' c * X))))) := by
    intro c v b4 b3 b1 b0 c' t
    rw [show (∑' s, residualSecondProd π b0 b1 r b3 b4 t s v c c') =
        ∑' s, (jointP π b0 b1 v * (jointP π b3 b4 v *
          (tau π r c * (tau π c v * (tau π t c' * tau π c' c))))) * tau π s c' from
      tsum_congr fun s => by simp only [residualSecondProd]; ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq c']
    rw [← hX]
    ring
  have ht : ∀ c v b4 b3 b1 b0 c' : V,
      (∑' t, jointP π b0 b1 v * (jointP π b3 b4 v *
          (tau π r c * (tau π c v * (tau π t c' * (tau π c' c * X)))))) =
        jointP π b0 b1 v * (jointP π b3 b4 v *
          (tau π r c * (tau π c v * (tau π c' c * X ^ 2)))) := by
    intro c v b4 b3 b1 b0 c'
    rw [show (∑' t, jointP π b0 b1 v * (jointP π b3 b4 v *
        (tau π r c * (tau π c v * (tau π t c' * (tau π c' c * X)))))) =
        ∑' t, (jointP π b0 b1 v * (jointP π b3 b4 v *
          (tau π r c * (tau π c v * (tau π c' c * X))))) * tau π t c' from
      tsum_congr fun t => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq c']
    rw [← hX]
    ring
  have hb01 : ∀ c v b4 b3 c' : V,
      (∑' b1, ∑' b0, jointP π b0 b1 v * (jointP π b3 b4 v *
          (tau π r c * (tau π c v * (tau π c' c * X ^ 2))))) =
        jointP π b3 b4 v * (secondMoment π 0 *
          (tau π r c * (tau π c v * (tau π c' c * X ^ 2)))) := by
    intro c v b4 b3 c'
    rw [show (∑' b1, ∑' b0, jointP π b0 b1 v * (jointP π b3 b4 v *
        (tau π r c * (tau π c v * (tau π c' c * X ^ 2))))) =
        ∑' b1, ∑' b0, (jointP π b3 b4 v *
          (tau π r c * (tau π c v * (tau π c' c * X ^ 2)))) * jointP π b0 b1 v from
      tsum_congr fun b1 => tsum_congr fun b0 => by ring]
    simp only [ENNReal.tsum_mul_left]
    rw [show (∑' b1, ∑' b0, jointP π b0 b1 v) = ∑' a, ∑' b, jointP π a b v from
      ENNReal.tsum_comm]
    rw [← secondMoment_eq π v, secondMoment_root_independent π hq v]
    ring
  have hb34 : ∀ c v c' : V,
      (∑' b4, ∑' b3, jointP π b3 b4 v * (secondMoment π 0 *
          (tau π r c * (tau π c v * (tau π c' c * X ^ 2))))) =
        secondMoment π 0 * (secondMoment π 0 *
          (tau π r c * (tau π c v * (tau π c' c * X ^ 2)))) := by
    intro c v c'
    rw [show (∑' b4, ∑' b3, jointP π b3 b4 v * (secondMoment π 0 *
        (tau π r c * (tau π c v * (tau π c' c * X ^ 2))))) =
        ∑' b4, ∑' b3, (secondMoment π 0 *
          (tau π r c * (tau π c v * (tau π c' c * X ^ 2)))) * jointP π b3 b4 v from
      tsum_congr fun b4 => tsum_congr fun b3 => by ring]
    simp only [ENNReal.tsum_mul_left]
    rw [show (∑' b4, ∑' b3, jointP π b3 b4 v) = ∑' a, ∑' b, jointP π a b v from
      ENNReal.tsum_comm]
    rw [← secondMoment_eq π v, secondMoment_root_independent π hq v]
    ring
  have hc' : ∀ c v : V,
      (∑' c', secondMoment π 0 * (secondMoment π 0 *
          (tau π r c * (tau π c v * (tau π c' c * X ^ 2))))) =
        secondMoment π 0 * (secondMoment π 0 *
          (tau π r c * (tau π c v * X ^ 3))) := by
    intro c v
    rw [show (∑' c', secondMoment π 0 * (secondMoment π 0 *
        (tau π r c * (tau π c v * (tau π c' c * X ^ 2))))) =
        ∑' c', (secondMoment π 0 * (secondMoment π 0 *
          (tau π r c * (tau π c v * X ^ 2)))) * tau π c' c from
      tsum_congr fun c' => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq c]
    rw [← hX]
    ring
  have hv : ∀ c : V,
      (∑' v, secondMoment π 0 * (secondMoment π 0 *
          (tau π r c * (tau π c v * X ^ 3)))) =
        secondMoment π 0 * (secondMoment π 0 * (tau π r c * X ^ 4)) := by
    intro c
    rw [show (∑' v, secondMoment π 0 * (secondMoment π 0 *
        (tau π r c * (tau π c v * X ^ 3)))) =
        ∑' v, (secondMoment π 0 * (secondMoment π 0 * (tau π r c * X ^ 3))) * tau π c v from
      tsum_congr fun v => by ring]
    rw [ENNReal.tsum_mul_left, tau_row π hq c]
    rw [← hX]
    ring
  have hcr : (∑' c, secondMoment π 0 * (secondMoment π 0 * (tau π r c * X ^ 4))) =
      secondMoment π 0 * (secondMoment π 0 * X ^ 5) := by
    rw [show (∑' c, secondMoment π 0 * (secondMoment π 0 * (tau π r c * X ^ 4))) =
        ∑' c, (secondMoment π 0 * (secondMoment π 0 * X ^ 4)) * tau π r c from
      tsum_congr fun c => by ring]
    rw [ENNReal.tsum_mul_left, tau_row π hq r]
    rw [← hX]
    ring
  rw [tsum_congr fun c => tsum_congr fun v => tsum_congr fun c' =>
      tsum_congr fun b4 => tsum_congr fun b3 => tsum_congr fun b1 => tsum_congr fun b0 =>
        tsum_congr fun t => hs c v b4 b3 b1 b0 c' t]
  rw [tsum_congr fun c => tsum_congr fun v => tsum_congr fun c' =>
      tsum_congr fun b4 => tsum_congr fun b3 => tsum_congr fun b1 => tsum_congr fun b0 =>
        ht c v b4 b3 b1 b0 c']
  rw [tsum_congr fun c => tsum_congr fun v => tsum_congr fun c' =>
      tsum_congr fun b4 => tsum_congr fun b3 => hb01 c v b4 b3 c']
  rw [tsum_congr fun c => tsum_congr fun v => tsum_congr fun c' => hb34 c v c']
  rw [tsum_congr fun c => tsum_congr fun v => hc' c v]
  rw [tsum_congr fun c => hv c]
  rw [hcr]
  ring

/-- Root-on-chain form of `residualSecondSlot_tsum`. -/
theorem residualSecondSlot_tsum_root_chain [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (r : V) :
    (∑' b0, ∑' b1, ∑' b3, ∑' b4, ∑' t, ∑' s,
      residualSecondSlot π b0 b1 r b3 b4 t s) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  refine Eq.trans ?_ (residualSecondSlot_peel_chain π hq r)
  simp only [residualSecondSlot]
  exact tsum_nine_perm residualSecondChainPerm
    (H := fun y0 y1 y2 y3 y4 y5 y6 y7 y8 =>
      residualSecondProd π y6 y5 r y4 y3 y7 y8 y1 y0 y2)

end PercLib.CriticalLRP.SixPoint.MixedSixth
