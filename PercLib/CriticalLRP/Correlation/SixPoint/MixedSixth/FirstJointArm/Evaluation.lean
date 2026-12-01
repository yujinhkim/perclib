/-
Accepted and independently rebuilt from Ultramath `smx54j170`, member `m5`.
Production review base `deb0ac22d0d6f02ea59b04ca385bde26cf2a619c`;
reviewed archived scratch sources in
`.ultramath/smx54j170/m5/FirstJointArm-packet.tar.gz`, below `overlay/`,
with unchanged production-relative paths.
-/

/- Exact peel and finite-reindexing evaluations for the j = 2, i = 1 diagram. -/
module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.FirstJointArm.Realization

/-!
# Exact evaluation of the first-joint-arm diagram

The reflected fourth-arm evaluation handles a root on `b₂`. A root on the original
`o` becomes a residual leaf of the fourth-arm diagram, so it needs the additional exact
peel proved here. All identities are in `ℝ≥0∞`; no moment-finiteness hypothesis is used.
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

/-- Exact peel at the original root `o`. The summation order is
`u,s,b₁,v,b₃,b₄,c,t,b₂`: first the three links towards `v`, then the joint at `v`,
the link to `u`, the joint at `u`, and finally the rooted link. -/
theorem firstJointArmSlot_peel [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (o : V) :
    (∑' u, ∑' s, ∑' b1, ∑' v, ∑' b3, ∑' b4, ∑' c, ∑' t, ∑' b2,
        firstJointArmProd π o b1 b2 b3 b4 t s v u c) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  classical
  set X : ℝ≥0∞ := ∑' x, tau π 0 x with hX
  have hb2 : ∀ u s b1 v b3 b4 c t : V,
      (∑' b2, firstJointArmProd π o b1 b2 b3 b4 t s v u c) =
        jointP π b4 b3 v * (jointP π b1 s u *
          (tau π c v * (tau π t c * (tau π v u * (tau π o u * X))))) := by
    intro u s b1 v b3 b4 c t
    rw [show (∑' b2, firstJointArmProd π o b1 b2 b3 b4 t s v u c) =
        ∑' b2, (jointP π b4 b3 v * (jointP π b1 s u *
          (tau π c v * (tau π t c * (tau π v u * tau π o u))))) * tau π b2 c from
      tsum_congr fun b2 => by simp only [firstJointArmProd]; ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq c, ← hX]
    ring
  have ht : ∀ u s b1 v b3 b4 c : V,
      (∑' t, jointP π b4 b3 v * (jointP π b1 s u *
          (tau π c v * (tau π t c * (tau π v u * (tau π o u * X)))))) =
        jointP π b4 b3 v * (jointP π b1 s u *
          (tau π c v * (tau π v u * (tau π o u * X ^ 2)))) := by
    intro u s b1 v b3 b4 c
    rw [show (∑' t, jointP π b4 b3 v * (jointP π b1 s u *
          (tau π c v * (tau π t c * (tau π v u * (tau π o u * X)))))) =
        ∑' t, (jointP π b4 b3 v * (jointP π b1 s u *
          (tau π c v * (tau π v u * (tau π o u * X))))) * tau π t c from
      tsum_congr fun t => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq c, ← hX]
    ring
  have hc : ∀ u s b1 v b3 b4 : V,
      (∑' c, jointP π b4 b3 v * (jointP π b1 s u *
          (tau π c v * (tau π v u * (tau π o u * X ^ 2))))) =
        jointP π b4 b3 v * (jointP π b1 s u *
          (tau π v u * (tau π o u * X ^ 3))) := by
    intro u s b1 v b3 b4
    rw [show (∑' c, jointP π b4 b3 v * (jointP π b1 s u *
          (tau π c v * (tau π v u * (tau π o u * X ^ 2))))) =
        ∑' c, (jointP π b4 b3 v * (jointP π b1 s u *
          (tau π v u * (tau π o u * X ^ 2)))) * tau π c v from
      tsum_congr fun c => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq v, ← hX]
    ring
  have hb34 : ∀ u s b1 v : V,
      (∑' b3, ∑' b4, jointP π b4 b3 v * (jointP π b1 s u *
          (tau π v u * (tau π o u * X ^ 3)))) =
        jointP π b1 s u * (secondMoment π 0 *
          (tau π v u * (tau π o u * X ^ 3))) := by
    intro u s b1 v
    rw [show (∑' b3, ∑' b4, jointP π b4 b3 v * (jointP π b1 s u *
          (tau π v u * (tau π o u * X ^ 3)))) =
        ∑' b3, ∑' b4, (jointP π b1 s u *
          (tau π v u * (tau π o u * X ^ 3))) * jointP π b4 b3 v from
      tsum_congr fun b3 => tsum_congr fun b4 => by ring]
    simp only [ENNReal.tsum_mul_left]
    rw [show (∑' b3, ∑' b4, jointP π b4 b3 v) = ∑' a, ∑' b, jointP π a b v from
      ENNReal.tsum_comm]
    rw [← secondMoment_eq π v, secondMoment_root_independent π hq v]
    ring
  have hv : ∀ u s b1 : V,
      (∑' v, jointP π b1 s u * (secondMoment π 0 *
          (tau π v u * (tau π o u * X ^ 3)))) =
        jointP π b1 s u * (secondMoment π 0 * (tau π o u * X ^ 4)) := by
    intro u s b1
    rw [show (∑' v, jointP π b1 s u * (secondMoment π 0 *
          (tau π v u * (tau π o u * X ^ 3)))) =
        ∑' v, (jointP π b1 s u * (secondMoment π 0 *
          (tau π o u * X ^ 3))) * tau π v u from
      tsum_congr fun v => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq u, ← hX]
    ring
  have hb1s : ∀ u : V,
      (∑' s, ∑' b1, jointP π b1 s u * (secondMoment π 0 *
          (tau π o u * X ^ 4))) =
        secondMoment π 0 * (secondMoment π 0 * (tau π o u * X ^ 4)) := by
    intro u
    rw [show (∑' s, ∑' b1, jointP π b1 s u * (secondMoment π 0 *
          (tau π o u * X ^ 4))) =
        ∑' s, ∑' b1, (secondMoment π 0 * (tau π o u * X ^ 4)) * jointP π b1 s u from
      tsum_congr fun s => tsum_congr fun b1 => by ring]
    simp only [ENNReal.tsum_mul_left]
    rw [show (∑' s, ∑' b1, jointP π b1 s u) = ∑' a, ∑' b, jointP π a b u from
      ENNReal.tsum_comm]
    rw [← secondMoment_eq π u, secondMoment_root_independent π hq u]
    ring
  have hu : (∑' u, secondMoment π 0 * (secondMoment π 0 * (tau π o u * X ^ 4))) =
      secondMoment π 0 * (secondMoment π 0 * X ^ 5) := by
    rw [show (∑' u, secondMoment π 0 * (secondMoment π 0 * (tau π o u * X ^ 4))) =
        ∑' u, (secondMoment π 0 * (secondMoment π 0 * X ^ 4)) * tau π o u from
      tsum_congr fun u => by ring]
    rw [ENNReal.tsum_mul_left, tau_row π hq o, ← hX]
    ring
  rw [tsum_congr fun u => tsum_congr fun s => tsum_congr fun b1 => tsum_congr fun v =>
      tsum_congr fun b3 => tsum_congr fun b4 => tsum_congr fun c => tsum_congr fun t =>
        hb2 u s b1 v b3 b4 c t]
  rw [tsum_congr fun u => tsum_congr fun s => tsum_congr fun b1 => tsum_congr fun v =>
      tsum_congr fun b3 => tsum_congr fun b4 => tsum_congr fun c => ht u s b1 v b3 b4 c]
  rw [tsum_congr fun u => tsum_congr fun s => tsum_congr fun b1 => tsum_congr fun v =>
      tsum_congr fun b3 => tsum_congr fun b4 => hc u s b1 v b3 b4]
  rw [tsum_congr fun u => tsum_congr fun s => tsum_congr fun b1 => tsum_congr fun v =>
      hb34 u s b1 v]
  rw [tsum_congr fun u => tsum_congr fun s => tsum_congr fun b1 => hv u s b1]
  rw [tsum_congr fun u => hb1s u]
  rw [hu]
  ring

set_option maxHeartbeats 800000 in
-- Definitional reduction of the explicit nine-coordinate permutation is expensive.
/-- Source-order free-terminal sum at a root on the original `o`. -/
theorem firstJointArmSlot_tsum [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (o : V) :
    (∑' b1, ∑' b2, ∑' b3, ∑' b4, ∑' t, ∑' s,
      firstJointArmSlot π o b1 b2 b3 b4 t s) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  refine Eq.trans ?_ (firstJointArmSlot_peel π hq o)
  simp only [firstJointArmSlot]
  exact tsum_nine_perm firstJointArmPerm
    (H := fun y0 y1 y2 y3 y4 y5 y6 y7 y8 =>
      firstJointArmProd π o y2 y8 y4 y5 y7 y1 y3 y0 y6)

/-- Pattern-permuted evaluation at the original root, bundled over `Fin 6 → V`. -/
theorem firstJointArmSlot_tsum_fin6_perm [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (o : V)
    (σ : Equiv.Perm (Fin 6)) :
    (∑' L : Fin 6 → V, firstJointArmSlot π o
      (L (σ 0)) (L (σ 1)) (L (σ 2)) (L (σ 3)) (L (σ 4)) (L (σ 5))) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  calc
    _ = ∑' L : Fin 6 → V, firstJointArmSlot π o
        (L 0) (L 1) (L 2) (L 3) (L 4) (L 5) :=
      PercLib.CriticalLRP.TreeExpansion.HubK2.tsum_fin6_perm σ _
    _ = ∑' b1, ∑' b2, ∑' b3, ∑' b4, ∑' t, ∑' s,
        firstJointArmSlot π o b1 b2 b3 b4 t s :=
      PercLib.CriticalLRP.TreeExpansion.HubK2.tsum_fin6 _
    _ = _ := firstJointArmSlot_tsum π hq o

/-- Plain-function version of `firstJointArmSlot_tsum_fin6_perm`. -/
theorem firstJointArmSlot_tsum_fin6_reindex [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (o : V)
    (f : Fin 6 → Fin 6) (hf : Function.Bijective f) :
    (∑' L : Fin 6 → V, firstJointArmSlot π o
      (L (f 0)) (L (f 1)) (L (f 2)) (L (f 3)) (L (f 4)) (L (f 5))) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 :=
  firstJointArmSlot_tsum_fin6_perm π hq o (Equiv.ofBijective f hf)

/-- Root-chain evaluation transported through the comb reflection. The composite
permutation accounts for `(o,b₁,b₃,b₄,t,s) ↦ (b₄,b₃,o,b₁,t,s)` in the fourth-arm slot. -/
theorem firstJointArmSlot_tsum_root_chain_fin6_reindex
    [Countable V] [AddCommGroup V] (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (r : V)
    (f : Fin 6 → Fin 6) (hf : Function.Bijective f) :
    (∑' L : Fin 6 → V, firstJointArmSlot π (L (f 0)) (L (f 1)) r
      (L (f 2)) (L (f 3)) (L (f 4)) (L (f 5))) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  have hg : Function.Bijective (f ∘ firstJointArmReflect) :=
    hf.comp firstJointArmReflect_bijective
  simpa [Function.comp_def, firstJointArmSlot_eq_fourthArm_reflect,
    firstJointArmReflect] using
      (fourthArmSlot_tsum_root_chain_fin6_reindex π hq r
        (f ∘ firstJointArmReflect) hg)

set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.firstJointArmSlot_peel
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.firstJointArmSlot_tsum
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.firstJointArmSlot_tsum_fin6_reindex
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.firstJointArmSlot_tsum_root_chain_fin6_reindex

end PercLib.CriticalLRP.SixPoint.MixedSixth
