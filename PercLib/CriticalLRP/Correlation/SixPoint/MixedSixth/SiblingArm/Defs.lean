/-
Accepted and independently rebuilt from Ultramath `smx55p1yd`, member `m8`.
Production review base `deb0ac22d0d6f02ea59b04ca385bde26cf2a619c`;
current integration base `d815821c3bab8ba642a7df757c35b6f3bf54bcc9`.
Reviewed scratch sources in `.ultramath/smx55p1yd/m8/`.
-/

module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.FourthArm.Main

/-!
# The `j = 0`, `i = 1` mixed-sixth class

Provenance: new work in Ultramath `smx55p1yd/m8`, checked against the integrated
`MixedSixth` sources and `.scratch/source/paper-tex.txt`, lines 1228--1246.
This is one literal `SevenShape` class, not a coefficient-cover or full-moment claim.

The first joint has centre `u` and leaves `o,t`, certified by `p0` and
`Q ++ p0.dropUntil c`.  The second has centre `u` and leaves `b1,s`, certified by
`p1` and `Q' ++ p1.dropUntil c'`.  The residual links are `p2,p3,p4,s1,s2`.
Suffixes are shared only inside their genuine joint certificates; distinct groups
have pairwise disjoint edge sets.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal BigOperators
open PercLib.Percolation.Bond
open PercLib.CriticalLRP.TreeExpansion.FivePoint

namespace PercLib.CriticalLRP.SixPoint.MixedSixth

open PercLib.CriticalLRP.TreeExpansion.SixPoint
open PercLib.CriticalLRP.TreeExpansion.SevenPoint

variable {V : Type*}

/-- Two genuine joints and five two-point links for first split `j = 0` and
second attachment `i = 1`.  The two attachment points occur only inside the
finite joint certificates. -/
noncomputable def siblingArmProd (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s u v w : V) : ℝ≥0∞ :=
  jointP π o t u * (jointP π b1 s u *
    (tau π b2 v * (tau π b3 w * (tau π b4 w * (tau π u v * tau π v w)))))

/-- Sum the shared joint centre and the two spine centres. -/
noncomputable def siblingArmSlot (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s : V) : ℝ≥0∞ :=
  ∑' u, ∑' v, ∑' w, siblingArmProd π o b1 b2 b3 b4 t s u v w

/-- The literal `SevenShape ... 0 1` event at every terminal labelling.  Both
attachment points are unioned inside the measure; `u,v,w` remain in the diagram. -/
def siblingArmEventK (k : Fin 15) (T : Fin 7 → V) (u v w : V) : Set (Config V) :=
  ⋃ c : V, ⋃ c' : V, {ω : Config V |
    SevenShape (openGraph ω) k 0 1 c c' u v w T}

/-- The identity-labelled (`k = 6`) sibling-arm event. -/
def siblingArmEvent (T : Fin 7 → V) (u v w : V) : Set (Config V) :=
  siblingArmEventK 6 T u v w

/-- Full non-vacuity: all physical vertices and all nine walks may collapse. -/
theorem siblingArmEvent_collapsed [Countable V] (a : V) :
    (∅ : Config V) ∈ siblingArmEvent (fun _ : Fin 7 => a) a a a := by
  refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨a, ?_⟩⟩
  refine ⟨.nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil, ?_, ?_, ?_⟩
  · simp
  · exact SimpleGraph.Walk.start_mem_support _
  · exact SimpleGraph.Walk.start_mem_support _

/-- Exchanging the two joint pairs preserves the diagram. -/
theorem siblingArmProd_swap_joints (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s u v w : V) :
    siblingArmProd π o b1 b2 b3 b4 t s u v w =
      siblingArmProd π b1 o b2 b3 b4 s t u v w := by
  simp only [siblingArmProd]
  ring

/-- Summed form of the joint-pair symmetry. -/
theorem siblingArmSlot_swap_joints (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s : V) :
    siblingArmSlot π o b1 b2 b3 b4 t s =
      siblingArmSlot π b1 o b2 b3 b4 s t := by
  simp only [siblingArmSlot, siblingArmProd_swap_joints]

/-- Swapping the two leaves of the first joint preserves the diagram. -/
theorem siblingArmSlot_swap_first_leaves (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s : V) :
    siblingArmSlot π o b1 b2 b3 b4 t s =
      siblingArmSlot π t b1 b2 b3 b4 o s := by
  simp only [siblingArmSlot, siblingArmProd]
  exact tsum_congr fun u => tsum_congr fun v => tsum_congr fun w => by
    rw [jointP_comm π o t u]

/-- Swapping the two leaves of the second joint preserves the diagram. -/
theorem siblingArmSlot_swap_second_leaves (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s : V) :
    siblingArmSlot π o b1 b2 b3 b4 t s =
      siblingArmSlot π o s b2 b3 b4 t b1 := by
  simp only [siblingArmSlot, siblingArmProd]
  exact tsum_congr fun u => tsum_congr fun v => tsum_congr fun w => by
    rw [jointP_comm π b1 s u]

/-- Swapping `b3,b4` preserves the diagram. -/
theorem siblingArmSlot_swap_outer (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s : V) :
    siblingArmSlot π o b1 b2 b3 b4 t s =
      siblingArmSlot π o b1 b2 b4 b3 t s := by
  simp only [siblingArmSlot, siblingArmProd]
  exact tsum_congr fun u => tsum_congr fun v => tsum_congr fun w => by ring

/-- Source sum order `b1,b2,b3,b4,t,s,u,v,w` to the root-on-first-joint
peel order `u,t,v,w,b2,b3,b4,b1,s`. -/
def siblingArmPerm : Equiv.Perm (Fin 9) :=
  Equiv.ofBijective ![6, 4, 7, 8, 1, 2, 3, 0, 5] (by decide)

/-- Source order `o,b1,b3,b4,t,s,u,v,w` to the root-on-`b2`
peel order `v,w,u,b3,b4,o,t,b1,s`. -/
def siblingArmChainPerm : Equiv.Perm (Fin 9) :=
  Equiv.ofBijective ![7, 8, 6, 2, 3, 0, 4, 1, 5] (by decide)

/-- Source order `o,b1,b2,b4,t,s,u,v,w` to the root-on-`b3`
peel order `w,v,u,b4,b2,o,t,b1,s`. -/
def siblingArmOuterPerm : Equiv.Perm (Fin 9) :=
  Equiv.ofBijective ![8, 7, 6, 3, 2, 0, 4, 1, 5] (by decide)

set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.siblingArmEvent_collapsed
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.siblingArmProd_swap_joints
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.siblingArmSlot_swap_joints
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.siblingArmSlot_swap_first_leaves
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.siblingArmSlot_swap_second_leaves
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.siblingArmSlot_swap_outer

end PercLib.CriticalLRP.SixPoint.MixedSixth
