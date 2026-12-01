/-
Accepted and independently rebuilt from Ultramath `smx54j170`, member `m5`.
Production review base `deb0ac22d0d6f02ea59b04ca385bde26cf2a619c`;
reviewed archived scratch sources in
`.ultramath/smx54j170/m5/FirstJointArm-packet.tar.gz`, below `overlay/`,
with unchanged production-relative paths.
-/

/-
Source-faithful labelled-tree/BK step for Hutchcroft, Critical long-range percolation I,
arXiv:2508.18807v1, Lemma I.4.16 at p = 6, k = 2.

The first split is j = 2 and the second attachment is i = 1. Reflecting the comb sends
this class to the completed i = 4 class. All new definitions are kept in this file.
-/
module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.FourthArm.Main

/-!
# The `j = 2`, `i = 1` mixed-sixth class

The seventh terminal lands on `p₁`. Under the reflection `u ↔ w`, the arm `p₁`
becomes the fourth arm, while `p₀,p₃,p₄` retain all of their edges in a permuted order.
The resulting diagram has two genuine joint factors and five singleton factors.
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

open PercLib.CriticalLRP.TreeExpansion.SixPoint
open PercLib.CriticalLRP.TreeExpansion.SevenPoint

variable {V : Type*}

/-- The two-joint/five-single diagram at first split `j = 2` and second split `i = 1`.
The new joint has centre `u` and leaves `b₁,s`; the old second pair has centre `v`.
The other landing point `c'` remains inside the finite joint certificate. -/
noncomputable def firstJointArmProd (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s v u c : V) : ℝ≥0∞ :=
  jointP π b4 b3 v * (jointP π b1 s u *
    (tau π b2 c * (tau π c v * (tau π t c * (tau π v u * tau π o u)))))

/-- Sum the two retained joint centres and the first landing point. -/
noncomputable def firstJointArmSlot (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s : V) : ℝ≥0∞ :=
  ∑' v, ∑' u, ∑' c, firstJointArmProd π o b1 b2 b3 b4 t s v u c

/-- The actual `j = 2`, `i = 1` event at every terminal labelling. Only the reflected
centre `w` and second landing point `c'` are unioned inside the measure. -/
def firstJointArmEventK (k : Fin 15) (T : Fin 7 → V) (v u c : V) : Set (Config V) :=
  ⋃ w : V, ⋃ c' : V, {ω : Config V |
    SevenShape (openGraph ω) k 2 1 c c' u v w T}

/-- The identity-labelled (`k = 6`) first-joint-arm event. -/
def firstJointArmEvent (T : Fin 7 → V) (v u c : V) : Set (Config V) :=
  firstJointArmEventK 6 T v u c

/-- Full non-vacuity, allowing all seven terminals and all nine walks to collapse. -/
theorem firstJointArmEvent_collapsed [Countable V] (a : V) :
    (∅ : Config V) ∈ firstJointArmEvent (fun _ : Fin 7 => a) a a a := by
  refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨a, ?_⟩⟩
  refine ⟨.nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil, ?_, ?_, ?_⟩
  · simp
  · exact SimpleGraph.Walk.start_mem_support _
  · exact SimpleGraph.Walk.start_mem_support _

/-- The reflected diagram is definitionally the completed fourth-arm diagram. -/
theorem firstJointArmProd_eq_fourthArm_reflect (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s v u c : V) :
    firstJointArmProd π o b1 b2 b3 b4 t s v u c =
      fourthArmProd π b4 b3 b2 o b1 t s v u c := rfl

/-- Summed form of the reflection identity. -/
theorem firstJointArmSlot_eq_fourthArm_reflect (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s : V) :
    firstJointArmSlot π o b1 b2 b3 b4 t s =
      fourthArmSlot π b4 b3 b2 o b1 t s := rfl

/-- Source terminal order to the root-on-`o` peel order
`u,s,b₁,v,b₃,b₄,c,t,b₂`. -/
def firstJointArmPerm : Equiv.Perm (Fin 9) :=
  Equiv.ofBijective ![7, 5, 0, 6, 2, 3, 8, 4, 1] (by decide)

/-- Coordinate reflection used to transport the fourth-arm root-chain evaluation.
Under `(o,b₁,b₃,b₄,t,s) ↦ (b₄,b₃,o,b₁,t,s)`, this sends the fourth-arm arguments to
the original arguments. -/
def firstJointArmReflect : Fin 6 → Fin 6 := ![3, 2, 0, 1, 4, 5]

/-- The six-coordinate reflection is bijective. -/
theorem firstJointArmReflect_bijective : Function.Bijective firstJointArmReflect := by decide

set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.firstJointArmEvent_collapsed

end PercLib.CriticalLRP.SixPoint.MixedSixth
