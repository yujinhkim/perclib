/-
Source-faithful labelled-tree/BK step for Hutchcroft, Critical long-range percolation I,
Accepted and independently rebuilt from Ultramath `smx51hdph`, member `m3`.
Production review base `4f348f826f329cf3c8df23a179d1110bcfee1680`;
reviewed scratch source `.ultramath/smx51hdph/m3/ThirdArm/Defs.lean`.
arXiv:2508.18807v1, Lemma I.4.16 at p = 6, k = 2.

The first split is j = 2 and the second attachment is i = 3.  Definitions are kept in
this file; realization and the fifteen labellings are proved separately.
-/
module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.FourthArm.Main

/-!
# The `j = 2`, `i = 3` mixed-sixth class

The seventh terminal lands on `p₃`.  Splitting `p₃ = A₃ ++ B₃` at `c'` gives the second
joint certificate `(A₃ ++ B₃) ⊔ (Q' ++ B₃)`.  Its centre is `w` and its leaves are
`b₃,s`; the five residual certificates are `A₂,B₂,Q,s₂,p₄`.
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

/-- The two-joint/five-single diagram at first split `j = 2` and second split `i = 3`.
The second joint has centre `w` and leaves `b₃,s`; the landing point `c'` occurs only
inside its finite certificates and is not a free variable of the diagram. -/
noncomputable def thirdArmProd (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s v w c : V) : ℝ≥0∞ :=
  jointP π o b1 v * (jointP π b3 s w *
    (tau π b2 c * (tau π c v * (tau π t c * (tau π v w * tau π b4 w)))))

/-- Sum the two joint centres and the first landing point. -/
noncomputable def thirdArmSlot (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s : V) : ℝ≥0∞ :=
  ∑' v, ∑' w, ∑' c, thirdArmProd π o b1 b2 b3 b4 t s v w c

/-- The actual `j = 2`, `i = 3` event at every terminal labelling.  Both the first comb
centre `u` and the second landing point `c'` remain unioned inside the event; neither is
identified with another vertex. -/
def thirdArmEventK (k : Fin 15) (T : Fin 7 → V) (v w c : V) : Set (Config V) :=
  ⋃ u : V, ⋃ c' : V, {ω : Config V |
    SevenShape (openGraph ω) k 2 3 c c' u v w T}

/-- The identity-labelled (`k = 6`) third-arm event. -/
def thirdArmEvent (T : Fin 7 → V) (v w c : V) : Set (Config V) :=
  thirdArmEventK 6 T v w c

/-- Full non-vacuity: all physical vertices and all nine walks may collapse. -/
theorem thirdArmEvent_collapsed [Countable V] (a : V) :
    (∅ : Config V) ∈ thirdArmEvent (fun _ : Fin 7 => a) a a a := by
  refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨a, ?_⟩⟩
  refine ⟨.nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil, ?_, ?_, ?_⟩
  · simp
  · exact SimpleGraph.Walk.start_mem_support _
  · exact SimpleGraph.Walk.start_mem_support _

/-- The finite reindexing exchanging the two arm coordinates `3` and `4`. -/
def thirdArmSwap34 : Fin 6 → Fin 6 := ![0, 1, 3, 2, 4, 5]

/-- The explicit arm exchange is bijective. -/
theorem thirdArmSwap34_bijective : Function.Bijective thirdArmSwap34 := by decide

/-- The third-arm product is the completed fourth-arm product with its two arm arguments
exchanged. -/
theorem thirdArmProd_eq_fourthArmProd_swap (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s v w c : V) :
    thirdArmProd π o b1 b2 b3 b4 t s v w c =
      fourthArmProd π o b1 b2 b4 b3 t s v w c := rfl

/-- The corresponding exact identification of the summed diagrams. -/
theorem thirdArmSlot_eq_fourthArmSlot_swap (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s : V) :
    thirdArmSlot π o b1 b2 b3 b4 t s =
      fourthArmSlot π o b1 b2 b4 b3 t s := rfl

set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.thirdArmEvent_collapsed

end PercLib.CriticalLRP.SixPoint.MixedSixth
