/-
Literal mixed-sixth class j = 0, i = 2, transported through the two attachment
terminals.  Definitions are confined to this file.
-/
module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.RootArm.Main

/-!
# The `j = 0`, `i = 2` mixed-sixth class

The sixth terminal lands on `p₀` and the seventh on `p₂`.  Exchanging these two
terminals, and hence `Q,Q'`, gives exactly the completed `j = 2`, `i = 0`
RootArm class.  No paths are discarded and no order on distinct arms is needed.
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

/-- Interchange the sixth and seventh terminals, leaving all comb terminals fixed. -/
def swapLastTwo (T : Fin 7 → V) : Fin 7 → V :=
  ![T 0, T 1, T 2, T 3, T 4, T 6, T 5]

/-- Interchange the last two of the six non-root summation labels. -/
def swapLastFree (L : Fin 6 → V) : Fin 6 → V :=
  ![L 0, L 1, L 2, L 3, L 5, L 4]

/-- The last-two terminal interchange is involutive. -/
theorem swapLastTwo_involutive (T : Fin 7 → V) :
    swapLastTwo (swapLastTwo T) = T := by
  funext i
  fin_cases i <;> rfl

/-- The last-two free-label interchange is involutive. -/
theorem swapLastFree_involutive (L : Fin 6 → V) :
    swapLastFree (swapLastFree L) = L := by
  funext i
  fin_cases i <;> rfl

/-- The five comb terminals are untouched by `swapLastTwo`. -/
theorem swapLastTwo_pat (T : Fin 7 → V) (k : Fin 15) (n : Fin 5) :
    swapLastTwo T (lift6 (lift5 (pat k n))) = T (lift6 (lift5 (pat k n))) := by
  generalize pat k n = x
  fin_cases x <;> rfl

@[simp] theorem swapLastTwo_fifth_slot (T : Fin 7 → V) :
    swapLastTwo T (lift6 5) = T 6 := rfl

@[simp] theorem swapLastTwo_sixth_slot (T : Fin 7 → V) :
    swapLastTwo T 6 = T (lift6 5) := rfl

/-- The terminal and free-label interchanges commute with `rootVec`. -/
theorem swapLastTwo_rootVec [Zero V] (L : Fin 6 → V) :
    swapLastTwo (rootVec L) = rootVec (swapLastFree L) := by
  funext i
  fin_cases i <;> rfl

/-- The two-joint/five-single diagram for first split `j = 0` and second split
`i = 2`.  Here `c` is the retained landing point on `p₂`; the landing point on
`p₀` and the old centre `w` occur only in finite event witnesses. -/
noncomputable def secondRootArmProd (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s v c u : V) : ℝ≥0∞ :=
  jointP π b3 b4 v * (jointP π o t u *
    (tau π b2 c * (tau π c v * (tau π s c * (tau π v u * tau π b1 u)))))

/-- Sum the retained centres and the landing point on `p₂`. -/
noncomputable def secondRootArmSlot (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s : V) : ℝ≥0∞ :=
  ∑' v, ∑' c, ∑' u, secondRootArmProd π o b1 b2 b3 b4 t s v c u

/-- The literal `SevenShape ... 0 2` event at every terminal labelling. -/
def secondRootArmEventK (k : Fin 15) (T : Fin 7 → V) (v c u : V) :
    Set (Config V) :=
  ⋃ w : V, ⋃ c' : V, {ω : Config V |
    SevenShape (openGraph ω) k 0 2 c' c u v w T}

/-- The identity-labelled (`k = 6`) event. -/
def secondRootArmEvent (T : Fin 7 → V) (v c u : V) : Set (Config V) :=
  secondRootArmEventK 6 T v c u

/-- Full non-vacuity: all terminals, attachment points and walks may collapse. -/
theorem secondRootArmEvent_collapsed [Countable V] (a : V) :
    (∅ : Config V) ∈ secondRootArmEvent (fun _ : Fin 7 => a) a a a := by
  refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨a, ?_⟩⟩
  refine ⟨.nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil, ?_, ?_, ?_⟩
  · simp
  · exact SimpleGraph.Walk.start_mem_support _
  · exact SimpleGraph.Walk.start_mem_support _

/-- Exchanging the two attachment terminals identifies the diagram with RootArm. -/
theorem secondRootArmProd_eq_rootArm_swap (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s v c u : V) :
    secondRootArmProd π o b1 b2 b3 b4 t s v c u =
      rootArmProd π o b1 b2 b3 b4 s t v c u := rfl

/-- Summed form of the attachment-terminal interchange. -/
theorem secondRootArmSlot_eq_rootArm_swap (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s : V) :
    secondRootArmSlot π o b1 b2 b3 b4 t s =
      rootArmSlot π o b1 b2 b3 b4 s t := rfl

/-- Reindexing equivalence for the two exchanged non-root labels. -/
def swapLastFreeEquiv : (Fin 6 → V) ≃ (Fin 6 → V) where
  toFun := swapLastFree
  invFun := swapLastFree
  left_inv := swapLastFree_involutive
  right_inv := swapLastFree_involutive

set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.secondRootArmEvent_collapsed
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.swapLastTwo_rootVec

end PercLib.CriticalLRP.SixPoint.MixedSixth
