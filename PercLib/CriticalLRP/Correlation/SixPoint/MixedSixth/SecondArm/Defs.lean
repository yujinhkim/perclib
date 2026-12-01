/-
Accepted and independently rebuilt from Ultramath `smx52mqyn`, member `m4`.
Production review base `2aa944bc412e387592af74a505c0c93eb3896598`;
reviewed source archive `SecondArm-packet.tar.gz`, item `SecondArm/Defs.lean`.

Source-faithful labelled-tree/BK step for Hutchcroft, Critical long-range percolation I,
arXiv:2508.18807v1, Lemma I.4.16 at p = 6, k = 2.

The first split is j = 2 and the second attachment is i = 2. Both landings lie on p₂,
so the two path orders are retained separately. All new definitions are in this file.
-/
module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.ThirdArm.Main

/-!
# The `j = 2`, `i = 2` mixed-sixth class

The literal event has both `c` and `c'` on `p₂`. `secondArmForwardProd` handles the
order `b₂-c-c'-v`, while `secondArmBackwardProd` handles `b₂-c'-c-v`. Each has two
genuine joint factors and five singleton factors. The two ordered masses are not
identified with the unordered event: the final bound contains their sum explicitly.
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

/-- Diagram for the ordered same-arm split `b₂-c-c'-v`. The five singleton factors
are exactly those obtained by transporting the residual-second certificate with
`b₂ ↔ s` and the two centre variables exchanged. -/
noncomputable def secondArmForwardProd (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s v c c' : V) : ℝ≥0∞ :=
  jointP π o b1 v * (jointP π b3 b4 v *
    (tau π s c' * (tau π c' v * (tau π t c * (tau π c c' * tau π b2 c)))))

/-- Sum the shared joint centre and the two ordered landing points. -/
noncomputable def secondArmForwardSlot (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s : V) : ℝ≥0∞ :=
  ∑' v, ∑' c, ∑' c', secondArmForwardProd π o b1 b2 b3 b4 t s v c c'

/-- Diagram for the ordered same-arm split `b₂-c'-c-v`. This is the residual-second
transport whose residual arguments `(b₂,t,s)` are instantiated by `(t,s,b₂)`. -/
noncomputable def secondArmBackwardProd (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s v c c' : V) : ℝ≥0∞ :=
  jointP π o b1 v * (jointP π b3 b4 v *
    (tau π t c * (tau π c v * (tau π s c' * (tau π c' c * tau π b2 c')))))

/-- Sum the shared joint centre and the two ordered landing points. -/
noncomputable def secondArmBackwardSlot (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s : V) : ℝ≥0∞ :=
  ∑' v, ∑' c, ∑' c', secondArmBackwardProd π o b1 b2 b3 b4 t s v c c'

/-- The actual `j = 2`, `i = 2` event, without imposing an order on the two landings.
Only the old comb centres `u,w` are unioned inside the measure. -/
def secondArmEventK (k : Fin 15) (T : Fin 7 → V) (v c c' : V) : Set (Config V) :=
  ⋃ u : V, ⋃ w : V, {ω : Config V |
    SevenShape (openGraph ω) k 2 2 c c' u v w T}

/-- Source terminal order to the root-last peel order
`c',c,v,b4,b3,b1,b0,b2,t`. -/
def secondArmRootLastPerm : Equiv.Perm (Fin 9) :=
  Equiv.ofBijective ![6, 5, 7, 4, 3, 8, 2, 1, 0] (by decide)

/-- The identity-labelled (`k = 6`) same-arm event. -/
def secondArmEvent (T : Fin 7 → V) (v c c' : V) : Set (Config V) :=
  secondArmEventK 6 T v c c'

/-- Full non-vacuity, including equality of the two landing points. -/
theorem secondArmEvent_collapsed [Countable V] (a : V) :
    (∅ : Config V) ∈ secondArmEvent (fun _ : Fin 7 => a) a a a := by
  refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨a, ?_⟩⟩
  refine ⟨.nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil, ?_, ?_, ?_⟩
  · simp
  · exact SimpleGraph.Walk.start_mem_support _
  · exact SimpleGraph.Walk.start_mem_support _

/-- The forward diagram is the residual-second diagram with `b₂,s` exchanged. -/
theorem secondArmForwardProd_eq_residual_swap (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s v c c' : V) :
    secondArmForwardProd π o b1 b2 b3 b4 t s v c c' =
      residualSecondProd π o b1 s b3 b4 t b2 v c' c := rfl

/-- The backward diagram is the residual-second diagram with `(b₂,t,s)`
 instantiated by `(t,s,b₂)`. -/
theorem secondArmBackwardProd_eq_residual_swap (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s v c c' : V) :
    secondArmBackwardProd π o b1 b2 b3 b4 t s v c c' =
      residualSecondProd π o b1 t b3 b4 s b2 v c c' := rfl

set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.secondArmEvent_collapsed

end PercLib.CriticalLRP.SixPoint.MixedSixth
