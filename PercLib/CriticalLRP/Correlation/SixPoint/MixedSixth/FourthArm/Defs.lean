/-
Accepted and independently rebuilt from Ultramath `smx46t47y`, member `m4`.
Production review base `9dd6fbfa87e027bb8195943fa5460c8398657e48`;
reviewed scratch source `.ultramath/smx46t47y/m4/FourthArm/Defs.lean`.

Source-faithful labelled-tree/BK step for Hutchcroft, Critical long-range percolation I,
arXiv:2508.18807v1, Lemma I.4.16 at p = 6, k = 2.

The first split is j = 2 and the second attachment is i = 4.  Definitions are kept in
this file; realization, evaluation and the fifteen labellings are proved separately.
-/
module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.ResidualSecond.Main

/-!
# The `j = 2`, `i = 4` mixed-sixth class

The seventh terminal lands on `p₄`.  If `p₄ = A₄ ++ B₄` at the landing point `c'`, the
second joint uses the two walks `A₄ ++ B₄` and `Q' ++ B₄`.  Its centre is `w`, its leaves
are `b₄,s`, and it retains two genuine joint connection events.  The five remaining
certificates are `A₂,B₂,Q,s₂,p₃`.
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

/-- The two-joint/five-single diagram at first split `j = 2` and second split `i = 4`.
The second joint has centre `w` and leaves `b₄,s`; the landing point `c'` occurs only
inside its finite certificates and is not a free variable of the diagram. -/
noncomputable def fourthArmProd (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s v w c : V) : ℝ≥0∞ :=
  jointP π o b1 v * (jointP π b4 s w *
    (tau π b2 c * (tau π c v * (tau π t c * (tau π v w * tau π b3 w)))))

/-- Sum the two joint centres and the first landing point. -/
noncomputable def fourthArmSlot (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s : V) : ℝ≥0∞ :=
  ∑' v, ∑' w, ∑' c, fourthArmProd π o b1 b2 b3 b4 t s v w c

/-- The actual `j = 2`, `i = 4` event at every terminal labelling.  Both the first comb
centre `u` and the second landing point `c'` remain unioned inside the event; neither is
silently identified with another vertex. -/
def fourthArmEventK (k : Fin 15) (T : Fin 7 → V) (v w c : V) : Set (Config V) :=
  ⋃ u : V, ⋃ c' : V, {ω : Config V |
    SevenShape (openGraph ω) k 2 4 c c' u v w T}

/-- The identity-labelled (`k = 6`) fourth-arm event. -/
def fourthArmEvent (T : Fin 7 → V) (v w c : V) : Set (Config V) :=
  fourthArmEventK 6 T v w c

/-- Full non-vacuity: all physical vertices and all nine walks may collapse. -/
theorem fourthArmEvent_collapsed [Countable V] (a : V) :
    (∅ : Config V) ∈ fourthArmEvent (fun _ : Fin 7 => a) a a a := by
  refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨a, ?_⟩⟩
  refine ⟨.nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil, ?_, ?_, ?_⟩
  · simp
  · exact SimpleGraph.Walk.start_mem_support _
  · exact SimpleGraph.Walk.start_mem_support _

/-- Source terminal order to the root-on-joint peel order
`v,b1,w,b4,s,c,b2,t,b3`. -/
def fourthArmPerm : Equiv.Perm (Fin 9) :=
  Equiv.ofBijective ![6, 0, 7, 3, 5, 8, 1, 4, 2] (by decide)

/-- Source terminal order to the root-on-residual-chain peel order
`c,v,b0,b1,w,b4,s,t,b3`. -/
def fourthArmChainPerm : Equiv.Perm (Fin 9) :=
  Equiv.ofBijective ![8, 6, 0, 1, 7, 3, 5, 4, 2] (by decide)

set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.fourthArmEvent_collapsed

end PercLib.CriticalLRP.SixPoint.MixedSixth
