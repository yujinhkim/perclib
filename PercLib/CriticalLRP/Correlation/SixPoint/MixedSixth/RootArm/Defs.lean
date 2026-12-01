/-
Accepted and independently rebuilt from Ultramath `smx54j170`, member `m2`.
Production review base `deb0ac22d0d6f02ea59b04ca385bde26cf2a619c`;
reviewed scratch sources under `.ultramath/smx54j170/m2/`,
with unchanged production-relative paths.
-/

/-
Source-faithful labelled-tree/BK step for Hutchcroft, Critical long-range percolation I,
arXiv:2508.18807v1, Lemma I.4.16 at p = 6, k = 2.

The first split is j = 2 and the second attachment is i = 0, on the root arm p₀.
Definitions are kept in this file; realization and evaluation are proved separately.
-/
module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.FirstSpine.Defs

/-!
# The `j = 2`, `i = 0` mixed-sixth class

The ninth walk lands on `p₀ : o — u`.  Write `B₀ = p₀.dropUntil c'`.  The root joint
is certified by `p₀` and `Q' ++ B₀`, with centre `u` and leaves `o,s`.  The other joint
has centre `v` and leaves `b₃,b₄`, and is certified through `s₂.reverse`.  The five
residual certificates are `A₂,B₂,Q,s₁.reverse,p₁`.

At the level of evaluated diagrams this is exactly the proved first-spine diagram with
terminal roles `b₁` and `s` exchanged and with its centre `c'` renamed to `u`.  This
algebraic identification does not replace the separate `i = 0` event-realization proof.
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

/-- The two-joint/five-single diagram at first split `j = 2` and second split `i = 0`.
The second landing point `c'` and the old centre `w` occur only in the finite event
certificates, not as free variables of the diagram. -/
noncomputable def rootArmProd (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s v c u : V) : ℝ≥0∞ :=
  jointP π b3 b4 v * (jointP π o s u *
    (tau π b2 c * (tau π c v * (tau π t c * (tau π v u * tau π b1 u)))))

/-- Sum the two joint centres and the first landing point, in the same order as the
first-spine diagram used for evaluation. -/
noncomputable def rootArmSlot (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s : V) : ℝ≥0∞ :=
  ∑' v, ∑' c, ∑' u, rootArmProd π o b1 b2 b3 b4 t s v c u

/-- The actual `j = 2`, `i = 0` event at every terminal labelling.  The second landing
point `c'` and the old comb centre `w` remain unioned inside the event. -/
def rootArmEventK (k : Fin 15) (T : Fin 7 → V) (v c u : V) : Set (Config V) :=
  ⋃ w : V, ⋃ c' : V, {ω : Config V |
    SevenShape (openGraph ω) k 2 0 c c' u v w T}

/-- The identity-labelled (`k = 6`) root-arm event. -/
def rootArmEvent (T : Fin 7 → V) (v c u : V) : Set (Config V) :=
  rootArmEventK 6 T v c u

/-- Full non-vacuity: all physical vertices and all nine walks may collapse. -/
theorem rootArmEvent_collapsed [Countable V] (a : V) :
    (∅ : Config V) ∈ rootArmEvent (fun _ : Fin 7 => a) a a a := by
  refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨a, ?_⟩⟩
  refine ⟨.nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil, ?_, ?_, ?_⟩
  · simp
  · exact SimpleGraph.Walk.start_mem_support _
  · exact SimpleGraph.Walk.start_mem_support _

/-- The root-arm product is definitionally the first-spine product after exchanging
terminal roles `b₁,s` and renaming the root-joint centre. -/
theorem rootArmProd_eq_firstSpine_swap (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s v c u : V) :
    rootArmProd π o b1 b2 b3 b4 t s v c u =
      firstSpineProd π o s b2 b3 b4 t b1 v c u := rfl

/-- Exact identification of the summed diagrams; the realization geometries remain
the distinct literal `SevenShape ... i = 0` and `... i = 5` events. -/
theorem rootArmSlot_eq_firstSpine_swap (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s : V) :
    rootArmSlot π o b1 b2 b3 b4 t s =
      firstSpineSlot π o s b2 b3 b4 t b1 := rfl

set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.rootArmEvent_collapsed
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.rootArmProd_eq_firstSpine_swap
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.rootArmSlot_eq_firstSpine_swap

end PercLib.CriticalLRP.SixPoint.MixedSixth
