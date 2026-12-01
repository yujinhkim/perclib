/-
New work in Ultramath `smx57g043`, member `m1`.
Source: Hutchcroft, Critical long-range percolation I, arXiv:2508.18807v1,
Lemma I.4.16 at p = 6, k = 2. Production review base:
aede80a19b766338aed92a30e2ae13c91edf967c.
-/

module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.FourthArm.Main

/-!
# The `j = 0`, `i = 4` mixed-sixth class

Provenance: new proof in `smx57g043/m1`, checked against production `SevenShape`
and `.scratch/source/paper-tex.txt`, Lemma I.4.16 (lines 1228--1246).

The first landing is on `p0 : o — u` and the second on `p4 : b4 — w`.
Each split arm is retained inside a genuine joint certificate. The five
residual certificates are `p2,p3,p1,s1,s2`. This is one literal class,
not the full mixed-sixth moment or a collapsed two-hub cover.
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
second attachment `i = 4`. The landing points occur only in the event
certificates; the three comb centres are the free diagram vertices. -/
noncomputable def outerArmProd (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s u v w : V) : ℝ≥0∞ :=
  jointP π o t u * (jointP π b4 s w *
    (tau π b2 v * (tau π b3 w * (tau π b1 u * (tau π u v * tau π v w)))))

/-- Sum the three comb centres occurring in the exact diagram. -/
noncomputable def outerArmSlot (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s : V) : ℝ≥0∞ :=
  ∑' u, ∑' v, ∑' w, outerArmProd π o b1 b2 b3 b4 t s u v w

/-- The literal `SevenShape ... 0 4` event at every terminal labelling. -/
def outerArmEventK (k : Fin 15) (T : Fin 7 → V) (u v w : V) : Set (Config V) :=
  ⋃ c : V, ⋃ c' : V, {ω : Config V |
    SevenShape (openGraph ω) k 0 4 c c' u v w T}

/-- The identity-labelled (`k = 6`) outer-arm event. -/
def outerArmEvent (T : Fin 7 → V) (u v w : V) : Set (Config V) :=
  outerArmEventK 6 T u v w

/-- Full non-vacuity: all physical vertices and all nine walks may collapse. -/
theorem outerArmEvent_collapsed [Countable V] (a : V) :
    (∅ : Config V) ∈ outerArmEvent (fun _ : Fin 7 => a) a a a := by
  refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨a, ?_⟩⟩
  refine ⟨.nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil, ?_, ?_, ?_⟩
  · simp
  · exact SimpleGraph.Walk.start_mem_support _
  · exact SimpleGraph.Walk.start_mem_support _

/-- Source order `b1,b2,b3,b4,t,s,u,v,w` to the root-`o` peel order
`u,t,v,b2,w,b4,s,b1,b3`. -/
def outerArmPerm : Equiv.Perm (Fin 9) :=
  Equiv.ofBijective ![6, 4, 7, 1, 8, 3, 5, 0, 2] (by decide)

/-- Source order `o,b1,b3,b4,t,s,u,v,w` to the root-`b2` peel order
`v,u,o,t,w,b4,s,b1,b3`. -/
def outerArmChainPerm : Equiv.Perm (Fin 9) :=
  Equiv.ofBijective ![7, 6, 0, 4, 8, 3, 5, 1, 2] (by decide)

set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.outerArmEvent_collapsed

end PercLib.CriticalLRP.SixPoint.MixedSixth
