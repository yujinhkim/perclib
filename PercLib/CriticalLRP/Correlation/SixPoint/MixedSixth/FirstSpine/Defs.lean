/-
Accepted and independently rebuilt from Ultramath `smx44ymlk`, member `m6`.
Production review base `1970065a79e6ee1752b40ff93d4b3c0c48410518`;
reviewed scratch source `.ultramath/smx44ymlk/m6/FirstSpine/Defs.lean`.

First-spine-attachment case of Hutchcroft's Lemma I.4.16 at p = 6, k = 2.
The class is j = 2, i = 5 and is distinct from the completed i = 6 and i = 7 classes.
-/
module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.SecondSpine.Defs

/-!
# The `j = 2`, `i = 5` mixed-sixth class

The seventh terminal lands on the first spine walk `s₁`. Reflecting the comb turns this
class into the proved second-spine class. The reflected certificates retain two genuine
joint events and five singleton connections.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal BigOperators
open PercLib.Percolation.Bond
open PercLib.Probability
open PercLib.CriticalLRP.TreeExpansion
open PercLib.CriticalLRP.TreeExpansion.FivePoint

namespace PercLib.CriticalLRP.SixPoint.MixedSixth

open PercLib.CriticalLRP.TreeExpansion.SixPoint
open PercLib.CriticalLRP.TreeExpansion.SevenPoint

variable {V : Type*}

/-- The two-joint/five-single diagram at first split `j = 2` and second split `i = 5`.
The second joint is centred at the new landing point `c'` on the first spine. -/
noncomputable def firstSpineProd (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s v c c' : V) : ℝ≥0∞ :=
  jointP π b3 b4 v * (jointP π o b1 c' *
    (tau π b2 c * (tau π c v * (tau π t c * (tau π v c' * tau π s c')))))

/-- Sum the first-spine landing point and the two old attachment positions. -/
noncomputable def firstSpineSlot (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s : V) : ℝ≥0∞ :=
  ∑' v, ∑' c, ∑' c', firstSpineProd π o b1 b2 b3 b4 t s v c c'

/-- The actual `j = 2`, `i = 5` shape, with arbitrary terminal labelling. -/
def firstSpineEventK (k : Fin 15) (T : Fin 7 → V) (v c c' : V) : Set (Config V) :=
  ⋃ u : V, ⋃ w : V, {ω : Config V |
    SevenShape (openGraph ω) k 2 5 c c' u v w T}

/-- The identity-labelled (`k = 6`) first-spine event. -/
def firstSpineEvent (T : Fin 7 → V) (v c c' : V) : Set (Config V) :=
  firstSpineEventK 6 T v c c'

/-- Full non-vacuity: all physical vertices and all nine walks may collapse. -/
theorem firstSpineEvent_collapsed [Countable V] (a : V) :
    (∅ : Config V) ∈ firstSpineEvent (fun _ : Fin 7 => a) a a a := by
  refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨a, ?_⟩⟩
  refine ⟨.nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil, ?_, ?_, ?_⟩
  · simp
  · exact SimpleGraph.Walk.start_mem_support _
  · exact SimpleGraph.Walk.start_mem_support _

/-- Reversing the two spine walks and exchanging the two sides of the comb preserves
edge-nodupness. This is the list-level comb reflection used below. -/
private theorem firstSpine_nodup_reflect {α : Type*} (a b c d e f g h i : List α)
    (h9 : (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h ++ i).Nodup) :
    (d ++ e ++ c ++ a ++ b ++ g.reverse ++ f.reverse ++ h ++ i).Nodup := by
  classical
  have hp : (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h ++ i).Perm
      (d ++ e ++ c ++ a ++ b ++ g.reverse ++ f.reverse ++ h ++ i) := by
    rw [List.perm_iff_count]
    intro x
    simp only [List.count_append, List.count_reverse]
    omega
  exact hp.nodup h9

/-- Raw nine-walk certificate for the first-spine split, obtained by reflecting the
proved second-spine certificate. No walk is discarded and no joint group is factorized. -/
theorem firstSpine_cert_of_walks [Countable V] {ω : Config V}
    {o b1 b2 b3 b4 t s u v w c c' : V}
    (p0 : (openGraph ω).Walk o u) (p1 : (openGraph ω).Walk b1 u)
    (p2 : (openGraph ω).Walk b2 v) (p3 : (openGraph ω).Walk b3 w)
    (p4 : (openGraph ω).Walk b4 w) (s1 : (openGraph ω).Walk u v)
    (s2 : (openGraph ω).Walk v w) (Q : (openGraph ω).Walk t c)
    (Q' : (openGraph ω).Walk s c')
    (h9 : (p0.edges ++ p1.edges ++ p2.edges ++ p3.edges ++ p4.edges ++
      s1.edges ++ s2.edges ++ Q.edges ++ Q'.edges).Nodup)
    (hc : c ∈ p2.support) (hc' : c' ∈ s1.support) :
    ω ∈ SevenGroupEvent (conn b3 v ∩ conn b4 v) (conn o c' ∩ conn b1 c')
      (conn b2 c) (conn c v) (conn t c) (conn v c') (conn s c') := by
  have h9' : (p3.edges ++ p4.edges ++ p2.edges ++ p0.edges ++ p1.edges ++
      s2.reverse.edges ++ s1.reverse.edges ++ Q.edges ++ Q'.edges).Nodup := by
    rw [SimpleGraph.Walk.edges_reverse, SimpleGraph.Walk.edges_reverse]
    exact firstSpine_nodup_reflect _ _ _ _ _ _ _ _ _ h9
  exact secondSpine_cert_of_walks p3 p4 p2 p0 p1 s2.reverse s1.reverse Q Q' h9' hc
    (by simpa [SimpleGraph.Walk.support_reverse] using hc')

/-- Event realization for every one of the fifteen terminal labellings. -/
theorem firstSpineEventK_subset_cert [Countable V] (k : Fin 15) (T : Fin 7 → V)
    (v c c' : V) :
    firstSpineEventK k T v c c' ⊆
      SevenGroupEvent
        (conn (T (lift6 (lift5 (pat k 3)))) v ∩ conn (T (lift6 (lift5 (pat k 4)))) v)
        (conn (T (lift6 (lift5 (pat k 0)))) c' ∩ conn (T (lift6 (lift5 (pat k 1)))) c')
        (conn (T (lift6 (lift5 (pat k 2)))) c) (conn c v)
        (conn (T (lift6 5)) c) (conn v c') (conn (T 6) c') := by
  intro ω hω
  simp only [firstSpineEventK, Set.mem_iUnion, Set.mem_ofPred_eq, SevenShape] at hω
  obtain ⟨u, w, p0, p1, p2, p3, p4, s1, s2, Q, Q', h9, hc, hc'⟩ := hω
  change c' ∈ s1.support at hc'
  change c ∈ p2.support at hc
  exact firstSpine_cert_of_walks p0 p1 p2 p3 p4 s1 s2 Q Q' h9 hc hc'

/-- Pointwise BK bound at any terminal labelling. -/
theorem firstSpineEventK_le_prod [Countable V] (π : Sym2 V → unitInterval)
    (k : Fin 15) (T : Fin 7 → V) (v c c' : V) :
    law π (firstSpineEventK k T v c c') ≤
      firstSpineProd π
        (T (lift6 (lift5 (pat k 0)))) (T (lift6 (lift5 (pat k 1))))
        (T (lift6 (lift5 (pat k 2)))) (T (lift6 (lift5 (pat k 3))))
        (T (lift6 (lift5 (pat k 4)))) (T (lift6 5)) (T 6) v c c' := by
  refine (measure_mono (firstSpineEventK_subset_cert k T v c c')).trans ?_
  simpa only [firstSpineProd, jointP, tau] using
    (sevenGroup_le π
      ((isUpperSet_conn _ _).inter (isUpperSet_conn _ _))
      ((isUpperSet_conn _ _).inter (isUpperSet_conn _ _))
      (isUpperSet_conn _ _) (isUpperSet_conn _ _) (isUpperSet_conn _ _)
      (isUpperSet_conn _ _) (isUpperSet_conn _ _))

/-- Source terminal order to the root-on-joint peel order
`c',b1,v,b3,b4,c,b2,t,s`. -/
def firstSpinePerm : Equiv.Perm (Fin 9) :=
  Equiv.ofBijective ![8, 0, 6, 2, 3, 7, 1, 4, 5] (by decide)

/-- Source terminal order to the root-on-residual-chain peel order
`c,v,b3,b4,c',b0,b1,t,s`. -/
def firstSpineChainPerm : Equiv.Perm (Fin 9) :=
  Equiv.ofBijective ![7, 6, 2, 3, 8, 0, 1, 4, 5] (by decide)

end PercLib.CriticalLRP.SixPoint.MixedSixth
