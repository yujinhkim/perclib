/-
Accepted and independently rebuilt from Ultramath `smx52mqyn`, member `m4`.
Production review base `2aa944bc412e387592af74a505c0c93eb3896598`;
reviewed source archive `SecondArm-packet.tar.gz`, item `SecondArm/Realization.lean`.

-/

module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.SecondArm.Defs
public import PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.RouteGeometry.Basic

/-!
# Ordered certificates for the same-arm second attachment

If `c` precedes `c'` on `p₂`, write `p₂ = A ++ B ++ C`.  The walks
`Q' ++ C`, `Q ++ B`, and `A` are an exact residual-second input after exchanging
`b₂,s`.  Reversing the order instead uses `Q ++ C`, `A ++ B`, and `Q'` after
exchanging `b₂,t`.  These geometric identities feed the existing genuine two-joint
certificate; no desired leaf event is defined or assumed.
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

/-- Ordered decomposition of a walk at two supported points. -/
theorem secondArm_ordered_segments {G : SimpleGraph V} [DecidableEq V] {b2 v c c' : V}
    (p2 : G.Walk b2 v) (hc : c ∈ p2.support) (hc' : c' ∈ p2.support)
    (horder : c ∈ (p2.takeUntil c' hc').support) :
    ∃ (A : G.Walk b2 c) (B : G.Walk c c') (C : G.Walk c' v),
      A.edges ++ B.edges ++ C.edges = p2.edges := by
  let P := p2.takeUntil c' hc'
  let A := p2.takeUntil c hc
  let B := P.dropUntil c horder
  let C := p2.dropUntil c' hc'
  have hA : P.takeUntil c horder = A := by
    simpa only [P, A] using p2.takeUntil_takeUntil hc' horder
  have hAB : A.append B = P := by
    rw [← hA]
    exact P.take_spec horder
  have hPC : P.append C = p2 := p2.take_spec hc'
  have hABedges : A.edges ++ B.edges = P.edges := by
    rw [← SimpleGraph.Walk.edges_append, hAB]
  have hPCedges : P.edges ++ C.edges = p2.edges := by
    rw [← SimpleGraph.Walk.edges_append, hPC]
  refine ⟨A, B, C, ?_⟩
  rw [hABedges]
  exact hPCedges

private theorem secondArm_forward_nodup {α : Type*}
    (a b x y z d e f g q r : List α)
    (h : (a ++ b ++ (x ++ y ++ z) ++ d ++ e ++ f ++ g ++ q ++ r).Nodup) :
    (a ++ b ++ (r ++ z) ++ d ++ e ++ f ++ g ++ (q ++ y) ++ x).Nodup := by
  classical
  have hp : (a ++ b ++ (x ++ y ++ z) ++ d ++ e ++ f ++ g ++ q ++ r).Perm
      (a ++ b ++ (r ++ z) ++ d ++ e ++ f ++ g ++ (q ++ y) ++ x) := by
    rw [List.perm_iff_count]
    intro u
    simp only [List.count_append]
    omega
  exact hp.nodup h

private theorem secondArm_backward_nodup {α : Type*}
    (a b x y z d e f g q r : List α)
    (h : (a ++ b ++ (x ++ y ++ z) ++ d ++ e ++ f ++ g ++ q ++ r).Nodup) :
    (a ++ b ++ (q ++ z) ++ d ++ e ++ f ++ g ++ (r ++ y) ++ x).Nodup := by
  classical
  have hp : (a ++ b ++ (x ++ y ++ z) ++ d ++ e ++ f ++ g ++ q ++ r).Perm
      (a ++ b ++ (q ++ z) ++ d ++ e ++ f ++ g ++ (r ++ y) ++ x) := by
    rw [List.perm_iff_count]
    intro u
    simp only [List.count_append]
    omega
  exact hp.nodup h

/-- Forward ordered same-arm certificate, transported through the actual residual-second
finite witnesses with terminal roles `b₂,s` exchanged. -/
theorem secondArmForward_cert_of_walks [Countable V] [DecidableEq V] {ω : Config V}
    {o b1 b2 b3 b4 t s u v w c c' : V}
    (p0 : (openGraph ω).Walk o u) (p1 : (openGraph ω).Walk b1 u)
    (p2 : (openGraph ω).Walk b2 v) (p3 : (openGraph ω).Walk b3 w)
    (p4 : (openGraph ω).Walk b4 w) (s1 : (openGraph ω).Walk u v)
    (s2 : (openGraph ω).Walk v w) (Q : (openGraph ω).Walk t c)
    (Q' : (openGraph ω).Walk s c')
    (h9 : (p0.edges ++ p1.edges ++ p2.edges ++ p3.edges ++ p4.edges ++
      s1.edges ++ s2.edges ++ Q.edges ++ Q'.edges).Nodup)
    (hc : c ∈ p2.support) (hc' : c' ∈ p2.support)
    (horder : c ∈ (p2.takeUntil c' hc').support) :
    ω ∈ SevenGroupEvent (conn o v ∩ conn b1 v) (conn b3 v ∩ conn b4 v)
      (conn s c') (conn c' v) (conn t c) (conn c c') (conn b2 c) := by
  obtain ⟨A, B, C, hABC⟩ := secondArm_ordered_segments p2 hc hc' horder
  let p₂ := Q'.append C
  let q := Q.append B
  have h9' : (p0.edges ++ p1.edges ++ p₂.edges ++ p3.edges ++ p4.edges ++
      s1.edges ++ s2.edges ++ q.edges ++ A.edges).Nodup := by
    simp only [p₂, q, SimpleGraph.Walk.edges_append]
    rw [← hABC] at h9
    exact secondArm_forward_nodup _ _ _ _ _ _ _ _ _ _ _ h9
  have hcNew : c' ∈ p₂.support := by
    exact SimpleGraph.Walk.support_subset_support_append_right Q' C
      (SimpleGraph.Walk.start_mem_support C)
  have hcNew' : c ∈ q.support := by
    exact SimpleGraph.Walk.support_subset_support_append_right Q B
      (SimpleGraph.Walk.start_mem_support B)
  exact cert_of_walks (o := o) (b1 := b1) (b2 := s) (b3 := b3) (b4 := b4)
    (t := t) (s := b2) (u := u) (v := v) (w := w) (c := c') (c' := c)
    p0 p1 p₂ p3 p4 s1 s2 q A h9' hcNew hcNew'

/-- Backward ordered same-arm certificate, using the other residual-second terminal
cyclic terminal permutation `b₂,t,s`. -/
theorem secondArmBackward_cert_of_walks [Countable V] [DecidableEq V] {ω : Config V}
    {o b1 b2 b3 b4 t s u v w c c' : V}
    (p0 : (openGraph ω).Walk o u) (p1 : (openGraph ω).Walk b1 u)
    (p2 : (openGraph ω).Walk b2 v) (p3 : (openGraph ω).Walk b3 w)
    (p4 : (openGraph ω).Walk b4 w) (s1 : (openGraph ω).Walk u v)
    (s2 : (openGraph ω).Walk v w) (Q : (openGraph ω).Walk t c)
    (Q' : (openGraph ω).Walk s c')
    (h9 : (p0.edges ++ p1.edges ++ p2.edges ++ p3.edges ++ p4.edges ++
      s1.edges ++ s2.edges ++ Q.edges ++ Q'.edges).Nodup)
    (hc : c ∈ p2.support) (hc' : c' ∈ p2.support)
    (horder : c' ∈ (p2.takeUntil c hc).support) :
    ω ∈ SevenGroupEvent (conn o v ∩ conn b1 v) (conn b3 v ∩ conn b4 v)
      (conn t c) (conn c v) (conn s c') (conn c' c) (conn b2 c') := by
  obtain ⟨A, B, C, hABC⟩ := secondArm_ordered_segments p2 hc' hc horder
  let p₂ := Q.append C
  let q := Q'.append B
  have h9' : (p0.edges ++ p1.edges ++ p₂.edges ++ p3.edges ++ p4.edges ++
      s1.edges ++ s2.edges ++ q.edges ++ A.edges).Nodup := by
    simp only [p₂, q, SimpleGraph.Walk.edges_append]
    rw [← hABC] at h9
    exact secondArm_backward_nodup _ _ _ _ _ _ _ _ _ _ _ h9
  have hcNew : c ∈ p₂.support := by
    exact SimpleGraph.Walk.support_subset_support_append_right Q C
      (SimpleGraph.Walk.start_mem_support C)
  have hcNew' : c' ∈ q.support := by
    exact SimpleGraph.Walk.support_subset_support_append_right Q' B
      (SimpleGraph.Walk.start_mem_support B)
  exact cert_of_walks (o := o) (b1 := b1) (b2 := t) (b3 := b3) (b4 := b4)
    (t := s) (s := b2) (u := u) (v := v) (w := w) (c := c) (c' := c')
    p0 p1 p₂ p3 p4 s1 s2 q A h9' hcNew hcNew'

/-- The literal unordered `i = 2` event is contained in the union of the two ordered
certificates.  The union is kept explicit; no order is silently identified. -/
theorem secondArmEventK_subset_cert_union [Countable V] (k : Fin 15) (T : Fin 7 → V)
    (v c c' : V) :
    secondArmEventK k T v c c' ⊆
      SevenGroupEvent
        (conn (T (lift6 (lift5 (pat k 0)))) v ∩ conn (T (lift6 (lift5 (pat k 1)))) v)
        (conn (T (lift6 (lift5 (pat k 3)))) v ∩ conn (T (lift6 (lift5 (pat k 4)))) v)
        (conn (T 6) c') (conn c' v) (conn (T (lift6 5)) c)
        (conn c c') (conn (T (lift6 (lift5 (pat k 2)))) c) ∪
      SevenGroupEvent
        (conn (T (lift6 (lift5 (pat k 0)))) v ∩ conn (T (lift6 (lift5 (pat k 1)))) v)
        (conn (T (lift6 (lift5 (pat k 3)))) v ∩ conn (T (lift6 (lift5 (pat k 4)))) v)
        (conn (T (lift6 5)) c) (conn c v)
        (conn (T 6) c') (conn c' c) (conn (T (lift6 (lift5 (pat k 2)))) c') := by
  classical
  intro ω hω
  simp only [secondArmEventK, Set.mem_iUnion, Set.mem_ofPred_eq, SevenShape] at hω
  obtain ⟨u, w, p0, p1, p2, p3, p4, s1, s2, Q, Q', h9, hc, hc'⟩ := hω
  change c' ∈ p2.support at hc'
  change c ∈ p2.support at hc
  rcases PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.mem_takeUntil_or_mem_takeUntil_rev
      p2 hc hc' with hforward | hbackward
  · exact Or.inl (secondArmForward_cert_of_walks p0 p1 p2 p3 p4 s1 s2 Q Q'
      h9 hc hc' hforward)
  · exact Or.inr (secondArmBackward_cert_of_walks p0 p1 p2 p3 p4 s1 s2 Q Q'
      h9 hc hc' hbackward)

/-- Probability of the literal same-arm class is bounded by the sum of its two ordered
two-joint/five-single diagrams. -/
theorem secondArmEventK_le_add_prod [Countable V] (π : Sym2 V → unitInterval)
    (k : Fin 15) (T : Fin 7 → V) (v c c' : V) :
    law π (secondArmEventK k T v c c') ≤
      secondArmForwardProd π
        (T (lift6 (lift5 (pat k 0)))) (T (lift6 (lift5 (pat k 1))))
        (T (lift6 (lift5 (pat k 2)))) (T (lift6 (lift5 (pat k 3))))
        (T (lift6 (lift5 (pat k 4)))) (T (lift6 5)) (T 6) v c c' +
      secondArmBackwardProd π
        (T (lift6 (lift5 (pat k 0)))) (T (lift6 (lift5 (pat k 1))))
        (T (lift6 (lift5 (pat k 2)))) (T (lift6 (lift5 (pat k 3))))
        (T (lift6 (lift5 (pat k 4)))) (T (lift6 5)) (T 6) v c c' := by
  let F : Set (Config V) := SevenGroupEvent
    (conn (T (lift6 (lift5 (pat k 0)))) v ∩ conn (T (lift6 (lift5 (pat k 1)))) v)
    (conn (T (lift6 (lift5 (pat k 3)))) v ∩ conn (T (lift6 (lift5 (pat k 4)))) v)
    (conn (T 6) c') (conn c' v) (conn (T (lift6 5)) c)
    (conn c c') (conn (T (lift6 (lift5 (pat k 2)))) c)
  let B : Set (Config V) := SevenGroupEvent
    (conn (T (lift6 (lift5 (pat k 0)))) v ∩ conn (T (lift6 (lift5 (pat k 1)))) v)
    (conn (T (lift6 (lift5 (pat k 3)))) v ∩ conn (T (lift6 (lift5 (pat k 4)))) v)
    (conn (T (lift6 5)) c) (conn c v)
    (conn (T 6) c') (conn c' c) (conn (T (lift6 (lift5 (pat k 2)))) c')
  calc
    law π (secondArmEventK k T v c c') ≤ law π (F ∪ B) :=
      measure_mono (secondArmEventK_subset_cert_union k T v c c')
    _ ≤ law π F + law π B := measure_union_le F B
    _ ≤ _ := add_le_add
      (by
        dsimp only [F]
        simpa only [secondArmForwardProd, jointP, tau] using
          (sevenGroup_le π
            ((isUpperSet_conn _ _).inter (isUpperSet_conn _ _))
            ((isUpperSet_conn _ _).inter (isUpperSet_conn _ _))
            (isUpperSet_conn _ _) (isUpperSet_conn _ _) (isUpperSet_conn _ _)
            (isUpperSet_conn _ _) (isUpperSet_conn _ _)))
      (by
        dsimp only [B]
        simpa only [secondArmBackwardProd, jointP, tau] using
          (sevenGroup_le π
            ((isUpperSet_conn _ _).inter (isUpperSet_conn _ _))
            ((isUpperSet_conn _ _).inter (isUpperSet_conn _ _))
            (isUpperSet_conn _ _) (isUpperSet_conn _ _) (isUpperSet_conn _ _)
            (isUpperSet_conn _ _) (isUpperSet_conn _ _)))

set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.secondArmForward_cert_of_walks
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.secondArmEventK_le_add_prod

end PercLib.CriticalLRP.SixPoint.MixedSixth
