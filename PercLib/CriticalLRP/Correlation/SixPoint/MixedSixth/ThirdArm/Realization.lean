/- Exact realization and BK factorization for the j = 2, i = 3 mixed-sixth class. -/
module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.ThirdArm.Defs

/-!
The nine original walks are transported through the completed fourth-arm decomposition.
Exchanging `p₃,p₄` and their leaves preserves the joint edge-list `Nodup` condition.  The
result uses the same two genuine joint certificates and five singleton certificates; no arm
is discarded and no joint event is factorized into a product of two-point events.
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

/-- `List.Nodup` is invariant under exchanging two adjacent blocks in the middle of a
concatenation. -/
theorem thirdArm_nodup_swap_mid {α : Type*} (A a b B : List α) :
    (A ++ (a ++ (b ++ B))).Nodup → (A ++ (b ++ (a ++ B))).Nodup := by
  intro h
  have t1 : (a ++ (b ++ B)).Perm (b ++ (a ++ B)) := by
    have s1 : (a ++ (b ++ B)).Perm ((b ++ a) ++ B) := by
      rw [← List.append_assoc a b B]
      exact List.perm_append_comm.append_right B
    have s2 : ((b ++ a) ++ B).Perm (b ++ (a ++ B)) := by
      rw [List.append_assoc]
    exact s1.trans s2
  exact List.Perm.nodup_iff (t1.append_left A) |>.mp h

/-- Raw nine-walk certificate for the third-arm split.  This is the actual `i = 3`
geometry: the support hypothesis is on `p₃`, while `p₄` is residual. -/
theorem thirdArm_cert_of_walks [Countable V] {ω : Config V}
    {o b1 b2 b3 b4 t s u v w c c' : V}
    (p0 : (openGraph ω).Walk o u) (p1 : (openGraph ω).Walk b1 u)
    (p2 : (openGraph ω).Walk b2 v) (p3 : (openGraph ω).Walk b3 w)
    (p4 : (openGraph ω).Walk b4 w) (s1 : (openGraph ω).Walk u v)
    (s2 : (openGraph ω).Walk v w) (Q : (openGraph ω).Walk t c)
    (Q' : (openGraph ω).Walk s c')
    (h9 : (p0.edges ++ p1.edges ++ p2.edges ++ p3.edges ++ p4.edges ++
      s1.edges ++ s2.edges ++ Q.edges ++ Q'.edges).Nodup)
    (hc : c ∈ p2.support) (hc' : c' ∈ p3.support) :
    ω ∈ SevenGroupEvent (conn o v ∩ conn b1 v) (conn b3 w ∩ conn s w)
      (conn b2 c) (conn c v) (conn t c) (conn v w) (conn b4 w) := by
  have hswap := thirdArm_nodup_swap_mid
    (p0.edges ++ p1.edges ++ p2.edges) p3.edges p4.edges
    (s1.edges ++ s2.edges ++ Q.edges ++ Q'.edges)
  have h9swap : (p0.edges ++ p1.edges ++ p2.edges ++ p4.edges ++ p3.edges ++
      s1.edges ++ s2.edges ++ Q.edges ++ Q'.edges).Nodup := by
    simp only [List.append_assoc] at h9 hswap ⊢
    exact hswap h9
  exact fourthArm_cert_of_walks (b3 := b4) (b4 := b3)
    p0 p1 p2 p4 p3 s1 s2 Q Q' h9swap hc hc'

/-- Event realization for every one of the fifteen terminal labellings. -/
theorem thirdArmEventK_subset_cert [Countable V] (k : Fin 15) (T : Fin 7 → V)
    (v w c : V) :
    thirdArmEventK k T v w c ⊆
      SevenGroupEvent
        (conn (T (lift6 (lift5 (pat k 0)))) v ∩ conn (T (lift6 (lift5 (pat k 1)))) v)
        (conn (T (lift6 (lift5 (pat k 3)))) w ∩ conn (T 6) w)
        (conn (T (lift6 (lift5 (pat k 2)))) c) (conn c v)
        (conn (T (lift6 5)) c) (conn v w) (conn (T (lift6 (lift5 (pat k 4)))) w) := by
  intro ω hω
  simp only [thirdArmEventK, Set.mem_iUnion, Set.mem_ofPred_eq, SevenShape] at hω
  obtain ⟨u, c', p0, p1, p2, p3, p4, s1, s2, Q, Q', h9, hc, hc'⟩ := hω
  change c' ∈ p3.support at hc'
  change c ∈ p2.support at hc
  exact thirdArm_cert_of_walks p0 p1 p2 p3 p4 s1 s2 Q Q' h9 hc hc'

/-- Pointwise BK bound at any terminal labelling. -/
theorem thirdArmEventK_le_prod [Countable V] (π : Sym2 V → unitInterval)
    (k : Fin 15) (T : Fin 7 → V) (v w c : V) :
    law π (thirdArmEventK k T v w c) ≤
      thirdArmProd π
        (T (lift6 (lift5 (pat k 0)))) (T (lift6 (lift5 (pat k 1))))
        (T (lift6 (lift5 (pat k 2)))) (T (lift6 (lift5 (pat k 3))))
        (T (lift6 (lift5 (pat k 4)))) (T (lift6 5)) (T 6) v w c := by
  refine (measure_mono (thirdArmEventK_subset_cert k T v w c)).trans ?_
  simpa only [thirdArmProd, jointP, tau] using
    (sevenGroup_le π
      ((isUpperSet_conn _ _).inter (isUpperSet_conn _ _))
      ((isUpperSet_conn _ _).inter (isUpperSet_conn _ _))
      (isUpperSet_conn _ _) (isUpperSet_conn _ _) (isUpperSet_conn _ _)
      (isUpperSet_conn _ _) (isUpperSet_conn _ _))

set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.thirdArm_nodup_swap_mid
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.thirdArm_cert_of_walks
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.thirdArmEventK_subset_cert
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.thirdArmEventK_le_prod

end PercLib.CriticalLRP.SixPoint.MixedSixth
