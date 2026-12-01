/-
Accepted and independently rebuilt from Ultramath `smx54j170`, member `m5`.
Production review base `deb0ac22d0d6f02ea59b04ca385bde26cf2a619c`;
reviewed archived scratch sources in
`.ultramath/smx54j170/m5/FirstJointArm-packet.tar.gz`, below `overlay/`,
with unchanged production-relative paths.
-/

/- Exact realization and BK factorization for the j = 2, i = 1 mixed-sixth class. -/
module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.FirstJointArm.Defs

/-!
# Comb-reflected seven-group certificate

All nine original walks occur in the reflected fourth-arm certificate. The two support
hypotheses are the literal `c ∈ p₂.support` and `c' ∈ p₁.support`; no arm is discarded
and no joint event is split into independent two-point events.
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

/-- Reversing the two spines and exchanging the two sides of the comb preserves joint
edge-nodupness. Every original edge occurs exactly once in the right-hand list. -/
theorem firstJointArm_nodup_reflect {α : Type*} (a b c d e f g h i : List α)
    (h9 : (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h ++ i).Nodup) :
    (e ++ d ++ c ++ a ++ b ++ g.reverse ++ f.reverse ++ h ++ i).Nodup := by
  classical
  have hp : (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h ++ i).Perm
      (e ++ d ++ c ++ a ++ b ++ g.reverse ++ f.reverse ++ h ++ i) := by
    rw [List.perm_iff_count]
    intro x
    simp only [List.count_append, List.count_reverse]
    omega
  exact hp.nodup h9

/-- Raw nine-walk certificate for the literal first-joint-arm split. The fourth-arm
certificate is instantiated by `(p₀,p₁,p₂,p₃,p₄,s₁,s₂) ↦
(p₄,p₃,p₂,p₀,p₁,s₂.reverse,s₁.reverse)`. -/
theorem firstJointArm_cert_of_walks [Countable V] {ω : Config V}
    {o b1 b2 b3 b4 t s u v w c c' : V}
    (p0 : (openGraph ω).Walk o u) (p1 : (openGraph ω).Walk b1 u)
    (p2 : (openGraph ω).Walk b2 v) (p3 : (openGraph ω).Walk b3 w)
    (p4 : (openGraph ω).Walk b4 w) (s1 : (openGraph ω).Walk u v)
    (s2 : (openGraph ω).Walk v w) (Q : (openGraph ω).Walk t c)
    (Q' : (openGraph ω).Walk s c')
    (h9 : (p0.edges ++ p1.edges ++ p2.edges ++ p3.edges ++ p4.edges ++
      s1.edges ++ s2.edges ++ Q.edges ++ Q'.edges).Nodup)
    (hc : c ∈ p2.support) (hc' : c' ∈ p1.support) :
    ω ∈ SevenGroupEvent (conn b4 v ∩ conn b3 v) (conn b1 u ∩ conn s u)
      (conn b2 c) (conn c v) (conn t c) (conn v u) (conn o u) := by
  have h9' : (p4.edges ++ p3.edges ++ p2.edges ++ p0.edges ++ p1.edges ++
      s2.reverse.edges ++ s1.reverse.edges ++ Q.edges ++ Q'.edges).Nodup := by
    rw [SimpleGraph.Walk.edges_reverse, SimpleGraph.Walk.edges_reverse]
    exact firstJointArm_nodup_reflect _ _ _ _ _ _ _ _ _ h9
  exact fourthArm_cert_of_walks p4 p3 p2 p0 p1 s2.reverse s1.reverse Q Q' h9' hc hc'

/-- Event realization for every one of the fifteen terminal labellings. -/
theorem firstJointArmEventK_subset_cert [Countable V] (k : Fin 15) (T : Fin 7 → V)
    (v u c : V) :
    firstJointArmEventK k T v u c ⊆
      SevenGroupEvent
        (conn (T (lift6 (lift5 (pat k 4)))) v ∩ conn (T (lift6 (lift5 (pat k 3)))) v)
        (conn (T (lift6 (lift5 (pat k 1)))) u ∩ conn (T 6) u)
        (conn (T (lift6 (lift5 (pat k 2)))) c) (conn c v)
        (conn (T (lift6 5)) c) (conn v u) (conn (T (lift6 (lift5 (pat k 0)))) u) := by
  intro ω hω
  simp only [firstJointArmEventK, Set.mem_iUnion, Set.mem_ofPred_eq, SevenShape] at hω
  obtain ⟨w, c', p0, p1, p2, p3, p4, s1, s2, Q, Q', h9, hc, hc'⟩ := hω
  change c' ∈ p1.support at hc'
  change c ∈ p2.support at hc
  exact firstJointArm_cert_of_walks p0 p1 p2 p3 p4 s1 s2 Q Q' h9 hc hc'

/-- Pointwise BK bound at any terminal labelling. -/
theorem firstJointArmEventK_le_prod [Countable V] (π : Sym2 V → unitInterval)
    (k : Fin 15) (T : Fin 7 → V) (v u c : V) :
    law π (firstJointArmEventK k T v u c) ≤
      firstJointArmProd π
        (T (lift6 (lift5 (pat k 0)))) (T (lift6 (lift5 (pat k 1))))
        (T (lift6 (lift5 (pat k 2)))) (T (lift6 (lift5 (pat k 3))))
        (T (lift6 (lift5 (pat k 4)))) (T (lift6 5)) (T 6) v u c := by
  refine (measure_mono (firstJointArmEventK_subset_cert k T v u c)).trans ?_
  simpa only [firstJointArmProd, jointP, tau] using
    (sevenGroup_le π
      ((isUpperSet_conn _ _).inter (isUpperSet_conn _ _))
      ((isUpperSet_conn _ _).inter (isUpperSet_conn _ _))
      (isUpperSet_conn _ _) (isUpperSet_conn _ _) (isUpperSet_conn _ _)
      (isUpperSet_conn _ _) (isUpperSet_conn _ _))

set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.firstJointArm_nodup_reflect
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.firstJointArm_cert_of_walks
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.firstJointArmEventK_subset_cert
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.firstJointArmEventK_le_prod

end PercLib.CriticalLRP.SixPoint.MixedSixth
