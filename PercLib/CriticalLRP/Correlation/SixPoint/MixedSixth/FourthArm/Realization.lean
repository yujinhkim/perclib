/- Exact realization and BK factorization for the j = 2, i = 4 mixed-sixth class. -/
module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.FourthArm.Defs

/-!
The nine original walks become eleven walk segments, assembled into two genuine joint
certificates and five singleton certificates.  No arm is discarded and no joint event is
factorized into a product of two-point events.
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

private theorem fourthArm_listDisjoint_subset_right {α : Type*} {a b c : List α}
    (h : a.Disjoint b) (hcb : c ⊆ b) : a.Disjoint c := by
  intro x hxa hxc
  exact h hxa (hcb hxc)

private theorem fourthArm_listDisjoint_subset_left {α : Type*} {a b c : List α}
    (h : a.Disjoint b) (hca : c ⊆ a) : c.Disjoint b := by
  intro x hxc hxb
  exact h (hca hxc) hxb

private theorem fourthArm_listDisjoint_subset {α : Type*} {a b c d : List α}
    (h : a.Disjoint b) (hca : c ⊆ a) (hdb : d ⊆ b) : c.Disjoint d :=
  fourthArm_listDisjoint_subset_left (fourthArm_listDisjoint_subset_right h hdb) hca

set_option maxHeartbeats 800000 in
-- The nine dependent walk types and their disjointness proof need extra elaboration.
/-- Raw nine-walk certificate for the fourth-arm split. -/
theorem fourthArm_cert_of_walks [Countable V] {ω : Config V}
    {o b1 b2 b3 b4 t s u v w c c' : V}
    (p0 : (openGraph ω).Walk o u) (p1 : (openGraph ω).Walk b1 u)
    (p2 : (openGraph ω).Walk b2 v) (p3 : (openGraph ω).Walk b3 w)
    (p4 : (openGraph ω).Walk b4 w) (s1 : (openGraph ω).Walk u v)
    (s2 : (openGraph ω).Walk v w) (Q : (openGraph ω).Walk t c)
    (Q' : (openGraph ω).Walk s c')
    (h9 : (p0.edges ++ p1.edges ++ p2.edges ++ p3.edges ++ p4.edges ++
      s1.edges ++ s2.edges ++ Q.edges ++ Q'.edges).Nodup)
    (hc : c ∈ p2.support) (hc' : c' ∈ p4.support) :
    ω ∈ SevenGroupEvent (conn o v ∩ conn b1 v) (conn b4 w ∩ conn s w)
      (conn b2 c) (conn c v) (conn t c) (conn v w) (conn b3 w) := by
  classical
  let F : Fin 9 → List (Sym2 V) :=
    ![p0.edges, p1.edges, p2.edges, p3.edges, p4.edges, s1.edges, s2.edges, Q.edges, Q'.edges]
  have hFlist : List.ofFn F =
      [p0.edges, p1.edges, p2.edges, p3.edges, p4.edges, s1.edges, s2.edges,
        Q.edges, Q'.edges] := by
    simp [F, List.ofFn_succ]
  have hflat : (List.ofFn F).flatten.Nodup := by
    rw [hFlist]
    simpa [List.flatten, List.append_assoc] using h9
  have hF : ∀ ⦃i j : Fin 9⦄, i < j → (F i).Disjoint (F j) :=
    List.pairwise_ofFn.mp (List.nodup_flatten.mp hflat).2
  have hOrig9 : ∀ i k : Fin 9, i ≠ k → (F i).Disjoint (F k) := by
    intro i k hik
    rcases lt_or_gt_of_ne hik with hlt | hgt
    · exact hF hlt
    · exact (hF hgt).symm
  let A := p2.takeUntil c hc
  let B := p2.dropUntil c hc
  let C := p4.takeUntil c' hc'
  let D := p4.dropUntil c' hc'
  have hAsub : A.edges ⊆ p2.edges :=
    fun _ he => SimpleGraph.Walk.edges_takeUntil_subset_edges p2 hc he
  have hBsub : B.edges ⊆ p2.edges :=
    fun _ he => SimpleGraph.Walk.edges_dropUntil_subset_edges p2 hc he
  have hCsub : C.edges ⊆ p4.edges :=
    fun _ he => SimpleGraph.Walk.edges_takeUntil_subset_edges p4 hc' he
  have hDsub : D.edges ⊆ p4.edges :=
    fun _ he => SimpleGraph.Walk.edges_dropUntil_subset_edges p4 hc' he
  have hP2n : p2.edges.Nodup := (List.nodup_flatten.mp hflat).1 p2.edges (by simp [F])
  have hP4n : p4.edges.Nodup := (List.nodup_flatten.mp hflat).1 p4.edges (by simp [F])
  have hAB : A.edges.Disjoint B.edges := by
    exact (show p2.IsTrail from ⟨hP2n⟩).disjoint_edges_takeUntil_dropUntil hc
  have hCD : C.edges.Disjoint D.edges := by
    exact (show p4.IsTrail from ⟨hP4n⟩).disjoint_edges_takeUntil_dropUntil hc'
  have h04 : p0.edges.Disjoint p4.edges := hOrig9 0 4 (by decide)
  have h14 : p1.edges.Disjoint p4.edges := hOrig9 1 4 (by decide)
  have h54 : s1.edges.Disjoint p4.edges := hOrig9 5 4 (by decide)
  have h08 : p0.edges.Disjoint Q'.edges := hOrig9 0 8 (by decide)
  have h18 : p1.edges.Disjoint Q'.edges := hOrig9 1 8 (by decide)
  have h58 : s1.edges.Disjoint Q'.edges := hOrig9 5 8 (by decide)
  have g00 : Disjoint (walkEdges (p0.append s1)) (walkEdges (C.append D)) :=
    FivePoint.disjoint_append_append p0 s1 C D
      (fourthArm_listDisjoint_subset_right h04 hCsub)
      (fourthArm_listDisjoint_subset_right h04 hDsub)
      (fourthArm_listDisjoint_subset_right h54 hCsub)
      (fourthArm_listDisjoint_subset_right h54 hDsub)
  have g01 : Disjoint (walkEdges (p0.append s1)) (walkEdges (Q'.append D)) :=
    FivePoint.disjoint_append_append p0 s1 Q' D h08
      (fourthArm_listDisjoint_subset_right h04 hDsub) h58
      (fourthArm_listDisjoint_subset_right h54 hDsub)
  have g10 : Disjoint (walkEdges (p1.append s1)) (walkEdges (C.append D)) :=
    FivePoint.disjoint_append_append p1 s1 C D
      (fourthArm_listDisjoint_subset_right h14 hCsub)
      (fourthArm_listDisjoint_subset_right h14 hDsub)
      (fourthArm_listDisjoint_subset_right h54 hCsub)
      (fourthArm_listDisjoint_subset_right h54 hDsub)
  have g11 : Disjoint (walkEdges (p1.append s1)) (walkEdges (Q'.append D)) :=
    FivePoint.disjoint_append_append p1 s1 Q' D h18
      (fourthArm_listDisjoint_subset_right h14 hDsub) h58
      (fourthArm_listDisjoint_subset_right h54 hDsub)
  have hW01 : Disjoint (walkEdges (p0.append s1) ∪ walkEdges (p1.append s1))
      (walkEdges (C.append D) ∪ walkEdges (Q'.append D)) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨g00, g01⟩,
      disjoint_union_right.mpr ⟨g10, g11⟩⟩
  have h02 : p0.edges.Disjoint p2.edges := hOrig9 0 2 (by decide)
  have h12 : p1.edges.Disjoint p2.edges := hOrig9 1 2 (by decide)
  have h52 : s1.edges.Disjoint p2.edges := hOrig9 5 2 (by decide)
  have h0A : Disjoint (walkEdges (p0.append s1)) (walkEdges A) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges p0 A (fourthArm_listDisjoint_subset_right h02 hAsub),
       disjoint_walkEdges s1 A (fourthArm_listDisjoint_subset_right h52 hAsub)⟩
  have h1A : Disjoint (walkEdges (p1.append s1)) (walkEdges A) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges p1 A (fourthArm_listDisjoint_subset_right h12 hAsub),
       disjoint_walkEdges s1 A (fourthArm_listDisjoint_subset_right h52 hAsub)⟩
  have h0B : Disjoint (walkEdges (p0.append s1)) (walkEdges B) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges p0 B (fourthArm_listDisjoint_subset_right h02 hBsub),
       disjoint_walkEdges s1 B (fourthArm_listDisjoint_subset_right h52 hBsub)⟩
  have h1B : Disjoint (walkEdges (p1.append s1)) (walkEdges B) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges p1 B (fourthArm_listDisjoint_subset_right h12 hBsub),
       disjoint_walkEdges s1 B (fourthArm_listDisjoint_subset_right h52 hBsub)⟩
  have h07 : p0.edges.Disjoint Q.edges := hOrig9 0 7 (by decide)
  have h17 : p1.edges.Disjoint Q.edges := hOrig9 1 7 (by decide)
  have h57 : s1.edges.Disjoint Q.edges := hOrig9 5 7 (by decide)
  have h0Q : Disjoint (walkEdges (p0.append s1)) (walkEdges Q) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr ⟨disjoint_walkEdges p0 Q h07, disjoint_walkEdges s1 Q h57⟩
  have h1Q : Disjoint (walkEdges (p1.append s1)) (walkEdges Q) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr ⟨disjoint_walkEdges p1 Q h17, disjoint_walkEdges s1 Q h57⟩
  have h06 : p0.edges.Disjoint s2.edges := hOrig9 0 6 (by decide)
  have h16 : p1.edges.Disjoint s2.edges := hOrig9 1 6 (by decide)
  have h56 : s1.edges.Disjoint s2.edges := hOrig9 5 6 (by decide)
  have h0s2 : Disjoint (walkEdges (p0.append s1)) (walkEdges s2) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr ⟨disjoint_walkEdges p0 s2 h06, disjoint_walkEdges s1 s2 h56⟩
  have h1s2 : Disjoint (walkEdges (p1.append s1)) (walkEdges s2) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr ⟨disjoint_walkEdges p1 s2 h16, disjoint_walkEdges s1 s2 h56⟩
  have h03 : p0.edges.Disjoint p3.edges := hOrig9 0 3 (by decide)
  have h13 : p1.edges.Disjoint p3.edges := hOrig9 1 3 (by decide)
  have h53 : s1.edges.Disjoint p3.edges := hOrig9 5 3 (by decide)
  have h0p3 : Disjoint (walkEdges (p0.append s1)) (walkEdges p3) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr ⟨disjoint_walkEdges p0 p3 h03, disjoint_walkEdges s1 p3 h53⟩
  have h1p3 : Disjoint (walkEdges (p1.append s1)) (walkEdges p3) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr ⟨disjoint_walkEdges p1 p3 h13, disjoint_walkEdges s1 p3 h53⟩
  have h42 : p4.edges.Disjoint p2.edges := hOrig9 4 2 (by decide)
  have h82 : Q'.edges.Disjoint p2.edges := hOrig9 8 2 (by decide)
  have hCA : C.edges.Disjoint A.edges := fourthArm_listDisjoint_subset h42 hCsub hAsub
  have hDA : D.edges.Disjoint A.edges := fourthArm_listDisjoint_subset h42 hDsub hAsub
  have hCB : C.edges.Disjoint B.edges := fourthArm_listDisjoint_subset h42 hCsub hBsub
  have hDB : D.edges.Disjoint B.edges := fourthArm_listDisjoint_subset h42 hDsub hBsub
  have hCQA : Disjoint (walkEdges (C.append D)) (walkEdges A) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr ⟨disjoint_walkEdges C A hCA, disjoint_walkEdges D A hDA⟩
  have hQDA : Disjoint (walkEdges (Q'.append D)) (walkEdges A) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges Q' A (fourthArm_listDisjoint_subset_right h82 hAsub),
       disjoint_walkEdges D A hDA⟩
  have hCQB : Disjoint (walkEdges (C.append D)) (walkEdges B) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr ⟨disjoint_walkEdges C B hCB, disjoint_walkEdges D B hDB⟩
  have hQDB : Disjoint (walkEdges (Q'.append D)) (walkEdges B) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges Q' B (fourthArm_listDisjoint_subset_right h82 hBsub),
       disjoint_walkEdges D B hDB⟩
  have h47 : p4.edges.Disjoint Q.edges := hOrig9 4 7 (by decide)
  have h87 : Q'.edges.Disjoint Q.edges := hOrig9 8 7 (by decide)
  have hCQ : Disjoint (walkEdges (C.append D)) (walkEdges Q) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges C Q (fourthArm_listDisjoint_subset_left h47 hCsub),
       disjoint_walkEdges D Q (fourthArm_listDisjoint_subset_left h47 hDsub)⟩
  have hQDQ : Disjoint (walkEdges (Q'.append D)) (walkEdges Q) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges Q' Q h87,
       disjoint_walkEdges D Q (fourthArm_listDisjoint_subset_left h47 hDsub)⟩
  have h46 : p4.edges.Disjoint s2.edges := hOrig9 4 6 (by decide)
  have h86 : Q'.edges.Disjoint s2.edges := hOrig9 8 6 (by decide)
  have hCs2 : Disjoint (walkEdges (C.append D)) (walkEdges s2) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges C s2 (fourthArm_listDisjoint_subset_left h46 hCsub),
       disjoint_walkEdges D s2 (fourthArm_listDisjoint_subset_left h46 hDsub)⟩
  have hQDs2 : Disjoint (walkEdges (Q'.append D)) (walkEdges s2) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges Q' s2 h86,
       disjoint_walkEdges D s2 (fourthArm_listDisjoint_subset_left h46 hDsub)⟩
  have h43 : p4.edges.Disjoint p3.edges := hOrig9 4 3 (by decide)
  have h83 : Q'.edges.Disjoint p3.edges := hOrig9 8 3 (by decide)
  have hCp3 : Disjoint (walkEdges (C.append D)) (walkEdges p3) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges C p3 (fourthArm_listDisjoint_subset_left h43 hCsub),
       disjoint_walkEdges D p3 (fourthArm_listDisjoint_subset_left h43 hDsub)⟩
  have hQDp3 : Disjoint (walkEdges (Q'.append D)) (walkEdges p3) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges Q' p3 h83,
       disjoint_walkEdges D p3 (fourthArm_listDisjoint_subset_left h43 hDsub)⟩
  have hAQ : Disjoint (walkEdges A) (walkEdges Q) :=
    disjoint_walkEdges A Q (fourthArm_listDisjoint_subset_left (hOrig9 2 7 (by decide)) hAsub)
  have hBQ : Disjoint (walkEdges B) (walkEdges Q) :=
    disjoint_walkEdges B Q (fourthArm_listDisjoint_subset_left (hOrig9 2 7 (by decide)) hBsub)
  have hAs2 : Disjoint (walkEdges A) (walkEdges s2) :=
    disjoint_walkEdges A s2 (fourthArm_listDisjoint_subset_left (hOrig9 2 6 (by decide)) hAsub)
  have hBs2 : Disjoint (walkEdges B) (walkEdges s2) :=
    disjoint_walkEdges B s2 (fourthArm_listDisjoint_subset_left (hOrig9 2 6 (by decide)) hBsub)
  have hAp3 : Disjoint (walkEdges A) (walkEdges p3) :=
    disjoint_walkEdges A p3 (fourthArm_listDisjoint_subset_left (hOrig9 2 3 (by decide)) hAsub)
  have hBp3 : Disjoint (walkEdges B) (walkEdges p3) :=
    disjoint_walkEdges B p3 (fourthArm_listDisjoint_subset_left (hOrig9 2 3 (by decide)) hBsub)
  refine ⟨walkEdges (p0.append s1) ∪ walkEdges (p1.append s1),
    walkEdges (C.append D) ∪ walkEdges (Q'.append D),
    walkEdges A, walkEdges B, walkEdges Q, walkEdges s2, walkEdges p3,
    (walkEdges_finite (p0.append s1)).union (walkEdges_finite (p1.append s1)),
    (walkEdges_finite (C.append D)).union (walkEdges_finite (Q'.append D)),
    walkEdges_finite A, walkEdges_finite B, walkEdges_finite Q,
    walkEdges_finite s2, walkEdges_finite p3,
    union_subset (walkEdges_subset (p0.append s1)) (walkEdges_subset (p1.append s1)),
    union_subset (walkEdges_subset (C.append D)) (walkEdges_subset (Q'.append D)),
    walkEdges_subset A, walkEdges_subset B, walkEdges_subset Q,
    walkEdges_subset s2, walkEdges_subset p3,
    ⟨conn_mono subset_union_left (mem_conn_walkEdges (p0.append s1)),
      conn_mono subset_union_right (mem_conn_walkEdges (p1.append s1))⟩,
    ⟨conn_mono subset_union_left (mem_conn_walkEdges (C.append D)),
      conn_mono subset_union_right (mem_conn_walkEdges (Q'.append D))⟩,
    mem_conn_walkEdges A, mem_conn_walkEdges B, mem_conn_walkEdges Q,
    mem_conn_walkEdges s2, mem_conn_walkEdges p3,
    hW01, disjoint_union_left.mpr ⟨h0A, h1A⟩, disjoint_union_left.mpr ⟨h0B, h1B⟩,
    disjoint_union_left.mpr ⟨h0Q, h1Q⟩, disjoint_union_left.mpr ⟨h0s2, h1s2⟩,
    disjoint_union_left.mpr ⟨h0p3, h1p3⟩,
    disjoint_union_left.mpr ⟨hCQA, hQDA⟩, disjoint_union_left.mpr ⟨hCQB, hQDB⟩,
    disjoint_union_left.mpr ⟨hCQ, hQDQ⟩, disjoint_union_left.mpr ⟨hCs2, hQDs2⟩,
    disjoint_union_left.mpr ⟨hCp3, hQDp3⟩,
    disjoint_walkEdges A B hAB, hAQ, hAs2, hAp3, hBQ, hBs2, hBp3,
    disjoint_walkEdges Q s2 (hOrig9 7 6 (by decide)),
    disjoint_walkEdges Q p3 (hOrig9 7 3 (by decide)),
    disjoint_walkEdges s2 p3 (hOrig9 6 3 (by decide))⟩

/-- Event realization for every one of the fifteen terminal labellings. -/
theorem fourthArmEventK_subset_cert [Countable V] (k : Fin 15) (T : Fin 7 → V)
    (v w c : V) :
    fourthArmEventK k T v w c ⊆
      SevenGroupEvent
        (conn (T (lift6 (lift5 (pat k 0)))) v ∩ conn (T (lift6 (lift5 (pat k 1)))) v)
        (conn (T (lift6 (lift5 (pat k 4)))) w ∩ conn (T 6) w)
        (conn (T (lift6 (lift5 (pat k 2)))) c) (conn c v)
        (conn (T (lift6 5)) c) (conn v w) (conn (T (lift6 (lift5 (pat k 3)))) w) := by
  intro ω hω
  simp only [fourthArmEventK, Set.mem_iUnion, Set.mem_ofPred_eq, SevenShape] at hω
  obtain ⟨u, c', p0, p1, p2, p3, p4, s1, s2, Q, Q', h9, hc, hc'⟩ := hω
  change c' ∈ p4.support at hc'
  change c ∈ p2.support at hc
  exact fourthArm_cert_of_walks p0 p1 p2 p3 p4 s1 s2 Q Q' h9 hc hc'

/-- Pointwise BK bound at any terminal labelling. -/
theorem fourthArmEventK_le_prod [Countable V] (π : Sym2 V → unitInterval)
    (k : Fin 15) (T : Fin 7 → V) (v w c : V) :
    law π (fourthArmEventK k T v w c) ≤
      fourthArmProd π
        (T (lift6 (lift5 (pat k 0)))) (T (lift6 (lift5 (pat k 1))))
        (T (lift6 (lift5 (pat k 2)))) (T (lift6 (lift5 (pat k 3))))
        (T (lift6 (lift5 (pat k 4)))) (T (lift6 5)) (T 6) v w c := by
  refine (measure_mono (fourthArmEventK_subset_cert k T v w c)).trans ?_
  simpa only [fourthArmProd, jointP, tau] using
    (sevenGroup_le π
      ((isUpperSet_conn _ _).inter (isUpperSet_conn _ _))
      ((isUpperSet_conn _ _).inter (isUpperSet_conn _ _))
      (isUpperSet_conn _ _) (isUpperSet_conn _ _) (isUpperSet_conn _ _)
      (isUpperSet_conn _ _) (isUpperSet_conn _ _))

set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.fourthArm_cert_of_walks
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.fourthArmEventK_subset_cert
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.fourthArmEventK_le_prod

end PercLib.CriticalLRP.SixPoint.MixedSixth
