/-
Accepted and independently rebuilt from Ultramath `smx54j170`, member `m2`.
Production review base `deb0ac22d0d6f02ea59b04ca385bde26cf2a619c`;
reviewed scratch sources under `.ultramath/smx54j170/m2/`,
with unchanged production-relative paths.
-/

/- Exact realization and BK factorization for the j = 2, i = 0 mixed-sixth class. -/
module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.RootArm.Defs

/-!
The nine original walks are assembled into two genuine joint certificates and five
singleton certificates.  The second landing point is on `p₀`; `p₀.dropUntil c'` joins
`Q'` to `u`.  All original arms are retained, and all seven finite witness sets are
pairwise edge-disjoint.  No joint event is factorized into two-point events.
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

private theorem rootArm_listDisjoint_subset_right {α : Type*} {a b c : List α}
    (h : a.Disjoint b) (hcb : c ⊆ b) : a.Disjoint c := by
  intro x hxa hxc
  exact h hxa (hcb hxc)

private theorem rootArm_listDisjoint_subset_left {α : Type*} {a b c : List α}
    (h : a.Disjoint b) (hca : c ⊆ a) : c.Disjoint b := by
  intro x hxc hxb
  exact h (hca hxc) hxb

private theorem rootArm_listDisjoint_subset {α : Type*} {a b c d : List α}
    (h : a.Disjoint b) (hca : c ⊆ a) (hdb : d ⊆ b) : c.Disjoint d :=
  rootArm_listDisjoint_subset_left (rootArm_listDisjoint_subset_right h hdb) hca

set_option maxHeartbeats 800000 in
-- The nine dependent walk types and their disjointness proof need extra elaboration.
/-- Raw nine-walk certificate for the root-arm split. -/
theorem rootArm_cert_of_walks [Countable V] {ω : Config V}
    {o b1 b2 b3 b4 t s u v w c c' : V}
    (p0 : (openGraph ω).Walk o u) (p1 : (openGraph ω).Walk b1 u)
    (p2 : (openGraph ω).Walk b2 v) (p3 : (openGraph ω).Walk b3 w)
    (p4 : (openGraph ω).Walk b4 w) (s1 : (openGraph ω).Walk u v)
    (s2 : (openGraph ω).Walk v w) (Q : (openGraph ω).Walk t c)
    (Q' : (openGraph ω).Walk s c')
    (h9 : (p0.edges ++ p1.edges ++ p2.edges ++ p3.edges ++ p4.edges ++
      s1.edges ++ s2.edges ++ Q.edges ++ Q'.edges).Nodup)
    (hc : c ∈ p2.support) (hc' : c' ∈ p0.support) :
    ω ∈ SevenGroupEvent (conn b3 v ∩ conn b4 v) (conn o u ∩ conn s u)
      (conn b2 c) (conn c v) (conn t c) (conn v u) (conn b1 u) := by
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
  let C := p0.dropUntil c' hc'
  have hAsub : A.edges ⊆ p2.edges :=
    fun _ he => SimpleGraph.Walk.edges_takeUntil_subset_edges p2 hc he
  have hBsub : B.edges ⊆ p2.edges :=
    fun _ he => SimpleGraph.Walk.edges_dropUntil_subset_edges p2 hc he
  have hCsub : C.edges ⊆ p0.edges :=
    fun _ he => SimpleGraph.Walk.edges_dropUntil_subset_edges p0 hc' he
  have hP2n : p2.edges.Nodup := (List.nodup_flatten.mp hflat).1 p2.edges (by simp [F])
  have hAB : A.edges.Disjoint B.edges := by
    exact (show p2.IsTrail from ⟨hP2n⟩).disjoint_edges_takeUntil_dropUntil hc
  -- The first joint uses p₃,p₄ and the reversed second spine.
  have h30 : Disjoint (walkEdges p3) (walkEdges p0) :=
    disjoint_walkEdges _ _ (hOrig9 3 0 (by decide))
  have h40 : Disjoint (walkEdges p4) (walkEdges p0) :=
    disjoint_walkEdges _ _ (hOrig9 4 0 (by decide))
  have h60 : Disjoint (walkEdges s2) (walkEdges p0) :=
    disjoint_walkEdges _ _ (hOrig9 6 0 (by decide))
  have h3C : Disjoint (walkEdges p3) (walkEdges C) :=
    disjoint_walkEdges _ _ (rootArm_listDisjoint_subset_right (hOrig9 3 0 (by decide)) hCsub)
  have h4C : Disjoint (walkEdges p4) (walkEdges C) :=
    disjoint_walkEdges _ _ (rootArm_listDisjoint_subset_right (hOrig9 4 0 (by decide)) hCsub)
  have h6C : Disjoint (walkEdges s2) (walkEdges C) :=
    disjoint_walkEdges _ _ (rootArm_listDisjoint_subset_right (hOrig9 6 0 (by decide)) hCsub)
  have h38 : Disjoint (walkEdges p3) (walkEdges Q') :=
    disjoint_walkEdges _ _ (hOrig9 3 8 (by decide))
  have h48 : Disjoint (walkEdges p4) (walkEdges Q') :=
    disjoint_walkEdges _ _ (hOrig9 4 8 (by decide))
  have h68 : Disjoint (walkEdges s2) (walkEdges Q') :=
    disjoint_walkEdges _ _ (hOrig9 6 8 (by decide))
  have hX3p0 : Disjoint (walkEdges (p3.append s2.reverse)) (walkEdges p0) := by
    rw [walkEdges_append, walkEdges_reverse]
    exact disjoint_union_left.mpr ⟨h30, h60⟩
  have hX4p0 : Disjoint (walkEdges (p4.append s2.reverse)) (walkEdges p0) := by
    rw [walkEdges_append, walkEdges_reverse]
    exact disjoint_union_left.mpr ⟨h40, h60⟩
  have hX3Y : Disjoint (walkEdges (p3.append s2.reverse))
      (walkEdges (Q'.append C)) := by
    rw [walkEdges_append, walkEdges_append, walkEdges_reverse]
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨h38, h3C⟩, disjoint_union_right.mpr ⟨h68, h6C⟩⟩
  have hX4Y : Disjoint (walkEdges (p4.append s2.reverse))
      (walkEdges (Q'.append C)) := by
    rw [walkEdges_append, walkEdges_append, walkEdges_reverse]
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨h48, h4C⟩, disjoint_union_right.mpr ⟨h68, h6C⟩⟩
  have hW01 : Disjoint
      (walkEdges (p3.append s2.reverse) ∪ walkEdges (p4.append s2.reverse))
      (walkEdges p0 ∪ walkEdges (Q'.append C)) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hX3p0, hX3Y⟩,
      disjoint_union_right.mpr ⟨hX4p0, hX4Y⟩⟩
  -- First joint against the two halves of p₂.
  have h3A : Disjoint (walkEdges p3) (walkEdges A) :=
    disjoint_walkEdges _ _ (rootArm_listDisjoint_subset_right (hOrig9 3 2 (by decide)) hAsub)
  have h4A : Disjoint (walkEdges p4) (walkEdges A) :=
    disjoint_walkEdges _ _ (rootArm_listDisjoint_subset_right (hOrig9 4 2 (by decide)) hAsub)
  have h6A : Disjoint (walkEdges s2) (walkEdges A) :=
    disjoint_walkEdges _ _ (rootArm_listDisjoint_subset_right (hOrig9 6 2 (by decide)) hAsub)
  have h3B : Disjoint (walkEdges p3) (walkEdges B) :=
    disjoint_walkEdges _ _ (rootArm_listDisjoint_subset_right (hOrig9 3 2 (by decide)) hBsub)
  have h4B : Disjoint (walkEdges p4) (walkEdges B) :=
    disjoint_walkEdges _ _ (rootArm_listDisjoint_subset_right (hOrig9 4 2 (by decide)) hBsub)
  have h6B : Disjoint (walkEdges s2) (walkEdges B) :=
    disjoint_walkEdges _ _ (rootArm_listDisjoint_subset_right (hOrig9 6 2 (by decide)) hBsub)
  have hX3A : Disjoint (walkEdges (p3.append s2.reverse)) (walkEdges A) := by
    rw [walkEdges_append, walkEdges_reverse]
    exact disjoint_union_left.mpr ⟨h3A, h6A⟩
  have hX4A : Disjoint (walkEdges (p4.append s2.reverse)) (walkEdges A) := by
    rw [walkEdges_append, walkEdges_reverse]
    exact disjoint_union_left.mpr ⟨h4A, h6A⟩
  have hX3B : Disjoint (walkEdges (p3.append s2.reverse)) (walkEdges B) := by
    rw [walkEdges_append, walkEdges_reverse]
    exact disjoint_union_left.mpr ⟨h3B, h6B⟩
  have hX4B : Disjoint (walkEdges (p4.append s2.reverse)) (walkEdges B) := by
    rw [walkEdges_append, walkEdges_reverse]
    exact disjoint_union_left.mpr ⟨h4B, h6B⟩
  have h02A : Disjoint (walkEdges p0) (walkEdges A) :=
    disjoint_walkEdges _ _ (rootArm_listDisjoint_subset_right (hOrig9 0 2 (by decide)) hAsub)
  have h02B : Disjoint (walkEdges p0) (walkEdges B) :=
    disjoint_walkEdges _ _ (rootArm_listDisjoint_subset_right (hOrig9 0 2 (by decide)) hBsub)
  have hYA : Disjoint (walkEdges (Q'.append C)) (walkEdges A) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges _ _ (rootArm_listDisjoint_subset_right (hOrig9 8 2 (by decide)) hAsub),
       disjoint_walkEdges _ _ (rootArm_listDisjoint_subset (hOrig9 0 2 (by decide)) hCsub hAsub)⟩
  have hYB : Disjoint (walkEdges (Q'.append C)) (walkEdges B) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges _ _ (rootArm_listDisjoint_subset_right (hOrig9 8 2 (by decide)) hBsub),
       disjoint_walkEdges _ _ (rootArm_listDisjoint_subset (hOrig9 0 2 (by decide)) hCsub hBsub)⟩
  have hW02 : Disjoint
      (walkEdges (p3.append s2.reverse) ∪ walkEdges (p4.append s2.reverse))
      (walkEdges A) :=
    disjoint_union_left.mpr ⟨hX3A, hX4A⟩
  have hW03 : Disjoint
      (walkEdges (p3.append s2.reverse) ∪ walkEdges (p4.append s2.reverse))
      (walkEdges B) :=
    disjoint_union_left.mpr ⟨hX3B, hX4B⟩
  have hW12 : Disjoint (walkEdges p0 ∪ walkEdges (Q'.append C)) (walkEdges A) :=
    disjoint_union_left.mpr ⟨h02A, hYA⟩
  have hW13 : Disjoint (walkEdges p0 ∪ walkEdges (Q'.append C)) (walkEdges B) :=
    disjoint_union_left.mpr ⟨h02B, hYB⟩
  -- First joint against Q, the reversed first spine, and p₁.
  have h37 : Disjoint (walkEdges p3) (walkEdges Q) :=
    disjoint_walkEdges _ _ (hOrig9 3 7 (by decide))
  have h47 : Disjoint (walkEdges p4) (walkEdges Q) :=
    disjoint_walkEdges _ _ (hOrig9 4 7 (by decide))
  have h67 : Disjoint (walkEdges s2) (walkEdges Q) :=
    disjoint_walkEdges _ _ (hOrig9 6 7 (by decide))
  have hX3Q : Disjoint (walkEdges (p3.append s2.reverse)) (walkEdges Q) := by
    rw [walkEdges_append, walkEdges_reverse]
    exact disjoint_union_left.mpr ⟨h37, h67⟩
  have hX4Q : Disjoint (walkEdges (p4.append s2.reverse)) (walkEdges Q) := by
    rw [walkEdges_append, walkEdges_reverse]
    exact disjoint_union_left.mpr ⟨h47, h67⟩
  have h07 : Disjoint (walkEdges p0) (walkEdges Q) :=
    disjoint_walkEdges _ _ (hOrig9 0 7 (by decide))
  have hYQ : Disjoint (walkEdges (Q'.append C)) (walkEdges Q) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges _ _ (hOrig9 8 7 (by decide)),
       disjoint_walkEdges _ _ (rootArm_listDisjoint_subset_left (hOrig9 0 7 (by decide)) hCsub)⟩
  have hW04 : Disjoint
      (walkEdges (p3.append s2.reverse) ∪ walkEdges (p4.append s2.reverse))
      (walkEdges Q) :=
    disjoint_union_left.mpr ⟨hX3Q, hX4Q⟩
  have hW14 : Disjoint (walkEdges p0 ∪ walkEdges (Q'.append C)) (walkEdges Q) :=
    disjoint_union_left.mpr ⟨h07, hYQ⟩
  have h35 : Disjoint (walkEdges p3) (walkEdges s1) :=
    disjoint_walkEdges _ _ (hOrig9 3 5 (by decide))
  have h45 : Disjoint (walkEdges p4) (walkEdges s1) :=
    disjoint_walkEdges _ _ (hOrig9 4 5 (by decide))
  have h65 : Disjoint (walkEdges s2) (walkEdges s1) :=
    disjoint_walkEdges _ _ (hOrig9 6 5 (by decide))
  have hX3s1 : Disjoint (walkEdges (p3.append s2.reverse)) (walkEdges s1.reverse) := by
    rw [walkEdges_append, walkEdges_reverse, walkEdges_reverse]
    exact disjoint_union_left.mpr ⟨h35, h65⟩
  have hX4s1 : Disjoint (walkEdges (p4.append s2.reverse)) (walkEdges s1.reverse) := by
    rw [walkEdges_append, walkEdges_reverse, walkEdges_reverse]
    exact disjoint_union_left.mpr ⟨h45, h65⟩
  have h05 : Disjoint (walkEdges p0) (walkEdges s1) :=
    disjoint_walkEdges _ _ (hOrig9 0 5 (by decide))
  have hYs1 : Disjoint (walkEdges (Q'.append C)) (walkEdges s1.reverse) := by
    rw [walkEdges_append, walkEdges_reverse]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges _ _ (hOrig9 8 5 (by decide)),
       disjoint_walkEdges _ _ (rootArm_listDisjoint_subset_left (hOrig9 0 5 (by decide)) hCsub)⟩
  have hW05 : Disjoint
      (walkEdges (p3.append s2.reverse) ∪ walkEdges (p4.append s2.reverse))
      (walkEdges s1.reverse) :=
    disjoint_union_left.mpr ⟨hX3s1, hX4s1⟩
  have hW15 : Disjoint (walkEdges p0 ∪ walkEdges (Q'.append C)) (walkEdges s1.reverse) := by
    refine disjoint_union_left.mpr ⟨?_, hYs1⟩
    rw [walkEdges_reverse]
    exact h05
  have h31 : Disjoint (walkEdges p3) (walkEdges p1) :=
    disjoint_walkEdges _ _ (hOrig9 3 1 (by decide))
  have h41 : Disjoint (walkEdges p4) (walkEdges p1) :=
    disjoint_walkEdges _ _ (hOrig9 4 1 (by decide))
  have h61 : Disjoint (walkEdges s2) (walkEdges p1) :=
    disjoint_walkEdges _ _ (hOrig9 6 1 (by decide))
  have hX3p1 : Disjoint (walkEdges (p3.append s2.reverse)) (walkEdges p1) := by
    rw [walkEdges_append, walkEdges_reverse]
    exact disjoint_union_left.mpr ⟨h31, h61⟩
  have hX4p1 : Disjoint (walkEdges (p4.append s2.reverse)) (walkEdges p1) := by
    rw [walkEdges_append, walkEdges_reverse]
    exact disjoint_union_left.mpr ⟨h41, h61⟩
  have h01 : Disjoint (walkEdges p0) (walkEdges p1) :=
    disjoint_walkEdges _ _ (hOrig9 0 1 (by decide))
  have hYp1 : Disjoint (walkEdges (Q'.append C)) (walkEdges p1) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges _ _ (hOrig9 8 1 (by decide)),
       disjoint_walkEdges _ _ (rootArm_listDisjoint_subset_left (hOrig9 0 1 (by decide)) hCsub)⟩
  have hW06 : Disjoint
      (walkEdges (p3.append s2.reverse) ∪ walkEdges (p4.append s2.reverse))
      (walkEdges p1) :=
    disjoint_union_left.mpr ⟨hX3p1, hX4p1⟩
  have hW16 : Disjoint (walkEdges p0 ∪ walkEdges (Q'.append C)) (walkEdges p1) :=
    disjoint_union_left.mpr ⟨h01, hYp1⟩
  refine ⟨walkEdges (p3.append s2.reverse) ∪ walkEdges (p4.append s2.reverse),
    walkEdges p0 ∪ walkEdges (Q'.append C),
    walkEdges A, walkEdges B, walkEdges Q, walkEdges s1.reverse, walkEdges p1,
    (walkEdges_finite (p3.append s2.reverse)).union (walkEdges_finite (p4.append s2.reverse)),
    (walkEdges_finite p0).union (walkEdges_finite (Q'.append C)),
    walkEdges_finite A, walkEdges_finite B, walkEdges_finite Q,
    walkEdges_finite s1.reverse, walkEdges_finite p1,
    union_subset (walkEdges_subset (p3.append s2.reverse))
      (walkEdges_subset (p4.append s2.reverse)),
    union_subset (walkEdges_subset p0) (walkEdges_subset (Q'.append C)),
    walkEdges_subset A, walkEdges_subset B, walkEdges_subset Q,
    walkEdges_subset s1.reverse, walkEdges_subset p1,
    ⟨conn_mono subset_union_left (mem_conn_walkEdges (p3.append s2.reverse)),
      conn_mono subset_union_right (mem_conn_walkEdges (p4.append s2.reverse))⟩,
    ⟨conn_mono subset_union_left (mem_conn_walkEdges p0),
      conn_mono subset_union_right (mem_conn_walkEdges (Q'.append C))⟩,
    mem_conn_walkEdges A, mem_conn_walkEdges B, mem_conn_walkEdges Q,
    mem_conn_walkEdges s1.reverse, mem_conn_walkEdges p1,
    hW01, hW02, hW03, hW04, hW05, hW06,
    hW12, hW13, hW14, hW15, hW16,
    disjoint_walkEdges A B hAB,
    disjoint_walkEdges A Q (rootArm_listDisjoint_subset_left (hOrig9 2 7 (by decide)) hAsub),
    disjoint_walkEdges A s1.reverse (by
      rw [SimpleGraph.Walk.edges_reverse]
      exact twoJoint_listDisjoint_rev
        (rootArm_listDisjoint_subset_left (hOrig9 2 5 (by decide)) hAsub)),
    disjoint_walkEdges A p1 (rootArm_listDisjoint_subset_left (hOrig9 2 1 (by decide)) hAsub),
    disjoint_walkEdges B Q (rootArm_listDisjoint_subset_left (hOrig9 2 7 (by decide)) hBsub),
    disjoint_walkEdges B s1.reverse (by
      rw [SimpleGraph.Walk.edges_reverse]
      exact twoJoint_listDisjoint_rev
        (rootArm_listDisjoint_subset_left (hOrig9 2 5 (by decide)) hBsub)),
    disjoint_walkEdges B p1 (rootArm_listDisjoint_subset_left (hOrig9 2 1 (by decide)) hBsub),
    disjoint_walkEdges Q s1.reverse (by
      rw [SimpleGraph.Walk.edges_reverse]
      exact twoJoint_listDisjoint_rev (hOrig9 7 5 (by decide))),
    disjoint_walkEdges Q p1 (hOrig9 7 1 (by decide)),
    disjoint_walkEdges s1.reverse p1 (by
      rw [SimpleGraph.Walk.edges_reverse]
      exact (twoJoint_listDisjoint_rev (hOrig9 1 5 (by decide))).symm)⟩
/-- Event realization for every one of the fifteen terminal labellings. -/
theorem rootArmEventK_subset_cert [Countable V] (k : Fin 15) (T : Fin 7 → V)
    (v c u : V) :
    rootArmEventK k T v c u ⊆
      SevenGroupEvent
        (conn (T (lift6 (lift5 (pat k 3)))) v ∩ conn (T (lift6 (lift5 (pat k 4)))) v)
        (conn (T (lift6 (lift5 (pat k 0)))) u ∩ conn (T 6) u)
        (conn (T (lift6 (lift5 (pat k 2)))) c) (conn c v)
        (conn (T (lift6 5)) c) (conn v u) (conn (T (lift6 (lift5 (pat k 1)))) u) := by
  intro ω hω
  simp only [rootArmEventK, Set.mem_iUnion, Set.mem_ofPred_eq, SevenShape] at hω
  obtain ⟨w, c', p0, p1, p2, p3, p4, s1, s2, Q, Q', h9, hc, hc'⟩ := hω
  change c' ∈ p0.support at hc'
  change c ∈ p2.support at hc
  exact rootArm_cert_of_walks p0 p1 p2 p3 p4 s1 s2 Q Q' h9 hc hc'

/-- Pointwise BK bound at any terminal labelling. -/
theorem rootArmEventK_le_prod [Countable V] (π : Sym2 V → unitInterval)
    (k : Fin 15) (T : Fin 7 → V) (v c u : V) :
    law π (rootArmEventK k T v c u) ≤
      rootArmProd π
        (T (lift6 (lift5 (pat k 0)))) (T (lift6 (lift5 (pat k 1))))
        (T (lift6 (lift5 (pat k 2)))) (T (lift6 (lift5 (pat k 3))))
        (T (lift6 (lift5 (pat k 4)))) (T (lift6 5)) (T 6) v c u := by
  refine (measure_mono (rootArmEventK_subset_cert k T v c u)).trans ?_
  simpa only [rootArmProd, jointP, tau] using
    (sevenGroup_le π
      ((isUpperSet_conn _ _).inter (isUpperSet_conn _ _))
      ((isUpperSet_conn _ _).inter (isUpperSet_conn _ _))
      (isUpperSet_conn _ _) (isUpperSet_conn _ _) (isUpperSet_conn _ _)
      (isUpperSet_conn _ _) (isUpperSet_conn _ _))

set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.rootArm_cert_of_walks
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.rootArmEventK_subset_cert
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.rootArmEventK_le_prod

end PercLib.CriticalLRP.SixPoint.MixedSixth
