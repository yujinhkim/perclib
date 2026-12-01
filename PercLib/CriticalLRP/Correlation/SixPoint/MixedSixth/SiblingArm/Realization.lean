/-
Accepted and independently rebuilt from Ultramath `smx55p1yd`, member `m8`.
Production review base `deb0ac22d0d6f02ea59b04ca385bde26cf2a619c`;
current integration base `d815821c3bab8ba642a7df757c35b6f3bf54bcc9`.
Reviewed scratch sources in `.ultramath/smx55p1yd/m8/`.
-/

module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.SiblingArm.Defs

/-!
# Realization of the sibling-arm certificates

Provenance: new proof in `smx55p1yd/m8`, using the literal `SevenShape` walks and
`SevenGroupEvent`; the two joint probabilities are retained as genuine `jointP` factors.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal BigOperators
open PercLib.Percolation.Bond
open PercLib.CriticalLRP.TreeExpansion
open PercLib.CriticalLRP.TreeExpansion.FivePoint

namespace PercLib.CriticalLRP.SixPoint.MixedSixth

open PercLib.CriticalLRP.TreeExpansion.SixPoint
open PercLib.CriticalLRP.TreeExpansion.SevenPoint

variable {V : Type*}

private theorem siblingArm_listDisjoint_subset_right {α : Type*} {a b c : List α}
    (h : a.Disjoint b) (hcb : c ⊆ b) : a.Disjoint c := by
  intro x hxa hxc
  exact h hxa (hcb hxc)

private theorem siblingArm_listDisjoint_subset_left {α : Type*} {a b c : List α}
    (h : a.Disjoint b) (hca : c ⊆ a) : c.Disjoint b := by
  intro x hxc hxb
  exact h (hca hxc) hxb

private theorem siblingArm_listDisjoint_subset {α : Type*} {a b c d : List α}
    (h : a.Disjoint b) (hca : c ⊆ a) (hdb : d ⊆ b) : c.Disjoint d := by
  intro x hxc hxd
  exact h (hca hxc) (hdb hxd)

set_option maxHeartbeats 800000 in
-- The dependent nine-walk certificate needs extra elaboration.
/-- Raw nine-walk certificate for first attachment on `p0` and second on `p1`.
The two joint witnesses reuse suffixes only internally; all seven cross-group
pairs are edge-disjoint. -/
theorem siblingArm_cert_of_walks [Countable V] {ω : Config V}
    {o b1 b2 b3 b4 t s u v w c c' : V}
    (p0 : (openGraph ω).Walk o u) (p1 : (openGraph ω).Walk b1 u)
    (p2 : (openGraph ω).Walk b2 v) (p3 : (openGraph ω).Walk b3 w)
    (p4 : (openGraph ω).Walk b4 w) (s1 : (openGraph ω).Walk u v)
    (s2 : (openGraph ω).Walk v w) (Q : (openGraph ω).Walk t c)
    (Q' : (openGraph ω).Walk s c')
    (h9 : (p0.edges ++ p1.edges ++ p2.edges ++ p3.edges ++ p4.edges ++
      s1.edges ++ s2.edges ++ Q.edges ++ Q'.edges).Nodup)
    (hc : c ∈ p0.support) (hc' : c' ∈ p1.support) :
    ω ∈ SevenGroupEvent (conn o u ∩ conn t u) (conn b1 u ∩ conn s u)
      (conn b2 v) (conn b3 w) (conn b4 w) (conn u v) (conn v w) := by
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
  let B0 := p0.dropUntil c hc
  let B1 := p1.dropUntil c' hc'
  have hB0sub : B0.edges ⊆ p0.edges :=
    fun _ he => SimpleGraph.Walk.edges_dropUntil_subset_edges p0 hc he
  have hB1sub : B1.edges ⊆ p1.edges :=
    fun _ he => SimpleGraph.Walk.edges_dropUntil_subset_edges p1 hc' he
  have hW0disj : ∀ {a b : V} (R : (openGraph ω).Walk a b),
      p0.edges.Disjoint R.edges → Q.edges.Disjoint R.edges →
      Disjoint (walkEdges p0 ∪ walkEdges (Q.append B0)) (walkEdges R) := by
    intro a b R hp0 hQ
    rw [walkEdges_append]
    exact disjoint_union_left.mpr ⟨disjoint_walkEdges p0 R hp0,
      disjoint_union_left.mpr ⟨disjoint_walkEdges Q R hQ,
        disjoint_walkEdges B0 R (siblingArm_listDisjoint_subset_left hp0 hB0sub)⟩⟩
  have hW1disj : ∀ {a b : V} (R : (openGraph ω).Walk a b),
      p1.edges.Disjoint R.edges → Q'.edges.Disjoint R.edges →
      Disjoint (walkEdges p1 ∪ walkEdges (Q'.append B1)) (walkEdges R) := by
    intro a b R hp1 hQ
    rw [walkEdges_append]
    exact disjoint_union_left.mpr ⟨disjoint_walkEdges p1 R hp1,
      disjoint_union_left.mpr ⟨disjoint_walkEdges Q' R hQ,
        disjoint_walkEdges B1 R (siblingArm_listDisjoint_subset_left hp1 hB1sub)⟩⟩
  have hW01 : Disjoint (walkEdges p0 ∪ walkEdges (Q.append B0))
      (walkEdges p1 ∪ walkEdges (Q'.append B1)) := by
    rw [walkEdges_append, walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨disjoint_walkEdges p0 p1 (hOrig9 0 1 (by decide)),
        disjoint_union_right.mpr ⟨disjoint_walkEdges p0 Q' (hOrig9 0 8 (by decide)),
          disjoint_walkEdges p0 B1
            (siblingArm_listDisjoint_subset_right (hOrig9 0 1 (by decide)) hB1sub)⟩⟩,
       disjoint_union_left.mpr
        ⟨disjoint_union_right.mpr ⟨disjoint_walkEdges Q p1 (hOrig9 7 1 (by decide)),
          disjoint_union_right.mpr ⟨disjoint_walkEdges Q Q' (hOrig9 7 8 (by decide)),
            disjoint_walkEdges Q B1
              (siblingArm_listDisjoint_subset_right (hOrig9 7 1 (by decide)) hB1sub)⟩⟩,
         disjoint_union_right.mpr
          ⟨disjoint_walkEdges B0 p1
              (siblingArm_listDisjoint_subset_left (hOrig9 0 1 (by decide)) hB0sub),
            disjoint_union_right.mpr
             ⟨disjoint_walkEdges B0 Q'
                (siblingArm_listDisjoint_subset_left (hOrig9 0 8 (by decide)) hB0sub),
              disjoint_walkEdges B0 B1
                (siblingArm_listDisjoint_subset (hOrig9 0 1 (by decide)) hB0sub hB1sub)⟩⟩⟩⟩
  refine ⟨walkEdges p0 ∪ walkEdges (Q.append B0),
    walkEdges p1 ∪ walkEdges (Q'.append B1), walkEdges p2, walkEdges p3, walkEdges p4,
    walkEdges s1, walkEdges s2,
    (walkEdges_finite p0).union (walkEdges_finite (Q.append B0)),
    (walkEdges_finite p1).union (walkEdges_finite (Q'.append B1)),
    walkEdges_finite p2, walkEdges_finite p3, walkEdges_finite p4,
    walkEdges_finite s1, walkEdges_finite s2,
    union_subset (walkEdges_subset p0) (walkEdges_subset (Q.append B0)),
    union_subset (walkEdges_subset p1) (walkEdges_subset (Q'.append B1)),
    walkEdges_subset p2, walkEdges_subset p3, walkEdges_subset p4,
    walkEdges_subset s1, walkEdges_subset s2,
    ⟨conn_mono subset_union_left (mem_conn_walkEdges p0),
      conn_mono subset_union_right (mem_conn_walkEdges (Q.append B0))⟩,
    ⟨conn_mono subset_union_left (mem_conn_walkEdges p1),
      conn_mono subset_union_right (mem_conn_walkEdges (Q'.append B1))⟩,
    mem_conn_walkEdges p2, mem_conn_walkEdges p3, mem_conn_walkEdges p4,
    mem_conn_walkEdges s1, mem_conn_walkEdges s2,
    hW01,
    hW0disj p2 (hOrig9 0 2 (by decide)) (hOrig9 7 2 (by decide)),
    hW0disj p3 (hOrig9 0 3 (by decide)) (hOrig9 7 3 (by decide)),
    hW0disj p4 (hOrig9 0 4 (by decide)) (hOrig9 7 4 (by decide)),
    hW0disj s1 (hOrig9 0 5 (by decide)) (hOrig9 7 5 (by decide)),
    hW0disj s2 (hOrig9 0 6 (by decide)) (hOrig9 7 6 (by decide)),
    hW1disj p2 (hOrig9 1 2 (by decide)) (hOrig9 8 2 (by decide)),
    hW1disj p3 (hOrig9 1 3 (by decide)) (hOrig9 8 3 (by decide)),
    hW1disj p4 (hOrig9 1 4 (by decide)) (hOrig9 8 4 (by decide)),
    hW1disj s1 (hOrig9 1 5 (by decide)) (hOrig9 8 5 (by decide)),
    hW1disj s2 (hOrig9 1 6 (by decide)) (hOrig9 8 6 (by decide)),
    disjoint_walkEdges p2 p3 (hOrig9 2 3 (by decide)),
    disjoint_walkEdges p2 p4 (hOrig9 2 4 (by decide)),
    disjoint_walkEdges p2 s1 (hOrig9 2 5 (by decide)),
    disjoint_walkEdges p2 s2 (hOrig9 2 6 (by decide)),
    disjoint_walkEdges p3 p4 (hOrig9 3 4 (by decide)),
    disjoint_walkEdges p3 s1 (hOrig9 3 5 (by decide)),
    disjoint_walkEdges p3 s2 (hOrig9 3 6 (by decide)),
    disjoint_walkEdges p4 s1 (hOrig9 4 5 (by decide)),
    disjoint_walkEdges p4 s2 (hOrig9 4 6 (by decide)),
    disjoint_walkEdges s1 s2 (hOrig9 5 6 (by decide))⟩

/-- Event realization for every one of the fifteen terminal labellings. -/
theorem siblingArmEventK_subset_cert [Countable V] (k : Fin 15) (T : Fin 7 → V)
    (u v w : V) :
    siblingArmEventK k T u v w ⊆
      SevenGroupEvent
        (conn (T (lift6 (lift5 (pat k 0)))) u ∩ conn (T (lift6 5)) u)
        (conn (T (lift6 (lift5 (pat k 1)))) u ∩ conn (T 6) u)
        (conn (T (lift6 (lift5 (pat k 2)))) v)
        (conn (T (lift6 (lift5 (pat k 3)))) w)
        (conn (T (lift6 (lift5 (pat k 4)))) w) (conn u v) (conn v w) := by
  intro ω hω
  simp only [siblingArmEventK, Set.mem_iUnion, Set.mem_ofPred_eq, SevenShape] at hω
  obtain ⟨c, c', p0, p1, p2, p3, p4, s1, s2, Q, Q', h9, hc, hc'⟩ := hω
  change c ∈ p0.support at hc
  change c' ∈ p1.support at hc'
  exact siblingArm_cert_of_walks p0 p1 p2 p3 p4 s1 s2 Q Q' h9 hc hc'

/-- Pointwise seven-group BK bound at every terminal labelling. -/
theorem siblingArmEventK_le_prod [Countable V] (π : Sym2 V → unitInterval)
    (k : Fin 15) (T : Fin 7 → V) (u v w : V) :
    law π (siblingArmEventK k T u v w) ≤
      siblingArmProd π
        (T (lift6 (lift5 (pat k 0)))) (T (lift6 (lift5 (pat k 1))))
        (T (lift6 (lift5 (pat k 2)))) (T (lift6 (lift5 (pat k 3))))
        (T (lift6 (lift5 (pat k 4)))) (T (lift6 5)) (T 6) u v w := by
  refine (measure_mono (siblingArmEventK_subset_cert k T u v w)).trans ?_
  simpa only [siblingArmProd, jointP, tau] using
    (sevenGroup_le π
      ((isUpperSet_conn _ _).inter (isUpperSet_conn _ _))
      ((isUpperSet_conn _ _).inter (isUpperSet_conn _ _))
      (isUpperSet_conn _ _) (isUpperSet_conn _ _) (isUpperSet_conn _ _)
      (isUpperSet_conn _ _) (isUpperSet_conn _ _))

set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.siblingArm_cert_of_walks
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.siblingArmEventK_subset_cert
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.siblingArmEventK_le_prod

end PercLib.CriticalLRP.SixPoint.MixedSixth
