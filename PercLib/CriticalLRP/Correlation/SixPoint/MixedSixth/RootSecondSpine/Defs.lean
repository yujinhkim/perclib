/-
Source-faithful mixed-sixth class j = 0, i = 6.
New work in Ultramath `smx5l86pc`, member `m2`, direction `d3`.
-/
module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.RootSpine.Main

/-!
# The `j = 0`, `i = 6` mixed-sixth class

The first attachment lands on the root arm `p₀` and the second on `s₂`.
Splitting both walks gives genuine joints at `u` and `c'` and five remaining
one-connection certificates. This file bounds only this literal class.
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

/-- The two-joint/five-single diagram for first split `j = 0` and second
split `i = 6`. The second joint is at the landing point `c'` on `s₂`. -/
noncomputable def rootSecondSpineProd (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s u v c' : V) : ℝ≥0∞ :=
  jointP π o t u * (jointP π b3 b4 c' *
    (tau π b2 v * (tau π b1 u * (tau π s c' * (tau π v c' * tau π u v)))))

/-- Sum the three vertices at which the literal nine arms are regrouped. -/
noncomputable def rootSecondSpineSlot (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s : V) : ℝ≥0∞ :=
  ∑' u, ∑' v, ∑' c', rootSecondSpineProd π o b1 b2 b3 b4 t s u v c'

/-- The literal `SevenShape ... 0 6` event at every terminal labelling. -/
def rootSecondSpineEventK (k : Fin 15) (T : Fin 7 → V) (u v c' : V) :
    Set (Config V) :=
  ⋃ c : V, ⋃ w : V, {ω : Config V |
    SevenShape (openGraph ω) k 0 6 c c' u v w T}

/-- The identity-labelled (`k = 6`) root/second-spine event. -/
def rootSecondSpineEvent (T : Fin 7 → V) (u v c' : V) : Set (Config V) :=
  rootSecondSpineEventK 6 T u v c'

/-- All nine walks, including both attachment walks, may have length zero. -/
theorem rootSecondSpineEvent_collapsed [Countable V] (a : V) :
    (∅ : Config V) ∈ rootSecondSpineEvent (fun _ : Fin 7 => a) a a a := by
  refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨a, ?_⟩⟩
  refine ⟨.nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil, ?_, ?_, ?_⟩
  · simp
  · exact SimpleGraph.Walk.start_mem_support _
  · exact SimpleGraph.Walk.start_mem_support _

/-- Restrict the right list in a disjointness proof to a sublist. -/
private theorem rootSecondSpine_subset_right {α : Type*} {a b c : List α}
    (h : a.Disjoint b) (hcb : c ⊆ b) : a.Disjoint c := by
  intro x hxa hxc
  exact h hxa (hcb hxc)

/-- Restrict the left list in a disjointness proof to a sublist. -/
private theorem rootSecondSpine_subset_left {α : Type*} {a b c : List α}
    (h : a.Disjoint b) (hca : c ⊆ a) : c.Disjoint b := by
  intro x hxc hxb
  exact h (hca hxc) hxb

/-- Reverse the left list in a disjointness proof. -/
private theorem rootSecondSpine_reverse_left {α : Type*} {a b : List α}
    (h : a.Disjoint b) : a.reverse.Disjoint b := by
  intro x hxa hxb
  exact h (List.mem_reverse.mp hxa) hxb

/-- Reverse the right list in a disjointness proof. -/
private theorem rootSecondSpine_reverse_right {α : Type*} {a b : List α}
    (h : a.Disjoint b) : a.Disjoint b.reverse := by
  intro x hxa hxb
  exact h hxa (List.mem_reverse.mp hxb)

set_option maxHeartbeats 800000 in
-- The nine dependent walk types make certificate elaboration expensive.
/-- Raw nine-walk certificate for attachment first on `p₀` and then on `s₂`.
The two split suffixes occur only inside their respective joint witnesses. -/
theorem rootSecondSpine_cert_of_walks [Countable V] {ω : Config V}
    {o b1 b2 b3 b4 t s u v w c c' : V}
    (p0 : (openGraph ω).Walk o u) (p1 : (openGraph ω).Walk b1 u)
    (p2 : (openGraph ω).Walk b2 v) (p3 : (openGraph ω).Walk b3 w)
    (p4 : (openGraph ω).Walk b4 w) (s1 : (openGraph ω).Walk u v)
    (s2 : (openGraph ω).Walk v w) (Q : (openGraph ω).Walk t c)
    (Q' : (openGraph ω).Walk s c')
    (h9 : (p0.edges ++ p1.edges ++ p2.edges ++ p3.edges ++ p4.edges ++
      s1.edges ++ s2.edges ++ Q.edges ++ Q'.edges).Nodup)
    (hc : c ∈ p0.support) (hc' : c' ∈ s2.support) :
    ω ∈ SevenGroupEvent (conn o u ∩ conn t u) (conn b3 c' ∩ conn b4 c')
      (conn b2 v) (conn b1 u) (conn s c') (conn v c') (conn u v) := by
  classical
  let F : Fin 9 → List (Sym2 V) :=
    ![p0.edges, p1.edges, p2.edges, p3.edges, p4.edges, s1.edges, s2.edges,
      Q.edges, Q'.edges]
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
  let C := s2.takeUntil c' hc'
  let D := s2.dropUntil c' hc'
  have hB0sub : B0.edges ⊆ p0.edges :=
    fun _ he => SimpleGraph.Walk.edges_dropUntil_subset_edges p0 hc he
  have hCsub : C.edges ⊆ s2.edges :=
    fun _ he => SimpleGraph.Walk.edges_takeUntil_subset_edges s2 hc' he
  have hDsub : D.edges ⊆ s2.edges :=
    fun _ he => SimpleGraph.Walk.edges_dropUntil_subset_edges s2 hc' he
  have hS2n : s2.edges.Nodup :=
    (List.nodup_flatten.mp hflat).1 s2.edges (by simp [F])
  have hCD : C.edges.Disjoint D.edges := by
    exact (show s2.IsTrail from ⟨hS2n⟩).disjoint_edges_takeUntil_dropUntil hc'
  have hW0disj : ∀ {a b : V} (R : (openGraph ω).Walk a b),
      p0.edges.Disjoint R.edges → Q.edges.Disjoint R.edges →
      Disjoint (walkEdges p0 ∪ walkEdges (Q.append B0)) (walkEdges R) := by
    intro a b R hp0 hQ
    rw [walkEdges_append]
    exact disjoint_union_left.mpr ⟨disjoint_walkEdges p0 R hp0,
      disjoint_union_left.mpr ⟨disjoint_walkEdges Q R hQ,
        disjoint_walkEdges B0 R (rootSecondSpine_subset_left hp0 hB0sub)⟩⟩
  have hW1disj : ∀ {a b : V} (R : (openGraph ω).Walk a b),
      p3.edges.Disjoint R.edges → p4.edges.Disjoint R.edges →
      s2.edges.Disjoint R.edges →
      Disjoint (walkEdges (p3.append D.reverse) ∪
        walkEdges (p4.append D.reverse)) (walkEdges R) := by
    intro a b R hp3 hp4 hs2
    have hs2r : D.reverse.edges.Disjoint R.edges := by
      rw [SimpleGraph.Walk.edges_reverse]
      exact rootSecondSpine_reverse_left (rootSecondSpine_subset_left hs2 hDsub)
    rw [walkEdges_append, walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_union_left.mpr ⟨disjoint_walkEdges p3 R hp3,
          disjoint_walkEdges D.reverse R hs2r⟩,
        disjoint_union_left.mpr ⟨disjoint_walkEdges p4 R hp4,
          disjoint_walkEdges D.reverse R hs2r⟩⟩
  have h0R3 : p0.edges.Disjoint (p3.append D.reverse).edges := by
    rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse]
    exact disjoint_append_right_of_disjoint (hOrig9 0 3 (by decide))
      (rootSecondSpine_reverse_right
        (rootSecondSpine_subset_right (hOrig9 0 6 (by decide)) hDsub))
  have h0R4 : p0.edges.Disjoint (p4.append D.reverse).edges := by
    rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse]
    exact disjoint_append_right_of_disjoint (hOrig9 0 4 (by decide))
      (rootSecondSpine_reverse_right
        (rootSecondSpine_subset_right (hOrig9 0 6 (by decide)) hDsub))
  have hQR3 : Q.edges.Disjoint (p3.append D.reverse).edges := by
    rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse]
    exact disjoint_append_right_of_disjoint (hOrig9 7 3 (by decide))
      (rootSecondSpine_reverse_right
        (rootSecondSpine_subset_right (hOrig9 7 6 (by decide)) hDsub))
  have hQR4 : Q.edges.Disjoint (p4.append D.reverse).edges := by
    rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse]
    exact disjoint_append_right_of_disjoint (hOrig9 7 4 (by decide))
      (rootSecondSpine_reverse_right
        (rootSecondSpine_subset_right (hOrig9 7 6 (by decide)) hDsub))
  have hW01 : Disjoint (walkEdges p0 ∪ walkEdges (Q.append B0))
      (walkEdges (p3.append D.reverse) ∪ walkEdges (p4.append D.reverse)) :=
    disjoint_union_right.mpr ⟨hW0disj (p3.append D.reverse) h0R3 hQR3,
      hW0disj (p4.append D.reverse) h0R4 hQR4⟩
  have hDrevC : D.reverse.edges.Disjoint C.edges := by
    rw [SimpleGraph.Walk.edges_reverse]
    exact rootSecondSpine_reverse_left hCD.symm
  have hW1C : Disjoint (walkEdges (p3.append D.reverse) ∪
      walkEdges (p4.append D.reverse)) (walkEdges C) := by
    rw [walkEdges_append, walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_union_left.mpr
        ⟨disjoint_walkEdges p3 C
            (rootSecondSpine_subset_right (hOrig9 3 6 (by decide)) hCsub),
          disjoint_walkEdges D.reverse C hDrevC⟩,
        disjoint_union_left.mpr
        ⟨disjoint_walkEdges p4 C
            (rootSecondSpine_subset_right (hOrig9 4 6 (by decide)) hCsub),
          disjoint_walkEdges D.reverse C hDrevC⟩⟩
  refine ⟨walkEdges p0 ∪ walkEdges (Q.append B0),
    walkEdges (p3.append D.reverse) ∪ walkEdges (p4.append D.reverse),
    walkEdges p2, walkEdges p1, walkEdges Q', walkEdges C, walkEdges s1,
    (walkEdges_finite p0).union (walkEdges_finite (Q.append B0)),
    (walkEdges_finite (p3.append D.reverse)).union
      (walkEdges_finite (p4.append D.reverse)),
    walkEdges_finite p2, walkEdges_finite p1, walkEdges_finite Q',
    walkEdges_finite C, walkEdges_finite s1,
    union_subset (walkEdges_subset p0) (walkEdges_subset (Q.append B0)),
    union_subset (walkEdges_subset (p3.append D.reverse))
      (walkEdges_subset (p4.append D.reverse)),
    walkEdges_subset p2, walkEdges_subset p1, walkEdges_subset Q',
    walkEdges_subset C, walkEdges_subset s1,
    ⟨conn_mono subset_union_left (mem_conn_walkEdges p0),
      conn_mono subset_union_right (mem_conn_walkEdges (Q.append B0))⟩,
    ⟨conn_mono subset_union_left (mem_conn_walkEdges (p3.append D.reverse)),
      conn_mono subset_union_right (mem_conn_walkEdges (p4.append D.reverse))⟩,
    mem_conn_walkEdges p2, mem_conn_walkEdges p1, mem_conn_walkEdges Q',
    mem_conn_walkEdges C, mem_conn_walkEdges s1,
    hW01,
    hW0disj p2 (hOrig9 0 2 (by decide)) (hOrig9 7 2 (by decide)),
    hW0disj p1 (hOrig9 0 1 (by decide)) (hOrig9 7 1 (by decide)),
    hW0disj Q' (hOrig9 0 8 (by decide)) (hOrig9 7 8 (by decide)),
    hW0disj C (rootSecondSpine_subset_right (hOrig9 0 6 (by decide)) hCsub)
      (rootSecondSpine_subset_right (hOrig9 7 6 (by decide)) hCsub),
    hW0disj s1 (hOrig9 0 5 (by decide)) (hOrig9 7 5 (by decide)),
    hW1disj p2 (hOrig9 3 2 (by decide)) (hOrig9 4 2 (by decide))
      (hOrig9 6 2 (by decide)),
    hW1disj p1 (hOrig9 3 1 (by decide)) (hOrig9 4 1 (by decide))
      (hOrig9 6 1 (by decide)),
    hW1disj Q' (hOrig9 3 8 (by decide)) (hOrig9 4 8 (by decide))
      (hOrig9 6 8 (by decide)),
    hW1C,
    hW1disj s1 (hOrig9 3 5 (by decide)) (hOrig9 4 5 (by decide))
      (hOrig9 6 5 (by decide)),
    disjoint_walkEdges p2 p1 (hOrig9 2 1 (by decide)),
    disjoint_walkEdges p2 Q' (hOrig9 2 8 (by decide)),
    disjoint_walkEdges p2 C
      (rootSecondSpine_subset_right (hOrig9 2 6 (by decide)) hCsub),
    disjoint_walkEdges p2 s1 (hOrig9 2 5 (by decide)),
    disjoint_walkEdges p1 Q' (hOrig9 1 8 (by decide)),
    disjoint_walkEdges p1 C
      (rootSecondSpine_subset_right (hOrig9 1 6 (by decide)) hCsub),
    disjoint_walkEdges p1 s1 (hOrig9 1 5 (by decide)),
    disjoint_walkEdges Q' C
      (rootSecondSpine_subset_right (hOrig9 8 6 (by decide)) hCsub),
    disjoint_walkEdges Q' s1 (hOrig9 8 5 (by decide)),
    disjoint_walkEdges C s1
      (rootSecondSpine_subset_left (hOrig9 6 5 (by decide)) hCsub)⟩

/-- Event realization for every one of the fifteen terminal labellings. -/
theorem rootSecondSpineEventK_subset_cert [Countable V] (k : Fin 15)
    (T : Fin 7 → V) (u v c' : V) :
    rootSecondSpineEventK k T u v c' ⊆
      SevenGroupEvent
        (conn (T (lift6 (lift5 (pat k 0)))) u ∩ conn (T (lift6 5)) u)
        (conn (T (lift6 (lift5 (pat k 3)))) c' ∩
          conn (T (lift6 (lift5 (pat k 4)))) c')
        (conn (T (lift6 (lift5 (pat k 2)))) v)
        (conn (T (lift6 (lift5 (pat k 1)))) u) (conn (T 6) c')
        (conn v c') (conn u v) := by
  intro ω hω
  simp only [rootSecondSpineEventK, Set.mem_iUnion, Set.mem_ofPred_eq,
    SevenShape] at hω
  obtain ⟨c, w, p0, p1, p2, p3, p4, s1, s2, Q, Q', h9, hc, hc'⟩ := hω
  change c ∈ p0.support at hc
  change c' ∈ s2.support at hc'
  exact rootSecondSpine_cert_of_walks p0 p1 p2 p3 p4 s1 s2 Q Q' h9 hc hc'

/-- Pointwise seven-group BK bound at every terminal labelling. -/
theorem rootSecondSpineEventK_le_prod [Countable V] (π : Sym2 V → unitInterval)
    (k : Fin 15) (T : Fin 7 → V) (u v c' : V) :
    law π (rootSecondSpineEventK k T u v c') ≤
      rootSecondSpineProd π
        (T (lift6 (lift5 (pat k 0)))) (T (lift6 (lift5 (pat k 1))))
        (T (lift6 (lift5 (pat k 2)))) (T (lift6 (lift5 (pat k 3))))
        (T (lift6 (lift5 (pat k 4)))) (T (lift6 5)) (T 6) u v c' := by
  refine (measure_mono (rootSecondSpineEventK_subset_cert k T u v c')).trans ?_
  simpa only [rootSecondSpineProd, jointP, tau] using
    (sevenGroup_le π
      ((isUpperSet_conn _ _).inter (isUpperSet_conn _ _))
      ((isUpperSet_conn _ _).inter (isUpperSet_conn _ _))
      (isUpperSet_conn _ _) (isUpperSet_conn _ _) (isUpperSet_conn _ _)
      (isUpperSet_conn _ _) (isUpperSet_conn _ _))

/-- Source sum order to the root-at-first-joint peel order
`u,t,b1,v,c',b2,b3,b4,s`. -/
def rootSecondSpinePerm : Equiv.Perm (Fin 9) :=
  Equiv.ofBijective ![6, 4, 0, 7, 8, 1, 2, 3, 5] (by decide)

/-- Source sum order to the root-at-`b2` peel order
`v,c',s,u,b1,o,t,b3,b4`. -/
def rootSecondSpineChainPerm : Equiv.Perm (Fin 9) :=
  Equiv.ofBijective ![7, 8, 5, 6, 1, 0, 4, 2, 3] (by decide)

end PercLib.CriticalLRP.SixPoint.MixedSixth
