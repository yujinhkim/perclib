/- Realization and BK factorization for the second-residual-attachment case. -/
module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.ResidualSecond.Defs
public import PercLib.CriticalLRP.Correlation.SixPoint.TwoJointEval.Assembly

/-!
Split-certificate realization and BK

The nine original walks become seven finite edge-disjoint certificates.
Shared edges are retained only internally to a genuine joint group.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal BigOperators
open PercLib.Percolation.Bond
open PercLib.Probability
open PercLib.CriticalLRP.TreeExpansion.FivePoint
open PercLib.CriticalLRP.TreeExpansion

namespace PercLib.CriticalLRP.SixPoint.MixedSixth

open PercLib.CriticalLRP.TreeExpansion.SixPoint
open PercLib.CriticalLRP.TreeExpansion.SevenPoint

variable {V : Type*}

private theorem listDisjoint_of_subset_right {α : Type*} {a b c : List α}
    (h : a.Disjoint b) (hcb : c ⊆ b) : a.Disjoint c := by
  intro x hxa hxc
  exact h hxa (hcb hxc)

private theorem listDisjoint_of_subset_left {α : Type*} {a b c : List α}
    (h : a.Disjoint b) (hca : c ⊆ a) : c.Disjoint b := by
  intro x hxc hxb
  exact h (hca hxc) hxb

private theorem listDisjoint_reverse_left {α : Type*} {a b : List α} :
    a.reverse.Disjoint b ↔ a.Disjoint b := by
  constructor
  · intro h x hx hy
    exact h (List.mem_reverse.mpr hx) hy
  · intro h x hx hy
    exact h (List.mem_reverse.mp hx) hy

set_option maxHeartbeats 800000 in
-- The nine dependent walk types make this one certificate elaboration expensive.
/-- Raw nine-walk form of the two-joint/five-single certificate. -/
theorem cert_of_walks [Countable V] {ω : Config V} {o b1 b2 b3 b4 t s u v w c c' : V}
    (p0 : (openGraph ω).Walk o u) (p1 : (openGraph ω).Walk b1 u)
    (p2 : (openGraph ω).Walk b2 v) (p3 : (openGraph ω).Walk b3 w)
    (p4 : (openGraph ω).Walk b4 w) (s1 : (openGraph ω).Walk u v)
    (s2 : (openGraph ω).Walk v w) (Q : (openGraph ω).Walk t c)
    (Q' : (openGraph ω).Walk s c')
    (h9 : (p0.edges ++ p1.edges ++ p2.edges ++ p3.edges ++ p4.edges ++
      s1.edges ++ s2.edges ++ Q.edges ++ Q'.edges).Nodup)
    (hc : c ∈ p2.support) (hc' : c' ∈ Q.support) :
    ω ∈ SevenGroupEvent (conn o v ∩ conn b1 v) (conn b3 v ∩ conn b4 v)
      (conn b2 c) (conn c v) (conn t c') (conn c' c) (conn s c') := by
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
  have hFeq7 (i : Fin 7) :
      F (Fin.castLE (by decide : 7 ≤ 9) i) =
        (combFam p0 p1 p2 p3 p4 s1 s2 i).edges := by
    fin_cases i <;> simp only [F, Fin.castLE, combFam] <;> rfl
  have hOrig7 : ∀ i k : Fin 7, i ≠ k →
      (combFam p0 p1 p2 p3 p4 s1 s2 i).edges.Disjoint
        (combFam p0 p1 p2 p3 p4 s1 s2 k).edges := by
    intro i k hik
    rw [← hFeq7 i, ← hFeq7 k]
    apply hOrig9
    intro heq
    apply hik
    apply Fin.ext
    exact congrArg (fun z : Fin 9 => z.val) heq
  have hOrig_p2 : ∀ i : Fin 7, i ≠ 2 →
      (combFam p0 p1 p2 p3 p4 s1 s2 i).edges.Disjoint p2.edges := by
    intro i hi
    rw [← hFeq7 i]
    change (F (Fin.castLE (by decide : 7 ≤ 9) i)).Disjoint (F 2)
    apply hOrig9
    intro heq
    apply hi
    apply Fin.ext
    exact congrArg (fun z : Fin 9 => z.val) heq
  have hOrig_Q : ∀ i : Fin 7,
      Q.edges.Disjoint (combFam p0 p1 p2 p3 p4 s1 s2 i).edges := by
    intro i
    rw [← hFeq7 i]
    change (F 7).Disjoint (F (Fin.castLE (by decide : 7 ≤ 9) i))
    apply hOrig9
    intro heq
    have hval : (7 : Fin 9).val = (Fin.castLE (by decide : 7 ≤ 9) i).val :=
      congrArg (fun z : Fin 9 => z.val) heq
    have hi := i.isLt
    change (7 : ℕ) = i.val at hval
    omega
  let A := p2.takeUntil c hc
  let B := p2.dropUntil c hc
  have hAsub : A.edges ⊆ p2.edges := by
    intro e he
    exact SimpleGraph.Walk.edges_takeUntil_subset_edges p2 hc he
  have hBsub : B.edges ⊆ p2.edges := by
    intro e he
    exact SimpleGraph.Walk.edges_dropUntil_subset_edges p2 hc he
  have hP2n : p2.edges.Nodup :=
    (List.nodup_flatten.mp hflat).1 p2.edges (by simp [F])
  have hQn : Q.edges.Nodup :=
    (List.nodup_flatten.mp hflat).1 Q.edges (by simp [F])
  have hAB : A.edges.Disjoint B.edges := by
    have htrail : p2.IsTrail := ⟨hP2n⟩
    exact htrail.disjoint_edges_takeUntil_dropUntil hc
  have hAQ : A.edges.Disjoint Q.edges := by
    apply listDisjoint_of_subset_left _ hAsub
    exact hOrig9 2 7 (by decide)
  have hBQ : B.edges.Disjoint Q.edges := by
    apply listDisjoint_of_subset_left _ hBsub
    exact hOrig9 2 7 (by decide)
  have hfamD := hOrig7
  have e2 : (s2.reverse).edges = s2.edges.reverse := SimpleGraph.Walk.edges_reverse s2
  -- arm `i` against `B` / `A` / `Q`, correctly oriented
  have hAB' : ∀ i : Fin 7, i ≠ 2 → (combFam p0 p1 p2 p3 p4 s1 s2 i).edges.Disjoint A.edges :=
    fun i hi => listDisjoint_of_subset_right (hOrig_p2 i hi) hAsub
  have hBB' : ∀ i : Fin 7, i ≠ 2 → (combFam p0 p1 p2 p3 p4 s1 s2 i).edges.Disjoint B.edges :=
    fun i hi => listDisjoint_of_subset_right (hOrig_p2 i hi) hBsub
  have hQB' : ∀ i : Fin 7, (combFam p0 p1 p2 p3 p4 s1 s2 i).edges.Disjoint Q.edges :=
    fun i => (hOrig_Q i).symm
  -- arm `i` against the *reversed* spine `s2`
  have hs2r : ∀ i : Fin 7, i ≠ 6 →
      (combFam p0 p1 p2 p3 p4 s1 s2 i).edges.Disjoint (s2.reverse).edges := by
    intro i hi
    rw [e2]
    exact twoJoint_listDisjoint_rev (hfamD i 6 hi)
  -- reversed spine against `A`, `B`, `Q`
  have hs2A : (s2.reverse).edges.Disjoint A.edges := by
    rw [e2]
    exact listDisjoint_of_subset_right
      (listDisjoint_reverse_left.mpr (hOrig7 6 2 (by decide))) hAsub
  have hs2B : (s2.reverse).edges.Disjoint B.edges := by
    rw [e2]
    exact listDisjoint_of_subset_right
      (listDisjoint_reverse_left.mpr (hOrig7 6 2 (by decide))) hBsub
  have hQ6 : Q.edges.Disjoint (combFam p0 p1 p2 p3 p4 s1 s2 6).edges := hOrig_Q 6
  have hQ6' : (combFam p0 p1 p2 p3 p4 s1 s2 6).edges.Disjoint Q.edges := hQ6.symm
  have hs2Q : (s2.reverse).edges.Disjoint Q.edges := by
    rw [e2]; exact (twoJoint_listDisjoint_rev hQ6).symm
  -- group 1 pieces against the three singletons
  have h0A : Disjoint (walkEdges (p0.append s1)) (walkEdges A) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges p0 A (hAB' 0 (by decide)),
       disjoint_walkEdges s1 A (hAB' 5 (by decide))⟩
  have h1A : Disjoint (walkEdges (p1.append s1)) (walkEdges A) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges p1 A (hAB' 1 (by decide)),
       disjoint_walkEdges s1 A (hAB' 5 (by decide))⟩
  have h0B : Disjoint (walkEdges (p0.append s1)) (walkEdges B) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges p0 B (hBB' 0 (by decide)),
       disjoint_walkEdges s1 B (hBB' 5 (by decide))⟩
  have h1B : Disjoint (walkEdges (p1.append s1)) (walkEdges B) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges p1 B (hBB' 1 (by decide)),
       disjoint_walkEdges s1 B (hBB' 5 (by decide))⟩
  have h0Q : Disjoint (walkEdges (p0.append s1)) (walkEdges Q) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges p0 Q (hQB' 0),
       disjoint_walkEdges s1 Q (hQB' 5)⟩
  have h1Q : Disjoint (walkEdges (p1.append s1)) (walkEdges Q) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges p1 Q (hQB' 1),
       disjoint_walkEdges s1 Q (hQB' 5)⟩
  -- group 2 pieces against the three singletons
  have h3A : Disjoint (walkEdges (p3.append s2.reverse)) (walkEdges A) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges p3 A (hAB' 3 (by decide)),
       disjoint_walkEdges s2.reverse A hs2A⟩
  have h4A : Disjoint (walkEdges (p4.append s2.reverse)) (walkEdges A) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges p4 A (hAB' 4 (by decide)),
       disjoint_walkEdges s2.reverse A hs2A⟩
  have h3B : Disjoint (walkEdges (p3.append s2.reverse)) (walkEdges B) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges p3 B (hBB' 3 (by decide)),
       disjoint_walkEdges s2.reverse B hs2B⟩
  have h4B : Disjoint (walkEdges (p4.append s2.reverse)) (walkEdges B) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges p4 B (hBB' 4 (by decide)),
       disjoint_walkEdges s2.reverse B hs2B⟩
  have h3Q : Disjoint (walkEdges (p3.append s2.reverse)) (walkEdges Q) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges p3 Q (hQB' 3),
       disjoint_walkEdges s2.reverse Q hs2Q⟩
  have h4Q : Disjoint (walkEdges (p4.append s2.reverse)) (walkEdges Q) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges p4 Q (hQB' 4),
       disjoint_walkEdges s2.reverse Q hs2Q⟩
  -- the two joint groups against each other
  have h03 : p0.edges.Disjoint p3.edges := hfamD 0 3 (by decide)
  have h04 : p0.edges.Disjoint p4.edges := hfamD 0 4 (by decide)
  have h13 : p1.edges.Disjoint p3.edges := hfamD 1 3 (by decide)
  have h14 : p1.edges.Disjoint p4.edges := hfamD 1 4 (by decide)
  have h53 : s1.edges.Disjoint p3.edges := hfamD 5 3 (by decide)
  have h54 : s1.edges.Disjoint p4.edges := hfamD 5 4 (by decide)
  have s03 : p0.edges.Disjoint (s2.reverse).edges := hs2r 0 (by decide)
  have s13 : p1.edges.Disjoint (s2.reverse).edges := hs2r 1 (by decide)
  have s53 : s1.edges.Disjoint (s2.reverse).edges := hs2r 5 (by decide)
  have g00 : Disjoint (walkEdges (p0.append s1)) (walkEdges (p3.append s2.reverse)) :=
    FivePoint.disjoint_append_append p0 s1 p3 s2.reverse h03 s03 h53 s53
  have g01 : Disjoint (walkEdges (p0.append s1)) (walkEdges (p4.append s2.reverse)) :=
    FivePoint.disjoint_append_append p0 s1 p4 s2.reverse h04 s03 h54 s53
  have g10 : Disjoint (walkEdges (p1.append s1)) (walkEdges (p3.append s2.reverse)) :=
    FivePoint.disjoint_append_append p1 s1 p3 s2.reverse h13 s13 h53 s53
  have g11 : Disjoint (walkEdges (p1.append s1)) (walkEdges (p4.append s2.reverse)) :=
    FivePoint.disjoint_append_append p1 s1 p4 s2.reverse h14 s13 h54 s53
  have hW01 : Disjoint (walkEdges (p0.append s1) ∪ walkEdges (p1.append s1))
      (walkEdges (p3.append s2.reverse) ∪ walkEdges (p4.append s2.reverse)) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨g00, g01⟩,
      disjoint_union_right.mpr ⟨g10, g11⟩⟩
  have sub3 : walkEdges (p3.append s2.reverse) ⊆ ω := walkEdges_subset _
  have sub4 : walkEdges (p4.append s2.reverse) ⊆ ω := walkEdges_subset _
  let Q1 := Q.takeUntil c' hc'
  let Q2 := Q.dropUntil c' hc'
  have hQ1sub : walkEdges Q1 ⊆ walkEdges Q := by
    intro e he
    exact SimpleGraph.Walk.edges_takeUntil_subset_edges Q hc' he
  have hQ2sub : walkEdges Q2 ⊆ walkEdges Q := by
    intro e he
    exact SimpleGraph.Walk.edges_dropUntil_subset_edges Q hc' he
  have hQ1Q2 : Disjoint (walkEdges Q1) (walkEdges Q2) := by
    apply disjoint_walkEdges
    have htrail : Q.IsTrail := ⟨hQn⟩
    exact htrail.disjoint_edges_takeUntil_dropUntil hc'
  have h0Q1 : Disjoint (walkEdges (p0.append s1)) (walkEdges Q1) :=
    Set.disjoint_of_subset_right hQ1sub h0Q
  have h0Q2 : Disjoint (walkEdges (p0.append s1)) (walkEdges Q2) :=
    Set.disjoint_of_subset_right hQ2sub h0Q
  have h1Q1 : Disjoint (walkEdges (p1.append s1)) (walkEdges Q1) :=
    Set.disjoint_of_subset_right hQ1sub h1Q
  have h1Q2 : Disjoint (walkEdges (p1.append s1)) (walkEdges Q2) :=
    Set.disjoint_of_subset_right hQ2sub h1Q
  have h3Q1 : Disjoint (walkEdges (p3.append s2.reverse)) (walkEdges Q1) :=
    Set.disjoint_of_subset_right hQ1sub h3Q
  have h3Q2 : Disjoint (walkEdges (p3.append s2.reverse)) (walkEdges Q2) :=
    Set.disjoint_of_subset_right hQ2sub h3Q
  have h4Q1 : Disjoint (walkEdges (p4.append s2.reverse)) (walkEdges Q1) :=
    Set.disjoint_of_subset_right hQ1sub h4Q
  have h4Q2 : Disjoint (walkEdges (p4.append s2.reverse)) (walkEdges Q2) :=
    Set.disjoint_of_subset_right hQ2sub h4Q
  have hAQ1 : Disjoint (walkEdges A) (walkEdges Q1) :=
    Set.disjoint_of_subset_right hQ1sub (disjoint_walkEdges A Q hAQ)
  have hAQ2 : Disjoint (walkEdges A) (walkEdges Q2) :=
    Set.disjoint_of_subset_right hQ2sub (disjoint_walkEdges A Q hAQ)
  have hBQ1 : Disjoint (walkEdges B) (walkEdges Q1) :=
    Set.disjoint_of_subset_right hQ1sub (disjoint_walkEdges B Q hBQ)
  have hBQ2 : Disjoint (walkEdges B) (walkEdges Q2) :=
    Set.disjoint_of_subset_right hQ2sub (disjoint_walkEdges B Q hBQ)
  have hQp0 : Disjoint (walkEdges p0) (walkEdges Q') := by
    apply disjoint_walkEdges
    exact hOrig9 0 8 (by decide)
  have hQp1 : Disjoint (walkEdges p1) (walkEdges Q') := by
    apply disjoint_walkEdges
    exact hOrig9 1 8 (by decide)
  have hQs1 : Disjoint (walkEdges s1) (walkEdges Q') := by
    apply disjoint_walkEdges
    exact hOrig9 5 8 (by decide)
  have hQp3 : Disjoint (walkEdges p3) (walkEdges Q') := by
    apply disjoint_walkEdges
    exact hOrig9 3 8 (by decide)
  have hQp4 : Disjoint (walkEdges p4) (walkEdges Q') := by
    apply disjoint_walkEdges
    exact hOrig9 4 8 (by decide)
  have hQs2 : Disjoint (walkEdges s2.reverse) (walkEdges Q') := by
    apply disjoint_walkEdges
    rw [e2]
    exact listDisjoint_reverse_left.mpr (hOrig9 6 8 (by decide))
  have hQA : Disjoint (walkEdges A) (walkEdges Q') := by
    apply disjoint_walkEdges
    exact listDisjoint_of_subset_left (hOrig9 2 8 (by decide)) hAsub
  have hQB : Disjoint (walkEdges B) (walkEdges Q') := by
    apply disjoint_walkEdges
    exact listDisjoint_of_subset_left (hOrig9 2 8 (by decide)) hBsub
  have hQQ1 : Disjoint (walkEdges Q1) (walkEdges Q') := by
    apply disjoint_walkEdges
    exact listDisjoint_of_subset_left (hOrig9 7 8 (by decide))
      (SimpleGraph.Walk.edges_takeUntil_subset_edges Q hc')
  have hQQ2 : Disjoint (walkEdges Q2) (walkEdges Q') := by
    apply disjoint_walkEdges
    exact listDisjoint_of_subset_left (hOrig9 7 8 (by decide))
      (SimpleGraph.Walk.edges_dropUntil_subset_edges Q hc')
  have h0Q' : Disjoint (walkEdges (p0.append s1)) (walkEdges Q') := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr ⟨hQp0, hQs1⟩
  have h1Q' : Disjoint (walkEdges (p1.append s1)) (walkEdges Q') := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr ⟨hQp1, hQs1⟩
  have h3Q' : Disjoint (walkEdges (p3.append s2.reverse)) (walkEdges Q') := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr ⟨hQp3, hQs2⟩
  have h4Q' : Disjoint (walkEdges (p4.append s2.reverse)) (walkEdges Q') := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr ⟨hQp4, hQs2⟩
  refine ⟨walkEdges (p0.append s1) ∪ walkEdges (p1.append s1),
    walkEdges (p3.append s2.reverse) ∪ walkEdges (p4.append s2.reverse),
    walkEdges A, walkEdges B, walkEdges Q1, walkEdges Q2, walkEdges Q',
    (walkEdges_finite (p0.append s1)).union (walkEdges_finite (p1.append s1)),
    (walkEdges_finite (p3.append s2.reverse)).union (walkEdges_finite (p4.append s2.reverse)),
    walkEdges_finite A, walkEdges_finite B, walkEdges_finite Q1, walkEdges_finite Q2,
    walkEdges_finite Q',
    union_subset (walkEdges_subset (p0.append s1)) (walkEdges_subset (p1.append s1)),
    union_subset sub3 sub4, walkEdges_subset A, walkEdges_subset B,
    walkEdges_subset Q1, walkEdges_subset Q2, walkEdges_subset Q',
    ⟨conn_mono subset_union_left (mem_conn_walkEdges (p0.append s1)),
      conn_mono subset_union_right (mem_conn_walkEdges (p1.append s1))⟩,
    ⟨conn_mono subset_union_left (mem_conn_walkEdges (p3.append s2.reverse)),
      conn_mono subset_union_right (mem_conn_walkEdges (p4.append s2.reverse))⟩,
    mem_conn_walkEdges A, mem_conn_walkEdges B, mem_conn_walkEdges Q1,
    mem_conn_walkEdges Q2, mem_conn_walkEdges Q',
    hW01, disjoint_union_left.mpr ⟨h0A, h1A⟩, disjoint_union_left.mpr ⟨h0B, h1B⟩,
    disjoint_union_left.mpr ⟨h0Q1, h1Q1⟩, disjoint_union_left.mpr ⟨h0Q2, h1Q2⟩,
    disjoint_union_left.mpr ⟨h0Q', h1Q'⟩,
    disjoint_union_left.mpr ⟨h3A, h4A⟩, disjoint_union_left.mpr ⟨h3B, h4B⟩,
    disjoint_union_left.mpr ⟨h3Q1, h4Q1⟩, disjoint_union_left.mpr ⟨h3Q2, h4Q2⟩,
    disjoint_union_left.mpr ⟨h3Q', h4Q'⟩,
    disjoint_walkEdges A B hAB, hAQ1, hAQ2, hQA, hBQ1, hBQ2, hQB,
    hQ1Q2, hQQ1, hQQ2⟩

/-- The identity-labelled first-middle/second-residual shape is contained in a genuine
seven-group certificate: two joint stars and five single arms.  Shared edges are allowed
inside either star, but the seven certificates are pairwise disjoint. -/
theorem residualSecondEvent_subset_cert [Countable V] (o b1 b2 b3 b4 t s v c c' : V) :
    residualSecondEvent ![o,b1,b2,b3,b4,t,s] v c c' ⊆
      SevenGroupEvent (conn o v ∩ conn b1 v) (conn b3 v ∩ conn b4 v)
        (conn b2 c) (conn c v) (conn t c') (conn c' c) (conn s c') := by
  classical
  rintro ω hω
  simp only [residualSecondEvent, Set.mem_iUnion, Set.mem_ofPred_eq] at hω
  obtain ⟨u, w, hω⟩ := hω
  simp only [SevenShape, lift6, lift5] at hω
  have hp : FivePoint.pat (6 : Fin 15) = ![0,1,2,3,4] := by
    rw [← SixPoint.patF_eq]
    rfl
  rw [hp] at hω
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hω
  obtain ⟨p0, p1, p2, p3, p4, s1, s2, Q, Q', h9, hc, hc'⟩ := hω
  change c' ∈ Q.support at hc'
  change c ∈ p2.support at hc
  exact cert_of_walks p0 p1 p2 p3 p4 s1 s2 Q Q' h9 hc hc'


/-- Probability of the actual shape event is bounded by the two-joint/five-single product. -/
theorem residualSecondEvent_le_prod [Countable V] (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s v c c' : V) :
    law π (residualSecondEvent ![o,b1,b2,b3,b4,t,s] v c c') ≤
      residualSecondProd π o b1 b2 b3 b4 t s v c c' := by
  refine (measure_mono (residualSecondEvent_subset_cert o b1 b2 b3 b4 t s v c c')).trans ?_
  simpa only [residualSecondProd, jointP, tau] using
    (sevenGroup_le π ((isUpperSet_conn o v).inter (isUpperSet_conn b1 v))
      ((isUpperSet_conn b3 v).inter (isUpperSet_conn b4 v))
      (isUpperSet_conn b2 c) (isUpperSet_conn c v) (isUpperSet_conn t c')
      (isUpperSet_conn c' c) (isUpperSet_conn s c'))

end PercLib.CriticalLRP.SixPoint.MixedSixth
