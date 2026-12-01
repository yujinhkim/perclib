/-
Accepted and independently rebuilt from Ultramath `smx434dkv`, member `m2`.
Production review base `e6e1939aa3f80ee19b5a921ee9540a6982690476`;
reviewed scratch source `.ultramath/smx434dkv/m2/Defs.lean`.

Second-spine-attachment case of Hutchcroft's Lemma I.4.16 at p = 6, k = 2.
The class is j = 2, i = 6 and does not close the other attachment positions.
-/
module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.ResidualSecond.Main

/-!
# The `j = 2`, `i = 6` mixed-sixth class

The seventh terminal lands on the spine walk `s₂`.  We split that walk at its
landing point, retaining two genuine joint events and five singleton connections.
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

/-- The two-joint/five-single diagram at first split `j = 2` and second split `i = 6`.
The two joint centres are explicit: `v` on the first spine and `c'` on the second. -/
noncomputable def secondSpineProd (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s v c c' : V) : ℝ≥0∞ :=
  jointP π o b1 v * (jointP π b3 b4 c' *
    (tau π b2 c * (tau π c v * (tau π t c * (tau π v c' * tau π s c')))))

/-- Sum the two comb/spine landing positions occurring in the BK diagram. -/
noncomputable def secondSpineSlot (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s : V) : ℝ≥0∞ :=
  ∑' v, ∑' c, ∑' c', secondSpineProd π o b1 b2 b3 b4 t s v c c'

/-- The actual `j = 2`, `i = 6` shape, with arbitrary terminal labelling.
Only the two old comb centres are unioned inside the event. -/
def secondSpineEventK (k : Fin 15) (T : Fin 7 → V) (v c c' : V) : Set (Config V) :=
  ⋃ u : V, ⋃ w : V, {ω : Config V |
    SevenShape (openGraph ω) k 2 6 c c' u v w T}

/-- The identity-labelled (`k = 6`) second-spine event. -/
def secondSpineEvent (T : Fin 7 → V) (v c c' : V) : Set (Config V) :=
  secondSpineEventK 6 T v c c'

/-- Full non-vacuity: all physical vertices and all nine walks may collapse. -/
theorem secondSpineEvent_collapsed [Countable V] (a : V) :
    (∅ : Config V) ∈ secondSpineEvent (fun _ : Fin 7 => a) a a a := by
  refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨a, ?_⟩⟩
  refine ⟨.nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil, ?_, ?_, ?_⟩
  · simp
  · exact SimpleGraph.Walk.start_mem_support _
  · exact SimpleGraph.Walk.start_mem_support _

private theorem secondSpine_subset_right {α : Type*} {a b c : List α}
    (h : a.Disjoint b) (hcb : c ⊆ b) : a.Disjoint c := by
  intro x hxa hxc
  exact h hxa (hcb hxc)

private theorem secondSpine_subset_left {α : Type*} {a b c : List α}
    (h : a.Disjoint b) (hca : c ⊆ a) : c.Disjoint b := by
  intro x hxc hxb
  exact h (hca hxc) hxb

private theorem secondSpine_reverse_left {α : Type*} {a b : List α}
    (h : a.Disjoint b) : a.reverse.Disjoint b := by
  intro x hxa hxb
  exact h (List.mem_reverse.mp hxa) hxb

set_option maxHeartbeats 800000 in
-- The nine dependent walk types make this certificate elaboration expensive.
/-- Raw nine-walk certificate for the new second-spine split. -/
theorem secondSpine_cert_of_walks [Countable V] {ω : Config V}
    {o b1 b2 b3 b4 t s u v w c c' : V}
    (p0 : (openGraph ω).Walk o u) (p1 : (openGraph ω).Walk b1 u)
    (p2 : (openGraph ω).Walk b2 v) (p3 : (openGraph ω).Walk b3 w)
    (p4 : (openGraph ω).Walk b4 w) (s1 : (openGraph ω).Walk u v)
    (s2 : (openGraph ω).Walk v w) (Q : (openGraph ω).Walk t c)
    (Q' : (openGraph ω).Walk s c')
    (h9 : (p0.edges ++ p1.edges ++ p2.edges ++ p3.edges ++ p4.edges ++
      s1.edges ++ s2.edges ++ Q.edges ++ Q'.edges).Nodup)
    (hc : c ∈ p2.support) (hc' : c' ∈ s2.support) :
    ω ∈ SevenGroupEvent (conn o v ∩ conn b1 v) (conn b3 c' ∩ conn b4 c')
      (conn b2 c) (conn c v) (conn t c) (conn v c') (conn s c') := by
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
  let C := s2.takeUntil c' hc'
  let D := s2.dropUntil c' hc'
  have hAsub : A.edges ⊆ p2.edges :=
    fun _ he => SimpleGraph.Walk.edges_takeUntil_subset_edges p2 hc he
  have hBsub : B.edges ⊆ p2.edges :=
    fun _ he => SimpleGraph.Walk.edges_dropUntil_subset_edges p2 hc he
  have hCsub : C.edges ⊆ s2.edges :=
    fun _ he => SimpleGraph.Walk.edges_takeUntil_subset_edges s2 hc' he
  have hDsub : D.edges ⊆ s2.edges :=
    fun _ he => SimpleGraph.Walk.edges_dropUntil_subset_edges s2 hc' he
  have hP2n : p2.edges.Nodup := (List.nodup_flatten.mp hflat).1 p2.edges (by simp [F])
  have hS2n : s2.edges.Nodup := (List.nodup_flatten.mp hflat).1 s2.edges (by simp [F])
  have hAB : A.edges.Disjoint B.edges := by
    exact (show p2.IsTrail from ⟨hP2n⟩).disjoint_edges_takeUntil_dropUntil hc
  have hCD : C.edges.Disjoint D.edges := by
    exact (show s2.IsTrail from ⟨hS2n⟩).disjoint_edges_takeUntil_dropUntil hc'
  have eD : D.reverse.edges = D.edges.reverse := SimpleGraph.Walk.edges_reverse D
  have h02 : p0.edges.Disjoint p2.edges := hOrig9 0 2 (by decide)
  have h12 : p1.edges.Disjoint p2.edges := hOrig9 1 2 (by decide)
  have h52 : s1.edges.Disjoint p2.edges := hOrig9 5 2 (by decide)
  have h07 : p0.edges.Disjoint Q.edges := hOrig9 0 7 (by decide)
  have h17 : p1.edges.Disjoint Q.edges := hOrig9 1 7 (by decide)
  have h57 : s1.edges.Disjoint Q.edges := hOrig9 5 7 (by decide)
  have h08 : p0.edges.Disjoint Q'.edges := hOrig9 0 8 (by decide)
  have h18 : p1.edges.Disjoint Q'.edges := hOrig9 1 8 (by decide)
  have h58 : s1.edges.Disjoint Q'.edges := hOrig9 5 8 (by decide)
  have h06 : p0.edges.Disjoint s2.edges := hOrig9 0 6 (by decide)
  have h16 : p1.edges.Disjoint s2.edges := hOrig9 1 6 (by decide)
  have h56 : s1.edges.Disjoint s2.edges := hOrig9 5 6 (by decide)
  have h0Dr : p0.edges.Disjoint D.reverse.edges := by
    rw [eD]; exact twoJoint_listDisjoint_rev (secondSpine_subset_right h06 hDsub)
  have h1Dr : p1.edges.Disjoint D.reverse.edges := by
    rw [eD]; exact twoJoint_listDisjoint_rev (secondSpine_subset_right h16 hDsub)
  have h5Dr : s1.edges.Disjoint D.reverse.edges := by
    rw [eD]; exact twoJoint_listDisjoint_rev (secondSpine_subset_right h56 hDsub)
  have h03 : p0.edges.Disjoint p3.edges := hOrig9 0 3 (by decide)
  have h04 : p0.edges.Disjoint p4.edges := hOrig9 0 4 (by decide)
  have h13 : p1.edges.Disjoint p3.edges := hOrig9 1 3 (by decide)
  have h14 : p1.edges.Disjoint p4.edges := hOrig9 1 4 (by decide)
  have h53 : s1.edges.Disjoint p3.edges := hOrig9 5 3 (by decide)
  have h54 : s1.edges.Disjoint p4.edges := hOrig9 5 4 (by decide)
  have g00 : Disjoint (walkEdges (p0.append s1)) (walkEdges (p3.append D.reverse)) :=
    FivePoint.disjoint_append_append p0 s1 p3 D.reverse h03 h0Dr h53 h5Dr
  have g01 : Disjoint (walkEdges (p0.append s1)) (walkEdges (p4.append D.reverse)) :=
    FivePoint.disjoint_append_append p0 s1 p4 D.reverse h04 h0Dr h54 h5Dr
  have g10 : Disjoint (walkEdges (p1.append s1)) (walkEdges (p3.append D.reverse)) :=
    FivePoint.disjoint_append_append p1 s1 p3 D.reverse h13 h1Dr h53 h5Dr
  have g11 : Disjoint (walkEdges (p1.append s1)) (walkEdges (p4.append D.reverse)) :=
    FivePoint.disjoint_append_append p1 s1 p4 D.reverse h14 h1Dr h54 h5Dr
  have hW01 : Disjoint (walkEdges (p0.append s1) ∪ walkEdges (p1.append s1))
      (walkEdges (p3.append D.reverse) ∪ walkEdges (p4.append D.reverse)) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨g00, g01⟩,
      disjoint_union_right.mpr ⟨g10, g11⟩⟩
  have h0A : Disjoint (walkEdges (p0.append s1)) (walkEdges A) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges p0 A (secondSpine_subset_right h02 hAsub),
       disjoint_walkEdges s1 A (secondSpine_subset_right h52 hAsub)⟩
  have h1A : Disjoint (walkEdges (p1.append s1)) (walkEdges A) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges p1 A (secondSpine_subset_right h12 hAsub),
       disjoint_walkEdges s1 A (secondSpine_subset_right h52 hAsub)⟩
  have h0B : Disjoint (walkEdges (p0.append s1)) (walkEdges B) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges p0 B (secondSpine_subset_right h02 hBsub),
       disjoint_walkEdges s1 B (secondSpine_subset_right h52 hBsub)⟩
  have h1B : Disjoint (walkEdges (p1.append s1)) (walkEdges B) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges p1 B (secondSpine_subset_right h12 hBsub),
       disjoint_walkEdges s1 B (secondSpine_subset_right h52 hBsub)⟩
  have h0Q : Disjoint (walkEdges (p0.append s1)) (walkEdges Q) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr ⟨disjoint_walkEdges p0 Q h07, disjoint_walkEdges s1 Q h57⟩
  have h1Q : Disjoint (walkEdges (p1.append s1)) (walkEdges Q) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr ⟨disjoint_walkEdges p1 Q h17, disjoint_walkEdges s1 Q h57⟩
  have h0C : Disjoint (walkEdges (p0.append s1)) (walkEdges C) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges p0 C (secondSpine_subset_right h06 hCsub),
       disjoint_walkEdges s1 C (secondSpine_subset_right h56 hCsub)⟩
  have h1C : Disjoint (walkEdges (p1.append s1)) (walkEdges C) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges p1 C (secondSpine_subset_right h16 hCsub),
       disjoint_walkEdges s1 C (secondSpine_subset_right h56 hCsub)⟩
  have h0Q' : Disjoint (walkEdges (p0.append s1)) (walkEdges Q') := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr ⟨disjoint_walkEdges p0 Q' h08, disjoint_walkEdges s1 Q' h58⟩
  have h1Q' : Disjoint (walkEdges (p1.append s1)) (walkEdges Q') := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr ⟨disjoint_walkEdges p1 Q' h18, disjoint_walkEdges s1 Q' h58⟩
  have h32 : p3.edges.Disjoint p2.edges := hOrig9 3 2 (by decide)
  have h42 : p4.edges.Disjoint p2.edges := hOrig9 4 2 (by decide)
  have h62 : s2.edges.Disjoint p2.edges := hOrig9 6 2 (by decide)
  have hDA : D.reverse.edges.Disjoint A.edges := by
    rw [eD]
    exact secondSpine_reverse_left
      (secondSpine_subset_right (secondSpine_subset_left h62 hDsub) hAsub)
  have hDB : D.reverse.edges.Disjoint B.edges := by
    rw [eD]
    exact secondSpine_reverse_left
      (secondSpine_subset_right (secondSpine_subset_left h62 hDsub) hBsub)
  have h3A : Disjoint (walkEdges (p3.append D.reverse)) (walkEdges A) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges p3 A (secondSpine_subset_right h32 hAsub),
       disjoint_walkEdges D.reverse A hDA⟩
  have h4A : Disjoint (walkEdges (p4.append D.reverse)) (walkEdges A) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges p4 A (secondSpine_subset_right h42 hAsub),
       disjoint_walkEdges D.reverse A hDA⟩
  have h3B : Disjoint (walkEdges (p3.append D.reverse)) (walkEdges B) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges p3 B (secondSpine_subset_right h32 hBsub),
       disjoint_walkEdges D.reverse B hDB⟩
  have h4B : Disjoint (walkEdges (p4.append D.reverse)) (walkEdges B) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges p4 B (secondSpine_subset_right h42 hBsub),
       disjoint_walkEdges D.reverse B hDB⟩
  have h37 : p3.edges.Disjoint Q.edges := hOrig9 3 7 (by decide)
  have h47 : p4.edges.Disjoint Q.edges := hOrig9 4 7 (by decide)
  have h67 : s2.edges.Disjoint Q.edges := hOrig9 6 7 (by decide)
  have hDQ : D.reverse.edges.Disjoint Q.edges := by
    rw [eD]
    exact secondSpine_reverse_left (secondSpine_subset_left h67 hDsub)
  have h3Q : Disjoint (walkEdges (p3.append D.reverse)) (walkEdges Q) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr ⟨disjoint_walkEdges p3 Q h37, disjoint_walkEdges D.reverse Q hDQ⟩
  have h4Q : Disjoint (walkEdges (p4.append D.reverse)) (walkEdges Q) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr ⟨disjoint_walkEdges p4 Q h47, disjoint_walkEdges D.reverse Q hDQ⟩
  have h36 : p3.edges.Disjoint s2.edges := hOrig9 3 6 (by decide)
  have h46 : p4.edges.Disjoint s2.edges := hOrig9 4 6 (by decide)
  have hDC : D.reverse.edges.Disjoint C.edges := by
    rw [eD]
    exact secondSpine_reverse_left hCD.symm
  have h3C : Disjoint (walkEdges (p3.append D.reverse)) (walkEdges C) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges p3 C (secondSpine_subset_right h36 hCsub),
       disjoint_walkEdges D.reverse C hDC⟩
  have h4C : Disjoint (walkEdges (p4.append D.reverse)) (walkEdges C) := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges p4 C (secondSpine_subset_right h46 hCsub),
       disjoint_walkEdges D.reverse C hDC⟩
  have h38 : p3.edges.Disjoint Q'.edges := hOrig9 3 8 (by decide)
  have h48 : p4.edges.Disjoint Q'.edges := hOrig9 4 8 (by decide)
  have h68 : s2.edges.Disjoint Q'.edges := hOrig9 6 8 (by decide)
  have hDQ' : D.reverse.edges.Disjoint Q'.edges := by
    rw [eD]
    exact secondSpine_reverse_left (secondSpine_subset_left h68 hDsub)
  have h3Q' : Disjoint (walkEdges (p3.append D.reverse)) (walkEdges Q') := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges p3 Q' h38, disjoint_walkEdges D.reverse Q' hDQ'⟩
  have h4Q' : Disjoint (walkEdges (p4.append D.reverse)) (walkEdges Q') := by
    rw [walkEdges_append]
    exact disjoint_union_left.mpr
      ⟨disjoint_walkEdges p4 Q' h48, disjoint_walkEdges D.reverse Q' hDQ'⟩
  have hAQ : Disjoint (walkEdges A) (walkEdges Q) :=
    disjoint_walkEdges A Q (secondSpine_subset_left (hOrig9 2 7 (by decide)) hAsub)
  have hAC : Disjoint (walkEdges A) (walkEdges C) :=
    disjoint_walkEdges A C (secondSpine_subset_left
      (secondSpine_subset_right (hOrig9 2 6 (by decide)) hCsub) hAsub)
  have hAQ' : Disjoint (walkEdges A) (walkEdges Q') :=
    disjoint_walkEdges A Q' (secondSpine_subset_left (hOrig9 2 8 (by decide)) hAsub)
  have hBQ : Disjoint (walkEdges B) (walkEdges Q) :=
    disjoint_walkEdges B Q (secondSpine_subset_left (hOrig9 2 7 (by decide)) hBsub)
  have hBC : Disjoint (walkEdges B) (walkEdges C) :=
    disjoint_walkEdges B C (secondSpine_subset_left
      (secondSpine_subset_right (hOrig9 2 6 (by decide)) hCsub) hBsub)
  have hBQ' : Disjoint (walkEdges B) (walkEdges Q') :=
    disjoint_walkEdges B Q' (secondSpine_subset_left (hOrig9 2 8 (by decide)) hBsub)
  have hQC : Disjoint (walkEdges Q) (walkEdges C) :=
    disjoint_walkEdges Q C (secondSpine_subset_right (hOrig9 7 6 (by decide)) hCsub)
  have hCQ' : Disjoint (walkEdges C) (walkEdges Q') :=
    disjoint_walkEdges C Q' (secondSpine_subset_left (hOrig9 6 8 (by decide)) hCsub)
  refine ⟨walkEdges (p0.append s1) ∪ walkEdges (p1.append s1),
    walkEdges (p3.append D.reverse) ∪ walkEdges (p4.append D.reverse),
    walkEdges A, walkEdges B, walkEdges Q, walkEdges C, walkEdges Q',
    (walkEdges_finite (p0.append s1)).union (walkEdges_finite (p1.append s1)),
    (walkEdges_finite (p3.append D.reverse)).union (walkEdges_finite (p4.append D.reverse)),
    walkEdges_finite A, walkEdges_finite B, walkEdges_finite Q, walkEdges_finite C,
    walkEdges_finite Q',
    union_subset (walkEdges_subset (p0.append s1)) (walkEdges_subset (p1.append s1)),
    union_subset (walkEdges_subset (p3.append D.reverse)) (walkEdges_subset (p4.append D.reverse)),
    walkEdges_subset A, walkEdges_subset B, walkEdges_subset Q, walkEdges_subset C,
    walkEdges_subset Q',
    ⟨conn_mono subset_union_left (mem_conn_walkEdges (p0.append s1)),
      conn_mono subset_union_right (mem_conn_walkEdges (p1.append s1))⟩,
    ⟨conn_mono subset_union_left (mem_conn_walkEdges (p3.append D.reverse)),
      conn_mono subset_union_right (mem_conn_walkEdges (p4.append D.reverse))⟩,
    mem_conn_walkEdges A, mem_conn_walkEdges B, mem_conn_walkEdges Q,
    mem_conn_walkEdges C, mem_conn_walkEdges Q',
    hW01, disjoint_union_left.mpr ⟨h0A, h1A⟩, disjoint_union_left.mpr ⟨h0B, h1B⟩,
    disjoint_union_left.mpr ⟨h0Q, h1Q⟩, disjoint_union_left.mpr ⟨h0C, h1C⟩,
    disjoint_union_left.mpr ⟨h0Q', h1Q'⟩,
    disjoint_union_left.mpr ⟨h3A, h4A⟩, disjoint_union_left.mpr ⟨h3B, h4B⟩,
    disjoint_union_left.mpr ⟨h3Q, h4Q⟩, disjoint_union_left.mpr ⟨h3C, h4C⟩,
    disjoint_union_left.mpr ⟨h3Q', h4Q'⟩,
    disjoint_walkEdges A B hAB, hAQ, hAC, hAQ', hBQ, hBC, hBQ',
    hQC, (disjoint_walkEdges Q Q' (hOrig9 7 8 (by decide))), hCQ'⟩

/-- Event realization for every one of the fifteen terminal labellings. -/
theorem secondSpineEventK_subset_cert [Countable V] (k : Fin 15) (T : Fin 7 → V)
    (v c c' : V) :
    secondSpineEventK k T v c c' ⊆
      SevenGroupEvent
        (conn (T (lift6 (lift5 (pat k 0)))) v ∩ conn (T (lift6 (lift5 (pat k 1)))) v)
        (conn (T (lift6 (lift5 (pat k 3)))) c' ∩ conn (T (lift6 (lift5 (pat k 4)))) c')
        (conn (T (lift6 (lift5 (pat k 2)))) c) (conn c v)
        (conn (T (lift6 5)) c) (conn v c') (conn (T 6) c') := by
  intro ω hω
  simp only [secondSpineEventK, Set.mem_iUnion, Set.mem_ofPred_eq, SevenShape] at hω
  obtain ⟨u, w, p0, p1, p2, p3, p4, s1, s2, Q, Q', h9, hc, hc'⟩ := hω
  change c' ∈ s2.support at hc'
  change c ∈ p2.support at hc
  exact secondSpine_cert_of_walks p0 p1 p2 p3 p4 s1 s2 Q Q' h9 hc hc'

/-- Pointwise BK bound at any terminal labelling. -/
theorem secondSpineEventK_le_prod [Countable V] (π : Sym2 V → unitInterval)
    (k : Fin 15) (T : Fin 7 → V) (v c c' : V) :
    law π (secondSpineEventK k T v c c') ≤
      secondSpineProd π
        (T (lift6 (lift5 (pat k 0)))) (T (lift6 (lift5 (pat k 1))))
        (T (lift6 (lift5 (pat k 2)))) (T (lift6 (lift5 (pat k 3))))
        (T (lift6 (lift5 (pat k 4)))) (T (lift6 5)) (T 6) v c c' := by
  refine (measure_mono (secondSpineEventK_subset_cert k T v c c')).trans ?_
  simpa only [secondSpineProd, jointP, tau] using
    (sevenGroup_le π
      ((isUpperSet_conn _ _).inter (isUpperSet_conn _ _))
      ((isUpperSet_conn _ _).inter (isUpperSet_conn _ _))
      (isUpperSet_conn _ _) (isUpperSet_conn _ _) (isUpperSet_conn _ _)
      (isUpperSet_conn _ _) (isUpperSet_conn _ _))

/-- Source terminal order to the root-joint peel order
`v,b1,c,c',b3,b4,b2,t,s`. -/
def secondSpinePerm : Equiv.Perm (Fin 9) :=
  Equiv.ofBijective ![6, 0, 7, 8, 2, 3, 1, 4, 5] (by decide)

/-- Source terminal order to the root-on-residual-chain peel order
`c,v,b0,b1,c',b3,b4,t,s`. -/
def secondSpineChainPerm : Equiv.Perm (Fin 9) :=
  Equiv.ofBijective ![7, 6, 0, 1, 8, 2, 3, 4, 5] (by decide)

/-- Exact peel at a root on the first joint. -/
theorem secondSpineSlot_peel [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (o : V) :
    (∑' v, ∑' b1, ∑' c, ∑' c', ∑' b3, ∑' b4, ∑' b2, ∑' t, ∑' s,
        secondSpineProd π o b1 b2 b3 b4 t s v c c') =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  classical
  set X : ℝ≥0∞ := ∑' x, tau π 0 x with hX
  have hs : ∀ v b1 c c' b3 b4 b2 t : V,
      (∑' s, secondSpineProd π o b1 b2 b3 b4 t s v c c') =
        jointP π o b1 v * (jointP π b3 b4 c' *
          (tau π b2 c * (tau π c v * (tau π t c * (tau π v c' * X))))) := by
    intro v b1 c c' b3 b4 b2 t
    rw [show (∑' s, secondSpineProd π o b1 b2 b3 b4 t s v c c') =
        ∑' s, (jointP π o b1 v * (jointP π b3 b4 c' *
          (tau π b2 c * (tau π c v * (tau π t c * tau π v c'))))) * tau π s c' from
      tsum_congr fun s => by simp only [secondSpineProd]; ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq c', ← hX]
    ring
  have ht : ∀ v b1 c c' b3 b4 b2 : V,
      (∑' t, jointP π o b1 v * (jointP π b3 b4 c' *
          (tau π b2 c * (tau π c v * (tau π t c * (tau π v c' * X)))))) =
        jointP π o b1 v * (jointP π b3 b4 c' *
          (tau π b2 c * (tau π c v * (tau π v c' * X ^ 2)))) := by
    intro v b1 c c' b3 b4 b2
    rw [show (∑' t, jointP π o b1 v * (jointP π b3 b4 c' *
        (tau π b2 c * (tau π c v * (tau π t c * (tau π v c' * X)))))) =
        ∑' t, (jointP π o b1 v * (jointP π b3 b4 c' *
          (tau π b2 c * (tau π c v * (tau π v c' * X))))) * tau π t c from
      tsum_congr fun t => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq c, ← hX]
    ring
  have hb2 : ∀ v b1 c c' b3 b4 : V,
      (∑' b2, jointP π o b1 v * (jointP π b3 b4 c' *
          (tau π b2 c * (tau π c v * (tau π v c' * X ^ 2))))) =
        jointP π o b1 v * (jointP π b3 b4 c' *
          (tau π c v * (tau π v c' * X ^ 3))) := by
    intro v b1 c c' b3 b4
    rw [show (∑' b2, jointP π o b1 v * (jointP π b3 b4 c' *
        (tau π b2 c * (tau π c v * (tau π v c' * X ^ 2))))) =
        ∑' b2, (jointP π o b1 v * (jointP π b3 b4 c' *
          (tau π c v * (tau π v c' * X ^ 2)))) * tau π b2 c from
      tsum_congr fun b2 => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq c, ← hX]
    ring
  have hb34 : ∀ v b1 c c' : V,
      (∑' b3, ∑' b4, jointP π o b1 v * (jointP π b3 b4 c' *
          (tau π c v * (tau π v c' * X ^ 3)))) =
        jointP π o b1 v * (secondMoment π 0 * (tau π c v * (tau π v c' * X ^ 3))) := by
    intro v b1 c c'
    rw [show (∑' b3, ∑' b4, jointP π o b1 v * (jointP π b3 b4 c' *
        (tau π c v * (tau π v c' * X ^ 3)))) =
        ∑' b3, ∑' b4, (jointP π o b1 v * (tau π c v * (tau π v c' * X ^ 3))) *
          jointP π b3 b4 c' from
      tsum_congr fun b3 => tsum_congr fun b4 => by ring]
    simp only [ENNReal.tsum_mul_left]
    rw [← secondMoment_eq π c', secondMoment_root_independent π hq c']
    ring
  have hc' : ∀ v b1 c : V,
      (∑' c', jointP π o b1 v * (secondMoment π 0 *
          (tau π c v * (tau π v c' * X ^ 3)))) =
        jointP π o b1 v * (secondMoment π 0 * (tau π c v * X ^ 4)) := by
    intro v b1 c
    rw [show (∑' c', jointP π o b1 v * (secondMoment π 0 *
        (tau π c v * (tau π v c' * X ^ 3)))) =
        ∑' c', (jointP π o b1 v * (secondMoment π 0 * (tau π c v * X ^ 3))) *
          tau π v c' from tsum_congr fun c' => by ring]
    rw [ENNReal.tsum_mul_left, tau_row π hq v, ← hX]
    ring
  have hc : ∀ v b1 : V,
      (∑' c, jointP π o b1 v * (secondMoment π 0 * (tau π c v * X ^ 4))) =
        jointP π o b1 v * (secondMoment π 0 * X ^ 5) := by
    intro v b1
    rw [show (∑' c, jointP π o b1 v * (secondMoment π 0 * (tau π c v * X ^ 4))) =
        ∑' c, (jointP π o b1 v * (secondMoment π 0 * X ^ 4)) * tau π c v from
      tsum_congr fun c => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq v, ← hX]
    ring
  have hb1v : (∑' v, ∑' b1, jointP π o b1 v * (secondMoment π 0 * X ^ 5)) =
      secondMoment π 0 * (secondMoment π 0 * X ^ 5) := by
    rw [show (∑' v, ∑' b1, jointP π o b1 v * (secondMoment π 0 * X ^ 5)) =
        ∑' v, ∑' b1, (secondMoment π 0 * X ^ 5) * jointP π o b1 v from
      tsum_congr fun v => tsum_congr fun b1 => by ring]
    simp only [ENNReal.tsum_mul_left]
    rw [show (∑' v, ∑' b1, jointP π o b1 v) = secondMoment π 0 from
      tsum_jointP_centre π hq o]
    ring
  rw [tsum_congr fun v => tsum_congr fun b1 => tsum_congr fun c => tsum_congr fun c' =>
      tsum_congr fun b3 => tsum_congr fun b4 => tsum_congr fun b2 => tsum_congr fun t =>
        hs v b1 c c' b3 b4 b2 t]
  rw [tsum_congr fun v => tsum_congr fun b1 => tsum_congr fun c => tsum_congr fun c' =>
      tsum_congr fun b3 => tsum_congr fun b4 => tsum_congr fun b2 => ht v b1 c c' b3 b4 b2]
  rw [tsum_congr fun v => tsum_congr fun b1 => tsum_congr fun c => tsum_congr fun c' =>
      tsum_congr fun b3 => tsum_congr fun b4 => hb2 v b1 c c' b3 b4]
  rw [tsum_congr fun v => tsum_congr fun b1 => tsum_congr fun c => tsum_congr fun c' =>
      hb34 v b1 c c']
  rw [tsum_congr fun v => tsum_congr fun b1 => tsum_congr fun c => hc' v b1 c]
  rw [tsum_congr fun v => tsum_congr fun b1 => hc v b1]
  rw [hb1v]
  ring

set_option maxHeartbeats 800000 in
-- Definitional reduction of the explicit nine-coordinate permutation is expensive.
/-- The source-order free-terminal sum at a root on the first joint. -/
theorem secondSpineSlot_tsum [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (o : V) :
    (∑' b1, ∑' b2, ∑' b3, ∑' b4, ∑' t, ∑' s,
      secondSpineSlot π o b1 b2 b3 b4 t s) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  refine Eq.trans ?_ (secondSpineSlot_peel π hq o)
  simp only [secondSpineSlot]
  exact tsum_nine_perm secondSpinePerm
    (H := fun y0 y1 y2 y3 y4 y5 y6 y7 y8 =>
      secondSpineProd π o y1 y6 y4 y5 y7 y8 y0 y2 y3)

/-- Exact peel when the root is on the residual chain. -/
theorem secondSpineSlot_peel_chain [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (r : V) :
    (∑' c, ∑' v, ∑' b0, ∑' b1, ∑' c', ∑' b3, ∑' b4, ∑' t, ∑' s,
        secondSpineProd π b0 b1 r b3 b4 t s v c c') =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  classical
  set X : ℝ≥0∞ := ∑' x, tau π 0 x with hX
  have hs : ∀ c v b0 b1 c' b3 b4 t : V,
      (∑' s, secondSpineProd π b0 b1 r b3 b4 t s v c c') =
        jointP π b0 b1 v * (jointP π b3 b4 c' *
          (tau π r c * (tau π c v * (tau π t c * (tau π v c' * X))))) := by
    intro c v b0 b1 c' b3 b4 t
    rw [show (∑' s, secondSpineProd π b0 b1 r b3 b4 t s v c c') =
        ∑' s, (jointP π b0 b1 v * (jointP π b3 b4 c' *
          (tau π r c * (tau π c v * (tau π t c * tau π v c'))))) * tau π s c' from
      tsum_congr fun s => by simp only [secondSpineProd]; ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq c', ← hX]
    ring
  have ht : ∀ c v b0 b1 c' b3 b4 : V,
      (∑' t, jointP π b0 b1 v * (jointP π b3 b4 c' *
          (tau π r c * (tau π c v * (tau π t c * (tau π v c' * X)))))) =
        jointP π b0 b1 v * (jointP π b3 b4 c' *
          (tau π r c * (tau π c v * (tau π v c' * X ^ 2)))) := by
    intro c v b0 b1 c' b3 b4
    rw [show (∑' t, jointP π b0 b1 v * (jointP π b3 b4 c' *
        (tau π r c * (tau π c v * (tau π t c * (tau π v c' * X)))))) =
        ∑' t, (jointP π b0 b1 v * (jointP π b3 b4 c' *
          (tau π r c * (tau π c v * (tau π v c' * X))))) * tau π t c from
      tsum_congr fun t => by ring]
    rw [ENNReal.tsum_mul_left, tau_col π hq c, ← hX]
    ring
  have hb34 : ∀ c v b0 b1 c' : V,
      (∑' b3, ∑' b4, jointP π b0 b1 v * (jointP π b3 b4 c' *
          (tau π r c * (tau π c v * (tau π v c' * X ^ 2))))) =
        jointP π b0 b1 v * (secondMoment π 0 *
          (tau π r c * (tau π c v * (tau π v c' * X ^ 2)))) := by
    intro c v b0 b1 c'
    rw [show (∑' b3, ∑' b4, jointP π b0 b1 v * (jointP π b3 b4 c' *
        (tau π r c * (tau π c v * (tau π v c' * X ^ 2))))) =
        ∑' b3, ∑' b4, (jointP π b0 b1 v *
          (tau π r c * (tau π c v * (tau π v c' * X ^ 2)))) * jointP π b3 b4 c' from
      tsum_congr fun b3 => tsum_congr fun b4 => by ring]
    simp only [ENNReal.tsum_mul_left]
    rw [← secondMoment_eq π c', secondMoment_root_independent π hq c']
    ring
  have hc' : ∀ c v b0 b1 : V,
      (∑' c', jointP π b0 b1 v * (secondMoment π 0 *
          (tau π r c * (tau π c v * (tau π v c' * X ^ 2))))) =
        jointP π b0 b1 v * (secondMoment π 0 * (tau π r c * (tau π c v * X ^ 3))) := by
    intro c v b0 b1
    rw [show (∑' c', jointP π b0 b1 v * (secondMoment π 0 *
        (tau π r c * (tau π c v * (tau π v c' * X ^ 2))))) =
        ∑' c', (jointP π b0 b1 v * (secondMoment π 0 *
          (tau π r c * (tau π c v * X ^ 2)))) * tau π v c' from
      tsum_congr fun c' => by ring]
    rw [ENNReal.tsum_mul_left, tau_row π hq v, ← hX]
    ring
  have hb01 : ∀ c v : V,
      (∑' b0, ∑' b1, jointP π b0 b1 v * (secondMoment π 0 *
          (tau π r c * (tau π c v * X ^ 3)))) =
        secondMoment π 0 * (secondMoment π 0 * (tau π r c * (tau π c v * X ^ 3))) := by
    intro c v
    rw [show (∑' b0, ∑' b1, jointP π b0 b1 v * (secondMoment π 0 *
        (tau π r c * (tau π c v * X ^ 3)))) =
        ∑' b0, ∑' b1, (secondMoment π 0 * (tau π r c * (tau π c v * X ^ 3))) *
          jointP π b0 b1 v from
      tsum_congr fun b0 => tsum_congr fun b1 => by ring]
    simp only [ENNReal.tsum_mul_left]
    rw [← secondMoment_eq π v, secondMoment_root_independent π hq v]
    ring
  have hv : ∀ c : V,
      (∑' v, secondMoment π 0 * (secondMoment π 0 * (tau π r c * (tau π c v * X ^ 3)))) =
        secondMoment π 0 * (secondMoment π 0 * (tau π r c * X ^ 4)) := by
    intro c
    rw [show (∑' v, secondMoment π 0 * (secondMoment π 0 *
        (tau π r c * (tau π c v * X ^ 3)))) =
        ∑' v, (secondMoment π 0 * (secondMoment π 0 * (tau π r c * X ^ 3))) * tau π c v from
      tsum_congr fun v => by ring]
    rw [ENNReal.tsum_mul_left, tau_row π hq c, ← hX]
    ring
  have hcr : (∑' c, secondMoment π 0 * (secondMoment π 0 * (tau π r c * X ^ 4))) =
      secondMoment π 0 * (secondMoment π 0 * X ^ 5) := by
    rw [show (∑' c, secondMoment π 0 * (secondMoment π 0 * (tau π r c * X ^ 4))) =
        ∑' c, (secondMoment π 0 * (secondMoment π 0 * X ^ 4)) * tau π r c from
      tsum_congr fun c => by ring]
    rw [ENNReal.tsum_mul_left, tau_row π hq r, ← hX]
    ring
  rw [tsum_congr fun c => tsum_congr fun v => tsum_congr fun b0 => tsum_congr fun b1 =>
      tsum_congr fun c' => tsum_congr fun b3 => tsum_congr fun b4 => tsum_congr fun t =>
        hs c v b0 b1 c' b3 b4 t]
  rw [tsum_congr fun c => tsum_congr fun v => tsum_congr fun b0 => tsum_congr fun b1 =>
      tsum_congr fun c' => tsum_congr fun b3 => tsum_congr fun b4 => ht c v b0 b1 c' b3 b4]
  rw [tsum_congr fun c => tsum_congr fun v => tsum_congr fun b0 => tsum_congr fun b1 =>
      tsum_congr fun c' => hb34 c v b0 b1 c']
  rw [tsum_congr fun c => tsum_congr fun v => tsum_congr fun b0 => tsum_congr fun b1 =>
      hc' c v b0 b1]
  rw [tsum_congr fun c => tsum_congr fun v => hb01 c v]
  rw [tsum_congr fun c => hv c]
  rw [hcr]
  ring

set_option maxHeartbeats 800000 in
-- Definitional reduction of the explicit nine-coordinate permutation is expensive.
/-- Root-on-chain form of `secondSpineSlot_tsum`. -/
theorem secondSpineSlot_tsum_root_chain [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (r : V) :
    (∑' b0, ∑' b1, ∑' b3, ∑' b4, ∑' t, ∑' s,
      secondSpineSlot π b0 b1 r b3 b4 t s) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  refine Eq.trans ?_ (secondSpineSlot_peel_chain π hq r)
  simp only [secondSpineSlot]
  exact tsum_nine_perm secondSpineChainPerm
    (H := fun y0 y1 y2 y3 y4 y5 y6 y7 y8 =>
      secondSpineProd π y2 y3 r y5 y6 y7 y8 y1 y0 y4)

/-- Pattern-permuted root-joint evaluation, bundled over `Fin 6 → V`. -/
theorem secondSpineSlot_tsum_fin6_perm [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (o : V)
    (σ : Equiv.Perm (Fin 6)) :
    (∑' L : Fin 6 → V, secondSpineSlot π o
      (L (σ 0)) (L (σ 1)) (L (σ 2)) (L (σ 3)) (L (σ 4)) (L (σ 5))) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  calc
    _ = ∑' L : Fin 6 → V, secondSpineSlot π o (L 0) (L 1) (L 2) (L 3) (L 4) (L 5) :=
      PercLib.CriticalLRP.TreeExpansion.HubK2.tsum_fin6_perm σ _
    _ = ∑' b1, ∑' b2, ∑' b3, ∑' b4, ∑' t, ∑' s,
        secondSpineSlot π o b1 b2 b3 b4 t s :=
      PercLib.CriticalLRP.TreeExpansion.HubK2.tsum_fin6 _
    _ = _ := secondSpineSlot_tsum π hq o

/-- Pattern-permuted root-chain evaluation, bundled over `Fin 6 → V`. -/
theorem secondSpineSlot_tsum_root_chain_fin6_perm [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (r : V)
    (σ : Equiv.Perm (Fin 6)) :
    (∑' L : Fin 6 → V, secondSpineSlot π (L (σ 0)) (L (σ 1)) r
      (L (σ 2)) (L (σ 3)) (L (σ 4)) (L (σ 5))) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  calc
    _ = ∑' L : Fin 6 → V, secondSpineSlot π (L 0) (L 1) r (L 2) (L 3) (L 4) (L 5) :=
      PercLib.CriticalLRP.TreeExpansion.HubK2.tsum_fin6_perm σ _
    _ = ∑' b0, ∑' b1, ∑' b3, ∑' b4, ∑' t, ∑' s,
        secondSpineSlot π b0 b1 r b3 b4 t s :=
      PercLib.CriticalLRP.TreeExpansion.HubK2.tsum_fin6 _
    _ = _ := secondSpineSlot_tsum_root_chain π hq r

/-- Plain-function version of `secondSpineSlot_tsum_fin6_perm`. -/
theorem secondSpineSlot_tsum_fin6_reindex [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (o : V)
    (f : Fin 6 → Fin 6) (hf : Function.Bijective f) :
    (∑' L : Fin 6 → V, secondSpineSlot π o
      (L (f 0)) (L (f 1)) (L (f 2)) (L (f 3)) (L (f 4)) (L (f 5))) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 :=
  secondSpineSlot_tsum_fin6_perm π hq o (Equiv.ofBijective f hf)

/-- Plain-function version of `secondSpineSlot_tsum_root_chain_fin6_perm`. -/
theorem secondSpineSlot_tsum_root_chain_fin6_reindex [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (r : V)
    (f : Fin 6 → Fin 6) (hf : Function.Bijective f) :
    (∑' L : Fin 6 → V, secondSpineSlot π (L (f 0)) (L (f 1)) r
      (L (f 2)) (L (f 3)) (L (f 4)) (L (f 5))) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 :=
  secondSpineSlot_tsum_root_chain_fin6_perm π hq r (Equiv.ofBijective f hf)

/-- The pointwise bound after bundling the six free terminal sums. -/
theorem secondSpineEventK_le_prod_fin6 [Countable V] [Zero V] (π : Sym2 V → unitInterval)
    (k : Fin 15) :
    (∑' L : Fin 6 → V, ∑' v, ∑' c, ∑' c',
        law π (secondSpineEventK k (rootVec L) v c c')) ≤
      ∑' L : Fin 6 → V, secondSpineSlot π
        (rootVec L (lift6 (lift5 (pat k 0)))) (rootVec L (lift6 (lift5 (pat k 1))))
        (rootVec L (lift6 (lift5 (pat k 2)))) (rootVec L (lift6 (lift5 (pat k 3))))
        (rootVec L (lift6 (lift5 (pat k 4)))) (rootVec L (lift6 5)) (rootVec L 6) := by
  simp only [secondSpineSlot]
  exact ENNReal.tsum_le_tsum fun L => ENNReal.tsum_le_tsum fun v =>
    ENNReal.tsum_le_tsum fun c => ENNReal.tsum_le_tsum fun c' =>
      secondSpineEventK_le_prod π k (rootVec L) v c c'

/-- **All fifteen labellings of the bounded mixed-sixth shape.**  At first split
`j = 2` and second split `i = 6`, every rooted labelled event has total mass at most
`(E|K|²)² (E|K|)^5`.  This covers the whole second-spine-attachment class, not the other
second-attachment positions. -/
theorem secondSpineEventK_tsum_le [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (k : Fin 15) :
    (∑' L : Fin 6 → V, ∑' v, ∑' c, ∑' c',
        law π (secondSpineEventK k (rootVec L) v c c')) ≤
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  fin_cases k
  · refine (secondSpineEventK_le_prod_fin6 π 0).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, secondSpineSlot] using
      (secondSpineSlot_tsum_root_chain_fin6_reindex π hq 0
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (secondSpineEventK_le_prod_fin6 π 1).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, secondSpineSlot] using
      (secondSpineSlot_tsum_root_chain_fin6_reindex π hq 0
        (![0, 2, 1, 3, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (secondSpineEventK_le_prod_fin6 π 2).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, secondSpineSlot] using
      (secondSpineSlot_tsum_root_chain_fin6_reindex π hq 0
        (![0, 3, 1, 2, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (secondSpineEventK_le_prod_fin6 π 3).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, secondSpineSlot] using
      (secondSpineSlot_tsum_fin6_reindex π hq 0
        (![1, 0, 2, 3, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (secondSpineEventK_le_prod_fin6 π 4).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, secondSpineSlot] using
      (secondSpineSlot_tsum_fin6_reindex π hq 0
        (![2, 0, 1, 3, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (secondSpineEventK_le_prod_fin6 π 5).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, secondSpineSlot] using
      (secondSpineSlot_tsum_fin6_reindex π hq 0
        (![3, 0, 1, 2, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (secondSpineEventK_le_prod_fin6 π 6).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, secondSpineSlot] using
      (secondSpineSlot_tsum_fin6_reindex π hq 0
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (secondSpineEventK_le_prod_fin6 π 7).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, secondSpineSlot] using
      (secondSpineSlot_tsum_fin6_reindex π hq 0
        (![2, 1, 0, 3, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (secondSpineEventK_le_prod_fin6 π 8).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, secondSpineSlot] using
      (secondSpineSlot_tsum_fin6_reindex π hq 0
        (![3, 1, 0, 2, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (secondSpineEventK_le_prod_fin6 π 9).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, secondSpineSlot] using
      (secondSpineSlot_tsum_fin6_reindex π hq 0
        (![0, 2, 1, 3, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (secondSpineEventK_le_prod_fin6 π 10).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, secondSpineSlot] using
      (secondSpineSlot_tsum_fin6_reindex π hq 0
        (![1, 2, 0, 3, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (secondSpineEventK_le_prod_fin6 π 11).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, secondSpineSlot] using
      (secondSpineSlot_tsum_fin6_reindex π hq 0
        (![3, 2, 0, 1, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (secondSpineEventK_le_prod_fin6 π 12).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, secondSpineSlot] using
      (secondSpineSlot_tsum_fin6_reindex π hq 0
        (![0, 3, 1, 2, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (secondSpineEventK_le_prod_fin6 π 13).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, secondSpineSlot] using
      (secondSpineSlot_tsum_fin6_reindex π hq 0
        (![1, 3, 0, 2, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (secondSpineEventK_le_prod_fin6 π 14).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, secondSpineSlot] using
      (secondSpineSlot_tsum_fin6_reindex π hq 0
        (![2, 3, 0, 1, 4, 5] : Fin 6 → Fin 6) (by decide))


set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.secondSpineEvent_collapsed
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.secondSpine_cert_of_walks
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.secondSpineEventK_subset_cert
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.secondSpineEventK_le_prod
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.secondSpineSlot_peel
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.secondSpineSlot_peel_chain
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.secondSpineSlot_tsum
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.secondSpineSlot_tsum_root_chain
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.secondSpineEventK_tsum_le

end PercLib.CriticalLRP.SixPoint.MixedSixth
