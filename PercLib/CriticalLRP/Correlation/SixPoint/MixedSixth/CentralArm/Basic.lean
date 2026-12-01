/-
New work in Ultramath `smx58k2i8`, member `m7`, direction `d4`.
Production review base: 371f2ac671d4397ff3dc6f47be97d824a3a6fe57.
Source: Hutchcroft, Critical long-range percolation I, arXiv:2508.18807v1,
Lemma I.4.16 at p = 6, k = 2. Source code is Apache-2.0:
Copyright (c) 2026 PercLib contributors.
-/

module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.OuterArm.Main

/-!
# The `j = 0`, `i = 3` mixed-sixth class

The first added terminal lands on `p0 : o — u` and the second on
`p3 : b₃ — w`.  The two genuine joints are `(o,t,u)` and `(b₃,s,w)`;
their five residual certificates are `p2,p4,p1,s1,s2`.  Exchanging the
`b₃/b₄` residual roles transports the accepted outer-arm certificate and
its exact diagram evaluation.  The event itself is the distinct literal
`SevenShape ... 0 3`: no route-superset equality or collapsed shape is used.

This file proves only this one class.  It does not assemble the full
mixed-sixth moment or its `840`/`945` coefficient cover.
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

/-- Two genuine joints and five two-point links for first split `j = 0` and
second attachment `i = 3`.  All nine original walks occur in the certificate;
only the three comb centres are summed in the diagram. -/
noncomputable def centralArmProd (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s u v w : V) : ℝ≥0∞ :=
  jointP π o t u * (jointP π b3 s w *
    (tau π b2 v * (tau π b4 w * (tau π b1 u * (tau π u v * tau π v w)))))

/-- Sum the three comb centres occurring in the exact `(0,3)` diagram. -/
noncomputable def centralArmSlot (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s : V) : ℝ≥0∞ :=
  ∑' u, ∑' v, ∑' w, centralArmProd π o b1 b2 b3 b4 t s u v w

/-- The literal `SevenShape ... 0 3` event at every terminal labelling. -/
def centralArmEventK (k : Fin 15) (T : Fin 7 → V) (u v w : V) : Set (Config V) :=
  ⋃ c : V, ⋃ c' : V, {ω : Config V |
    SevenShape (openGraph ω) k 0 3 c c' u v w T}

/-- The identity-labelled (`k = 6`) central-arm event. -/
def centralArmEvent (T : Fin 7 → V) (u v w : V) : Set (Config V) :=
  centralArmEventK 6 T u v w

/-- Full non-vacuity: all physical vertices and all nine walks may collapse. -/
theorem centralArmEvent_collapsed [Countable V] (a : V) :
    (∅ : Config V) ∈ centralArmEvent (fun _ : Fin 7 => a) a a a := by
  refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨a, ?_⟩⟩
  refine ⟨.nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil, ?_, ?_, ?_⟩
  · simp
  · exact SimpleGraph.Walk.start_mem_support _
  · exact SimpleGraph.Walk.start_mem_support _

/-- The `(0,3)` product is the accepted `(0,4)` product with `b₃,b₄` exchanged. -/
theorem centralArmProd_eq_outer_swap (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s u v w : V) :
    centralArmProd π o b1 b2 b3 b4 t s u v w =
      outerArmProd π o b1 b2 b4 b3 t s u v w := rfl

/-- Slot form of `centralArmProd_eq_outer_swap`. -/
theorem centralArmSlot_eq_outer_swap [Countable V] (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s : V) :
    centralArmSlot π o b1 b2 b3 b4 t s =
      outerArmSlot π o b1 b2 b4 b3 t s := rfl

/-- Exchanging the `p3/p4` edge blocks preserves joint edge-nodupness. -/
private theorem centralArm_nodup_swap34 {α : Type*} (a b c d e f g h i : List α)
    (h9 : (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h ++ i).Nodup) :
    (a ++ b ++ c ++ e ++ d ++ f ++ g ++ h ++ i).Nodup := by
  classical
  have hp : (a ++ b ++ c ++ d ++ e ++ f ++ g ++ h ++ i).Perm
      (a ++ b ++ c ++ e ++ d ++ f ++ g ++ h ++ i) := by
    rw [List.perm_iff_count]
    intro x
    simp only [List.count_append]
    omega
  exact hp.nodup h9

/-- Event realization for every one of the fifteen terminal labellings.  The
proof retains the global nine-walk `Nodup` and both landing witnesses. -/
theorem centralArmEventK_subset_cert [Countable V] (k : Fin 15) (T : Fin 7 → V)
    (u v w : V) :
    centralArmEventK k T u v w ⊆
      SevenGroupEvent
        (conn (T (lift6 (lift5 (pat k 0)))) u ∩ conn (T (lift6 5)) u)
        (conn (T (lift6 (lift5 (pat k 3)))) w ∩ conn (T 6) w)
        (conn (T (lift6 (lift5 (pat k 2)))) v)
        (conn (T (lift6 (lift5 (pat k 4)))) w)
        (conn (T (lift6 (lift5 (pat k 1)))) u) (conn u v) (conn v w) := by
  intro ω hω
  simp only [centralArmEventK, Set.mem_iUnion, Set.mem_ofPred_eq, SevenShape] at hω
  obtain ⟨c, c', p0, p1, p2, p3, p4, s1, s2, Q, Q', h9, hc, hc'⟩ := hω
  change c ∈ p0.support at hc
  change c' ∈ p3.support at hc'
  exact outerArm_cert_of_walks p0 p3 p2 p4 p1 s1 s2 Q Q'
    (centralArm_nodup_swap34 _ _ _ _ _ _ _ _ _ h9) hc hc'

/-- Pointwise seven-group BK bound at every terminal labelling. -/
theorem centralArmEventK_le_prod [Countable V] (π : Sym2 V → unitInterval)
    (k : Fin 15) (T : Fin 7 → V) (u v w : V) :
    law π (centralArmEventK k T u v w) ≤
      centralArmProd π
        (T (lift6 (lift5 (pat k 0)))) (T (lift6 (lift5 (pat k 1))))
        (T (lift6 (lift5 (pat k 2)))) (T (lift6 (lift5 (pat k 3))))
        (T (lift6 (lift5 (pat k 4)))) (T (lift6 5)) (T 6) u v w := by
  refine (measure_mono (centralArmEventK_subset_cert k T u v w)).trans ?_
  simpa only [centralArmProd, jointP, tau] using
    (sevenGroup_le π
      ((isUpperSet_conn _ _).inter (isUpperSet_conn _ _))
      ((isUpperSet_conn _ _).inter (isUpperSet_conn _ _))
      (isUpperSet_conn _ _) (isUpperSet_conn _ _) (isUpperSet_conn _ _)
      (isUpperSet_conn _ _) (isUpperSet_conn _ _))

/-- Pattern-permuted root-joint evaluation, bundled over `Fin 6 → V`.
The explicit permutation exchanges the third and fourth comb terminals. -/
theorem centralArmSlot_tsum_fin6_reindex [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (o : V)
    (f : Fin 6 → Fin 6) (hf : Function.Bijective f) :
    (∑' L : Fin 6 → V, centralArmSlot π o
      (L (f 0)) (L (f 1)) (L (f 2)) (L (f 3)) (L (f 4)) (L (f 5))) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  let g : Fin 6 → Fin 6 := fun i => f (![0, 1, 3, 2, 4, 5] i)
  have hg : Function.Bijective g := hf.comp (by decide)
  calc
    _ = ∑' L : Fin 6 → V, outerArmSlot π o
        (L (g 0)) (L (g 1)) (L (g 2)) (L (g 3)) (L (g 4)) (L (g 5)) := by
      apply tsum_congr
      intro L
      simpa [g] using (centralArmSlot_eq_outer_swap π o
        (L (f 0)) (L (f 1)) (L (f 2)) (L (f 3)) (L (f 4)) (L (f 5)))
    _ = _ := outerArmSlot_tsum_fin6_reindex π hq o g hg

/-- Pattern-permuted root-`b2` evaluation, bundled over `Fin 6 → V`. -/
theorem centralArmSlot_tsum_root_chain_fin6_reindex
    [Countable V] [AddCommGroup V] (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (r : V)
    (f : Fin 6 → Fin 6) (hf : Function.Bijective f) :
    (∑' L : Fin 6 → V, centralArmSlot π (L (f 0)) (L (f 1)) r
      (L (f 2)) (L (f 3)) (L (f 4)) (L (f 5))) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  let g : Fin 6 → Fin 6 := fun i => f (![0, 1, 3, 2, 4, 5] i)
  have hg : Function.Bijective g := hf.comp (by decide)
  calc
    _ = ∑' L : Fin 6 → V, outerArmSlot π (L (g 0)) (L (g 1)) r
        (L (g 2)) (L (g 3)) (L (g 4)) (L (g 5)) := by
      apply tsum_congr
      intro L
      simpa [g] using (centralArmSlot_eq_outer_swap π
        (L (f 0)) (L (f 1)) r (L (f 2)) (L (f 3)) (L (f 4)) (L (f 5)))
    _ = _ := outerArmSlot_tsum_root_chain_fin6_reindex π hq r g hg

/-- The pointwise bound after bundling the six free terminal sums. -/
theorem centralArmEventK_le_prod_fin6 [Countable V] [Zero V]
    (π : Sym2 V → unitInterval) (k : Fin 15) :
    (∑' L : Fin 6 → V, ∑' u, ∑' v, ∑' w,
        law π (centralArmEventK k (rootVec L) u v w)) ≤
      ∑' L : Fin 6 → V, centralArmSlot π
        (rootVec L (lift6 (lift5 (pat k 0)))) (rootVec L (lift6 (lift5 (pat k 1))))
        (rootVec L (lift6 (lift5 (pat k 2)))) (rootVec L (lift6 (lift5 (pat k 3))))
        (rootVec L (lift6 (lift5 (pat k 4)))) (rootVec L (lift6 5)) (rootVec L 6) := by
  simp only [centralArmSlot]
  exact ENNReal.tsum_le_tsum fun L => ENNReal.tsum_le_tsum fun u =>
    ENNReal.tsum_le_tsum fun v => ENNReal.tsum_le_tsum fun w =>
      centralArmEventK_le_prod π k (rootVec L) u v w

/-- **All fifteen labellings of the central-arm mixed-sixth class.**  At first
split `j = 0` and second split `i = 3`, every rooted labelled event has total
mass at most `(E|K|²)² (E|K|)^5`.  No moment-finiteness premise occurs. -/
theorem centralArmEventK_tsum_le [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (k : Fin 15) :
    (∑' L : Fin 6 → V, ∑' u, ∑' v, ∑' w,
        law π (centralArmEventK k (rootVec L) u v w)) ≤
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  fin_cases k
  · refine (centralArmEventK_le_prod_fin6 π 0).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, centralArmSlot] using
      (centralArmSlot_tsum_root_chain_fin6_reindex π hq 0
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (centralArmEventK_le_prod_fin6 π 1).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, centralArmSlot] using
      (centralArmSlot_tsum_root_chain_fin6_reindex π hq 0
        (![0, 2, 1, 3, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (centralArmEventK_le_prod_fin6 π 2).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, centralArmSlot] using
      (centralArmSlot_tsum_root_chain_fin6_reindex π hq 0
        (![0, 3, 1, 2, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (centralArmEventK_le_prod_fin6 π 3).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, centralArmSlot] using
      (centralArmSlot_tsum_fin6_reindex π hq 0
        (![1, 0, 2, 3, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (centralArmEventK_le_prod_fin6 π 4).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, centralArmSlot] using
      (centralArmSlot_tsum_fin6_reindex π hq 0
        (![2, 0, 1, 3, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (centralArmEventK_le_prod_fin6 π 5).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, centralArmSlot] using
      (centralArmSlot_tsum_fin6_reindex π hq 0
        (![3, 0, 1, 2, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (centralArmEventK_le_prod_fin6 π 6).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, centralArmSlot] using
      (centralArmSlot_tsum_fin6_reindex π hq 0
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (centralArmEventK_le_prod_fin6 π 7).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, centralArmSlot] using
      (centralArmSlot_tsum_fin6_reindex π hq 0
        (![2, 1, 0, 3, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (centralArmEventK_le_prod_fin6 π 8).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, centralArmSlot] using
      (centralArmSlot_tsum_fin6_reindex π hq 0
        (![3, 1, 0, 2, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (centralArmEventK_le_prod_fin6 π 9).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, centralArmSlot] using
      (centralArmSlot_tsum_fin6_reindex π hq 0
        (![0, 2, 1, 3, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (centralArmEventK_le_prod_fin6 π 10).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, centralArmSlot] using
      (centralArmSlot_tsum_fin6_reindex π hq 0
        (![1, 2, 0, 3, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (centralArmEventK_le_prod_fin6 π 11).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, centralArmSlot] using
      (centralArmSlot_tsum_fin6_reindex π hq 0
        (![3, 2, 0, 1, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (centralArmEventK_le_prod_fin6 π 12).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, centralArmSlot] using
      (centralArmSlot_tsum_fin6_reindex π hq 0
        (![0, 3, 1, 2, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (centralArmEventK_le_prod_fin6 π 13).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, centralArmSlot] using
      (centralArmSlot_tsum_fin6_reindex π hq 0
        (![1, 3, 0, 2, 4, 5] : Fin 6 → Fin 6) (by decide))
  · refine (centralArmEventK_le_prod_fin6 π 14).trans_eq ?_
    simpa [← SixPoint.patF_eq, SixPoint.patF, lift5, lift6, centralArmSlot] using
      (centralArmSlot_tsum_fin6_reindex π hq 0
        (![2, 3, 0, 1, 4, 5] : Fin 6 → Fin 6) (by decide))

set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.centralArmEvent_collapsed
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.centralArmEventK_subset_cert
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.centralArmEventK_le_prod
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.centralArmSlot_tsum_fin6_reindex
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.centralArmSlot_tsum_root_chain_fin6_reindex
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.centralArmEventK_le_prod_fin6
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.centralArmEventK_tsum_le

end PercLib.CriticalLRP.SixPoint.MixedSixth
