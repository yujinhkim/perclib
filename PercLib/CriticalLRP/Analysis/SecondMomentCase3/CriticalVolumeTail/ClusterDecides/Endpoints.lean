module

public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.ClusterDecides.Replay

/-! # Canonical cluster-tail exploration and finite witnesses -/

/-
Direction (C) of swarm `smx2xm106`, member `m2`.

# The canonical long-range instance

`LRP.Reveal.Inf` runs its exploration on an abstract edge type `E` with endpoint maps
`lft rgt : E → V`.  At the canonical model the edge type is `Sym2 V` and the endpoints have to be
*constructed*: this file builds the least-enumerative-index endpoint pair `lftSym`, `rgtSym` and
proves the two properties the exploration needs:

* `mk_lftSym_rgtSym : s(lftSym e, rgtSym e) = e`, i.e. the pair recovers the edge;
* `exists_cand_sym2`: for a nonempty finite vertex set and any finite set of queried edges there is
  an unqueried edge incident to it — the exploration can never run out of candidates at a finite
  time, which is the hypothesis `hCand` of `S3Replay` and the exact statement that
  `LRP.Reveal.Inf.Stalled`'s second disjunct is unreachable;

and it transports the reachability relation of the exploration to the canonical open graph:

* `reach_iff`, `clusterCard_eq_encard`, `clusterVol_configOf`: the exploration's `clusterCard` of a
  Boolean reading `u` is exactly the canonical `|K_root|` of the configuration
  `configOf u = {e | u e = true}`.

No probability, no finite edge support and no halting hypothesis is used.
-/

set_option autoImplicit false

@[expose] public section

open Finset

namespace LRP
namespace ClusterReveal

/-! ## Canonical endpoints of an unordered pair -/

/-- The endpoint of least enumerative index. -/
noncomputable def lftSym {V : Type*} [Encodable V] (e : Sym2 V) : V :=
  Sym2.lift ⟨fun a b => if Encodable.encode a ≤ Encodable.encode b then a else b, by
    intro a b
    change (if Encodable.encode a ≤ Encodable.encode b then a else b) =
      (if Encodable.encode b ≤ Encodable.encode a then b else a)
    by_cases hab : Encodable.encode a ≤ Encodable.encode b
    · by_cases hba : Encodable.encode b ≤ Encodable.encode a
      · have h1 : a = b := Encodable.encode_injective (le_antisymm hab hba)
        rw [ite_eq_left hab, ite_eq_left hba, h1]
      · rw [ite_eq_left hab, ite_eq_right hba]
    · have hba : Encodable.encode b ≤ Encodable.encode a := le_of_lt (Nat.lt_of_not_le hab)
      rw [ite_eq_right hab, ite_eq_left hba]⟩ e

/-- The endpoint of greatest enumerative index. -/
noncomputable def rgtSym {V : Type*} [Encodable V] (e : Sym2 V) : V :=
  Sym2.lift ⟨fun a b => if Encodable.encode a ≤ Encodable.encode b then b else a, by
    intro a b
    change (if Encodable.encode a ≤ Encodable.encode b then b else a) =
      (if Encodable.encode b ≤ Encodable.encode a then a else b)
    by_cases hab : Encodable.encode a ≤ Encodable.encode b
    · by_cases hba : Encodable.encode b ≤ Encodable.encode a
      · have h1 : a = b := Encodable.encode_injective (le_antisymm hab hba)
        rw [ite_eq_left hab, ite_eq_left hba, h1]
      · rw [ite_eq_left hab, ite_eq_right hba]
    · have hba : Encodable.encode b ≤ Encodable.encode a := le_of_lt (Nat.lt_of_not_le hab)
      rw [ite_eq_right hab, ite_eq_left hba]⟩ e

variable {V : Type*} [Encodable V]

theorem lftSym_mk (a b : V) :
    lftSym (s(a, b)) = if Encodable.encode a ≤ Encodable.encode b then a else b := by
  simp [lftSym]

theorem rgtSym_mk (a b : V) :
    rgtSym (s(a, b)) = if Encodable.encode a ≤ Encodable.encode b then b else a := by
  simp [rgtSym]

/-- The pair of canonical endpoints recovers the edge. -/
theorem mk_lftSym_rgtSym (e : Sym2 V) : s(lftSym e, rgtSym e) = e := by
  induction e using Sym2.ind with
  | h a b =>
      rw [lftSym_mk, rgtSym_mk]
      by_cases hab : Encodable.encode a ≤ Encodable.encode b
      · rw [ite_eq_left hab, ite_eq_left hab]
      · rw [ite_eq_right hab, ite_eq_right hab]
        exact Sym2.eq_swap

/-- One of the two canonical endpoints of `s(a,b)` is `a`. -/
theorem lftSym_eq_or_rgtSym_eq (a b : V) : lftSym (s(a, b)) = a ∨ rgtSym (s(a, b)) = a := by
  rw [lftSym_mk, rgtSym_mk]
  by_cases hab : Encodable.encode a ≤ Encodable.encode b
  · exact Or.inl (by rw [ite_eq_left hab])
  · exact Or.inr (by rw [ite_eq_right hab])

/-! ## Finitely many queried edges leave a candidate -/

theorem exists_sym2_notMem {V : Type*} [Encodable V] [Infinite V] (x : V) (Q : Finset (Sym2 V)) :
    ∃ w : V, s(x, w) ∉ Q := by
  by_contra hcon
  push Not at hcon
  have hinj : Function.Injective (fun w : V => (s(x, w) : Sym2 V)) := by
    intro w w' h
    rcases Sym2.eq_iff.1 h with ⟨-, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact h2.trans h1
  have hinf := Set.infinite_range_of_injective hinj
  have hfin : (Set.range (fun w : V => (s(x, w) : Sym2 V))).Finite := by
    refine Set.Finite.subset Q.finite_toSet ?_
    rintro e ⟨w, rfl⟩
    exact hcon w
  exact hinf hfin

/-- **The exploration never runs out of candidates at the canonical edge type.**  For a nonempty
finite discovered set and any finite set of already queried edges there is an unqueried edge
incident to the discovered set. -/
theorem exists_cand_sym2 {V : Type*} [Encodable V] [Infinite V]
    (S : Finset V) (hS : S.Nonempty) (Q : Finset (Sym2 V)) :
    ∃ e : Sym2 V, LRP.Reveal.Inf.IsCand lftSym rgtSym S Q e := by
  classical
  obtain ⟨x, hx⟩ := hS
  obtain ⟨w, hw⟩ := exists_sym2_notMem x Q
  refine ⟨s(x, w), ?_, hw⟩
  rcases lftSym_eq_or_rgtSym_eq x w with h | h
  · exact Or.inl (by rw [h]; exact hx)
  · exact Or.inr (by rw [h]; exact hx)

/-! ## Transport to the canonical open graph -/

/-- The configuration of a Boolean edge reading. -/
def configOf (u : Sym2 V → Bool) : PercLib.CriticalLRP.Config V := {e | u e = true}

omit [Encodable V] in
theorem mem_configOf {u : Sym2 V → Bool} {e : Sym2 V} : e ∈ configOf u ↔ u e = true :=
  Iff.rfl

theorem openGraph_adj_configOf (u : Sym2 V → Bool) (x y : V) :
    (PercLib.CriticalLRP.openGraph (configOf u)).Adj x y ↔ x ≠ y ∧ u s(x, y) = true := by
  rw [PercLib.CriticalLRP.openGraph_adj]
  exact and_congr_right fun _ => mem_configOf

/-- An exploration adjacency is either trivial or an adjacency of the canonical open graph. -/
theorem adj_imp (u : Sym2 V → Bool) {x y : V} (h : LRP.Reveal.Adj lftSym rgtSym u x y) :
    x = y ∨ (PercLib.CriticalLRP.openGraph (configOf u)).Adj x y := by
  obtain ⟨e, hop, hend⟩ := h
  have hkey : s(lftSym e, rgtSym e) = e := mk_lftSym_rgtSym e
  have hop' : u s(lftSym e, rgtSym e) = true := by rw [hkey]; exact hop
  rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]
    by_cases hxy : lftSym e = rgtSym e
    · exact Or.inl hxy
    · refine Or.inr ((openGraph_adj_configOf u _ _).2 ⟨hxy, hop'⟩)
  · rw [← h1, ← h2]
    by_cases hxy : rgtSym e = lftSym e
    · exact Or.inl hxy
    · refine Or.inr ((openGraph_adj_configOf u _ _).2 ⟨hxy, ?_⟩)
      rw [Sym2.eq_swap]
      exact hop'

/-- An adjacency of the canonical open graph is an exploration adjacency. -/
theorem adj_of_open (u : Sym2 V → Bool) {x y : V}
    (h : (PercLib.CriticalLRP.openGraph (configOf u)).Adj x y) :
    LRP.Reveal.Adj lftSym rgtSym u x y := by
  obtain ⟨hxy, hop⟩ := (openGraph_adj_configOf u x y).1 h
  have hkey : s(lftSym (s(x, y)), rgtSym (s(x, y))) = s(x, y) := mk_lftSym_rgtSym _
  refine ⟨s(x, y), hop, ?_⟩
  rcases Sym2.eq_iff.1 hkey with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩

/-- **Reachability agrees with the canonical open cluster.** -/
theorem reach_iff (u : Sym2 V → Bool) (root v : V) :
    LRP.Reveal.Reach lftSym rgtSym u root v ↔
      (PercLib.CriticalLRP.openGraph (configOf u)).Reachable root v := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  exact ⟨fun h => refTransGen_imp h, fun h => refTransGen_imp' h⟩
where
  refTransGen_imp : LRP.Reveal.Reach lftSym rgtSym u root v →
      Relation.ReflTransGen (PercLib.CriticalLRP.openGraph (configOf u)).Adj root v := by
    intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head a b hab _ ih =>
        rcases adj_imp u hab with hxy | hxy
        · rw [hxy]; exact ih
        · exact Relation.ReflTransGen.head hxy ih
  refTransGen_imp' :
      Relation.ReflTransGen (PercLib.CriticalLRP.openGraph (configOf u)).Adj root v →
        LRP.Reveal.Reach lftSym rgtSym u root v := by
    intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head a b hab _ ih =>
        exact Relation.ReflTransGen.head (adj_of_open u hab) ih

/-- **The exploration's `clusterCard` is the canonical cluster volume.** -/
theorem clusterCard_eq_encard (u : Sym2 V → Bool) (root : V) :
    LRP.Reveal.Inf.clusterCard lftSym rgtSym u root =
      (PercLib.CriticalLRP.cluster (configOf u) root).encard := by
  have hset : {v : V | LRP.Reveal.Reach lftSym rgtSym u root v} =
      PercLib.CriticalLRP.cluster (configOf u) root := by
    ext v
    rw [PercLib.CriticalLRP.mem_cluster_iff]
    exact reach_iff u root v
  rw [LRP.Reveal.Inf.clusterCard, hset]

theorem clusterVol_configOf (u : Sym2 V → Bool) (root : V) :
    PercLib.CriticalLRP.clusterVol (configOf u) root =
      ENat.toENNReal (LRP.Reveal.Inf.clusterCard lftSym rgtSym u root) := by
  rw [PercLib.CriticalLRP.clusterVol, clusterCard_eq_encard]

end ClusterReveal
end LRP
