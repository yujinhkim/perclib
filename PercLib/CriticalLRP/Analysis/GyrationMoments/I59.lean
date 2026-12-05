/-
Private overlay for Lemma I.5.9 of arXiv:2508.18807v1.

This module develops the countable extended-nonnegative-real path and marked-tree
calculations needed by the spatially weighted tree-graph inequality.  No finite vertex
window, finite-cluster hypothesis, real-valued truncation or manufactured sharpness input
is used.  Definitions are collected here as required by the campaign engineering rules.
-/
module

public import PercLib.CriticalLRP.TreeExpansion.AtlasRealization.Canonical.LeafSum
public import PercLib.CriticalLRP.Correlation.I417.Base.Marked
public import PercLib.CriticalLRP.TreeExpansion.SourceFaithfulConsumer
public import PercLib.CriticalLRP.Analysis.Cutoff.OffCorner.SourceCutoffAllMoments
public import PercLib.CriticalLRP.Correlation.I417.General.QZeroRepairAudit.Diagonal.Defs

/-!
# Spatially weighted tree-graph inequalities

The marked-leaf factorization is evaluated on the canonical non-plane
transversal and applied to the genuine source cutoff law on the infinite lattice.
-/

@[expose] public section

open scoped ENNReal NNReal BigOperators
open MeasureTheory

namespace PercLib.CriticalLRP.I59

open PercLib.CriticalLRP
open PercLib.CriticalLRP.TreeExpansion

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- Translation by a fixed vector as an equivalence of the vertex group. -/
def translateEquiv {V : Type*} [AddCommGroup V] (v : V) : V ≃ V where
  toFun y := v + y
  invFun y := y - v
  left_inv y := by change v + y - v = y; abel
  right_inv y := by change v + (y - v) = y; abel

/-- The length-`n` path functional, with a weight `B` at its endpoint. -/
noncomputable def pathE {V : Type*} [AddCommGroup V] (T B : V → ℝ≥0∞) (n : ℕ) (v : V) :
    ℝ≥0∞ :=
  ∑' u : Fin n → V, B (v + ∑ j, u j) * ∏ j, T (u j)

/-- Split off the first increment of a function on `Fin (n+1)`. -/
def finConsEquiv {V : Type*} (n : ℕ) : (Fin (n + 1) → V) ≃ (V × (Fin n → V)) where
  toFun u := (u 0, fun i => u i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv u := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.cons_zero]
    · simp only [Fin.cons_succ]
  right_inv p := by
    have h1 : (Fin.cons p.1 p.2 : Fin (n + 1) → V) 0 = p.1 := Fin.cons_zero _ _
    have h2 : (fun i : Fin n => (Fin.cons p.1 p.2 : Fin (n + 1) → V) i.succ) = p.2 := by
      funext i
      exact Fin.cons_succ _ _ i
    ext p
    · exact h1
    · exact congrFun h2 p

/-- Independent finite products of sums on `Fin n`, with no summability side condition. -/
theorem tsum_pi_prod_fin {V : Type*} (T : V → ℝ≥0∞) (n : ℕ) :
    (∑' u : Fin n → V, ∏ i, T (u i)) = (∑' y : V, T y) ^ n := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        (∑' u : Fin (n + 1) → V, ∏ i, T (u i)) =
            ∑' u : Fin (n + 1) → V, T (u 0) * ∏ j : Fin n, T (u j.succ) := by
          apply tsum_congr
          intro u
          exact Fin.prod_univ_succ _
        _ = ∑' p : V × (Fin n → V), T p.1 * ∏ i, T (p.2 i) :=
          Equiv.tsum_eq (finConsEquiv n)
            (fun p : V × (Fin n → V) => T p.1 * ∏ i, T (p.2 i))
        _ = ∑' x : V, ∑' u : Fin n → V, T x * ∏ i, T (u i) := ENNReal.tsum_prod'
        _ = ∑' x : V, T x * (∑' y : V, T y) ^ n := by
          apply tsum_congr
          intro x
          rw [ENNReal.tsum_mul_left, ih]
        _ = (∑' y : V, T y) ^ (n + 1) := by
          rw [ENNReal.tsum_mul_right, pow_succ']

/-- Infinite-sum analogue of `Finset.prod_univ_sum` on an arbitrary finite index type. -/
theorem tsum_pi_prod {V ι : Type*} [Fintype ι] (T : V → ℝ≥0∞) :
    (∑' u : ι → V, ∏ i, T (u i)) = ∏ _i : ι, ∑' y : V, T y := by
  classical
  let e := Fintype.equivFin ι
  calc
    (∑' u : ι → V, ∏ i, T (u i)) =
        ∑' u : ι → V, ∏ i, T ((Equiv.arrowCongr e (Equiv.refl V) u) i) := by
      apply tsum_congr
      intro u
      exact (Equiv.prod_comp e.symm (fun i => T (u i))).symm
    _ = ∑' u : Fin (Fintype.card ι) → V, ∏ i, T (u i) :=
      Equiv.tsum_eq (Equiv.arrowCongr e (Equiv.refl V))
        (fun u : Fin (Fintype.card ι) → V => ∏ i, T (u i))
    _ = (∑' y : V, T y) ^ Fintype.card ι := tsum_pi_prod_fin T _
    _ = ∏ _i : ι, ∑' y : V, T y := by simp

@[simp] theorem pathE_zero {V : Type*} [AddCommGroup V] (T B : V → ℝ≥0∞) (v : V) :
    pathE T B 0 v = B v := by
  classical
  unfold pathE
  simp

/-- One-step recursion of the infinite path functional. -/
theorem pathE_succ {V : Type*} [AddCommGroup V] (T B : V → ℝ≥0∞) (n : ℕ) (v : V) :
    pathE T B (n + 1) v = ∑' y : V, T y * pathE T B n (v + y) := by
  classical
  unfold pathE
  calc
    (∑' u : Fin (n + 1) → V, B (v + ∑ j, u j) * ∏ j, T (u j)) =
        ∑' u : Fin (n + 1) → V,
          B (v + u 0 + ∑ j : Fin n, u j.succ) *
            (T (u 0) * ∏ j : Fin n, T (u j.succ)) := by
      apply tsum_congr
      intro u
      have hs : (v + ∑ j, u j) = v + u 0 + ∑ j : Fin n, u j.succ := by
        rw [Fin.sum_univ_succ]
        abel
      rw [hs, Fin.prod_univ_succ]
    _ = ∑' p : V × (Fin n → V),
          B (v + p.1 + ∑ j, p.2 j) * (T p.1 * ∏ j, T (p.2 j)) :=
      Equiv.tsum_eq (finConsEquiv n)
        (fun p : V × (Fin n → V) =>
          B (v + p.1 + ∑ j, p.2 j) * (T p.1 * ∏ j, T (p.2 j)))
    _ = ∑' y : V, ∑' u : Fin n → V,
          B (v + y + ∑ j, u j) * (T y * ∏ j, T (u j)) := ENNReal.tsum_prod'
    _ = ∑' y : V, T y * pathE T B n (v + y) := by
      apply tsum_congr
      intro y
      unfold pathE
      calc
        (∑' u : Fin n → V, B (v + y + ∑ j, u j) * (T y * ∏ j, T (u j))) =
            ∑' u : Fin n → V, T y * (B (v + y + ∑ j, u j) * ∏ j, T (u j)) :=
          tsum_congr fun u => by ring
        _ = T y * ∑' u : Fin n → V, B (v + y + ∑ j, u j) * ∏ j, T (u j) :=
          ENNReal.tsum_mul_left

/-- The path recursion written using the translation-invariant two-point kernel. -/
theorem pathE_succ_kernel {V : Type*} [AddCommGroup V] (k : V → V → ℝ≥0∞)
    (T B : V → ℝ≥0∞) (hk : ∀ a b, k a b = T (b - a)) (n : ℕ) (v : V) :
    pathE T B (n + 1) v = ∑' w : V, k v w * pathE T B n w := by
  rw [pathE_succ]
  calc
    (∑' y : V, T y * pathE T B n (v + y)) =
        ∑' y : V, k v (v + y) * pathE T B n (v + y) := by
      apply tsum_congr
      intro y
      rw [hk v (v + y), add_sub_cancel_left]
    _ = ∑' w : V, k v w * pathE T B n w :=
      Equiv.tsum_eq (translateEquiv v) (fun w : V => k v w * pathE T B n w)

/-- The length-one path functional. -/
theorem pathE_one {V : Type*} [AddCommGroup V] (T B : V → ℝ≥0∞) (v : V) :
    pathE T B 1 v = ∑' y : V, B (v + y) * T y := by
  have h := pathE_succ T B 0 v
  simp only [zero_add, pathE_zero] at h
  rw [h]
  apply tsum_congr
  intro y
  exact mul_comm _ _

end PercLib.CriticalLRP.I59


namespace PercLib.CriticalLRP.I59

open PercLib.CriticalLRP
open PercLib.CriticalLRP.TreeExpansion

/-- Interchange an infinite sum with a finite sum of extended nonnegative reals. -/
theorem tsum_finite_sum {V ι : Type*} [Fintype ι] (F : ι → V → ℝ≥0∞) :
    (∑' v, ∑ i, F i v) = ∑ i, ∑' v, F i v := by
  calc
    (∑' v, ∑ i, F i v) = ∑' v, ∑' i, F i v :=
      tsum_congr fun v => (tsum_fintype (fun i => F i v)).symm
    _ = ∑' i, ∑' v, F i v := ENNReal.tsum_comm
    _ = ∑ i, ∑' v, F i v := tsum_fintype (fun i => ∑' v, F i v)

/-- Isolate one coordinate of a product over a finite family of independent increments. -/
theorem tsum_pi_mul_prod {V ι : Type*} [Fintype ι]
    (T g : V → ℝ≥0∞) (j : ι) :
    (∑' u : ι → V, g (u j) * ∏ i, T (u i)) =
      (∑' y : V, g y * T y) * (∑' y : V, T y) ^ (Fintype.card ι - 1) := by
  classical
  calc
    (∑' u : ι → V, g (u j) * ∏ i, T (u i)) =
        ∑' u : ι → V, (g (u j) * T (u j)) * ∏ i : {i // i ≠ j}, T (u i.1) := by
      apply tsum_congr
      intro u
      rw [Fintype.prod_eq_mul_prod_subtype_ne (fun i => T (u i)) j]
      ring
    _ = ∑' p : V × ({i // i ≠ j} → V),
          (g p.1 * T p.1) * ∏ i, T (p.2 i) :=
      Equiv.tsum_eq (Equiv.funSplitAt j V)
        (fun p : V × ({i // i ≠ j} → V) =>
          (g p.1 * T p.1) * ∏ i, T (p.2 i))
    _ = ∑' y : V, ∑' u : {i // i ≠ j} → V,
          (g y * T y) * ∏ i, T (u i) := ENNReal.tsum_prod'
    _ = ∑' y : V, (g y * T y) * (∑' z : V, T z) ^ (Fintype.card {i // i ≠ j}) := by
      apply tsum_congr
      intro y
      rw [ENNReal.tsum_mul_left, tsum_pi_prod, Finset.prod_const, Finset.card_univ]
    _ = (∑' y : V, g y * T y) * (∑' y : V, T y) ^ (Fintype.card {i // i ≠ j}) :=
      ENNReal.tsum_mul_right
    _ = (∑' y : V, g y * T y) * (∑' y : V, T y) ^ (Fintype.card ι - 1) := by
      rw [Fintype.card_subtype_compl (fun i => i = j)]
      simp

/-- The full `m+1`-term marked-path estimate.  Subadditivity is used exactly once,
through the same real-exponent path inequality as in the source. -/
theorem pathE_bound {V : Type*} [AddCommGroup V] (T : V → ℝ≥0∞) (A : V → ℝ) (o : V)
    (hA0 : ∀ a, 0 ≤ A a) (hzero : A 0 = 0)
    (hsub : ∀ a b, A (a + b) ≤ A a + A b)
    (hper : ∀ y, T (y - o) = T y) {p : ℝ} (hp : 0 ≤ p) (m : ℕ) :
    pathE T (fun y => ENNReal.ofReal (A y ^ p)) (m + 1) o ≤
      ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ (max p 1)) *
        (∑' y : V, T y) ^ m * ∑' y : V, ENNReal.ofReal (A y ^ p) * T y := by
  classical
  let B : V → ℝ≥0∞ := fun y => ENNReal.ofReal (A y ^ p)
  let S : ℝ≥0∞ := ∑' y : V, T y
  let Q : ℝ≥0∞ := ∑' y : V, B y * T y
  let c : ℝ≥0∞ := ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ (max (p - 1) 0))
  have hc : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ (max (p - 1) 0) := Real.rpow_nonneg (by positivity) _
  have hshift : (∑' y : V, B (o + y) * T y) = Q := by
    calc
      (∑' y : V, B (o + y) * T y) = ∑' y : V, B (o + y) * T (o + y) := by
        apply tsum_congr
        intro y
        have hTy : T y = T (o + y) := by
          rw [← hper (o + y), add_sub_cancel_left]
        rw [hTy]
      _ = ∑' z : V, B z * T z :=
        Equiv.tsum_eq (translateEquiv o) (fun z : V => B z * T z)
      _ = Q := rfl
  have hstep : ∀ u : Fin (m + 1) → V,
      B (o + ∑ j, u j) ≤ c * ∑ j : Fin (m + 1),
        B ((Fin.cons (o + u 0) (fun i => u i.succ) : Fin (m + 1) → V) j) := by
    intro u
    have hsum : (∑ j : Fin (m + 1),
        (Fin.cons (o + u 0) (fun i => u i.succ) : Fin (m + 1) → V) j) = o + ∑ j, u j := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      abel
    have hr : A (o + ∑ j, u j) ^ p ≤ ((m + 1 : ℕ) : ℝ) ^ (max (p - 1) 0) *
        ∑ j : Fin (m + 1),
          A ((Fin.cons (o + u 0) (fun i => u i.succ) : Fin (m + 1) → V) j) ^ p := by
      rw [← hsum]
      exact path_rpow_le hA0 hzero hsub hp (Nat.succ_le_succ (Nat.zero_le m)) _
    change ENNReal.ofReal (A (o + ∑ j, u j) ^ p) ≤ _
    rw [show (∑ j : Fin (m + 1),
        B ((Fin.cons (o + u 0) (fun i => u i.succ) : Fin (m + 1) → V) j)) =
        ∑ j : Fin (m + 1), ENNReal.ofReal
          (A ((Fin.cons (o + u 0) (fun i => u i.succ) : Fin (m + 1) → V) j) ^ p) from rfl]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => Real.rpow_nonneg (hA0 _) _),
      ← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal hr
  have hcoord : ∀ (j : Fin (m + 1)) (g : V → ℝ≥0∞),
      (∑' u : Fin (m + 1) → V, g (u j) * ∏ i, T (u i)) =
        (∑' y : V, g y * T y) * S ^ m := by
    intro j g
    rw [tsum_pi_mul_prod]
    simp [S]
  have hj0 : (∑' u : Fin (m + 1) → V,
      B ((Fin.cons (o + u 0) (fun i => u i.succ) : Fin (m + 1) → V) 0) *
        ∏ i, T (u i)) = Q * S ^ m := by
    simp only [Fin.cons_zero]
    rw [hcoord 0 (fun y => B (o + y)), hshift]
  have hjs : ∀ i : Fin m, (∑' u : Fin (m + 1) → V,
      B ((Fin.cons (o + u 0) (fun i => u i.succ) : Fin (m + 1) → V) i.succ) *
        ∏ i, T (u i)) = Q * S ^ m := by
    intro i
    simp only [Fin.cons_succ]
    rw [hcoord i.succ B]
  change pathE T B (m + 1) o ≤ _ * S ^ m * Q
  rw [show ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ (max p 1)) =
      (m + 1 : ℕ) * c by
    have hr := natCast_rpow_max (Nat.succ_le_succ (Nat.zero_le m)) p
    have hre := congrArg ENNReal.ofReal hr
    simp only [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] at hre
    exact hre]
  unfold pathE
  calc
    (∑' u : Fin (m + 1) → V, B (o + ∑ j, u j) * ∏ j, T (u j)) ≤
        ∑' u : Fin (m + 1) → V,
          (c * ∑ j : Fin (m + 1),
            B ((Fin.cons (o + u 0) (fun i => u i.succ) : Fin (m + 1) → V) j)) *
            ∏ i, T (u i) := by
      apply ENNReal.tsum_le_tsum
      intro u
      gcongr
      exact hstep u
    _ = c * ∑ j : Fin (m + 1), ∑' u : Fin (m + 1) → V,
          B ((Fin.cons (o + u 0) (fun i => u i.succ) : Fin (m + 1) → V) j) *
            ∏ i, T (u i) := by
      have hmove : ∀ u : Fin (m + 1) → V,
          (c * ∑ j : Fin (m + 1),
            B ((Fin.cons (o + u 0) (fun i => u i.succ) : Fin (m + 1) → V) j)) *
              ∏ i, T (u i) =
            c * ∑ j : Fin (m + 1),
              (B ((Fin.cons (o + u 0) (fun i => u i.succ) : Fin (m + 1) → V) j) *
                ∏ i, T (u i)) := by
        intro u
        rw [mul_assoc, Finset.sum_mul]
      rw [tsum_congr hmove, ENNReal.tsum_mul_left, tsum_finite_sum]
    _ = c * (Q * S ^ m + (m : ℝ≥0∞) * (Q * S ^ m)) := by
      rw [Fin.sum_univ_succ, hj0]
      rw [Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => hjs i)]
      simp [nsmul_eq_mul]
    _ = ((m + 1 : ℕ) : ℝ≥0∞) * c * S ^ m * Q := by
      push_cast
      ring

end PercLib.CriticalLRP.I59


namespace PercLib.CriticalLRP.I59

open PercLib.CriticalLRP
open PercLib.CriticalLRP.TreeExpansion
open PercLib.CriticalLRP.TreeExpansion.RTree

/-- Exact weighted marked-leaf factorization of a countable canonical tree diagram. -/
theorem tsum_wtE_weighted {V : Type*} [Countable V] [AddCommGroup V]
    (k : V → V → ℝ≥0∞) (T B : V → ℝ≥0∞)
    (hk : ∀ a b, k a b = T (b - a)) (S : ℝ≥0∞)
    (hS : ∀ v, ∑' y : V, k v y = S) (α : Type*) :
    ∀ (t : RTree α) (q : t.LeafPos) (v : V),
      (∑' y : t.LeafPos → V, B (y q) * I417Base.wtE k t y v) =
        S ^ (2 * t.numLeaves - 1 - t.depth q) * pathE T B (t.depth q) v := by
  classical
  intro t
  induction t with
  | leaf a =>
      intro q v
      cases q
      have hL : (∑' y : (leaf a).LeafPos → V,
          B (y ⟨⟩) * I417Base.wtE k (leaf a) y v) = ∑' z : V, B z * k v z := by
        refine (Equiv.tsum_eq (Equiv.funUnique PUnit V)
          (fun z : V => B z * k v z)).trans ?_
        exact tsum_congr fun _ => rfl
      have hk2 : (∑' z : V, B z * k v z) = ∑' y : V, B (v + y) * T y := by
        rw [← Equiv.tsum_eq (translateEquiv v) (fun z : V => B z * k v z)]
        apply tsum_congr
        intro y
        change B (v + y) * k v (v + y) = B (v + y) * T y
        rw [hk v (v + y), add_sub_cancel_left]
      have hd : 2 * (leaf a).numLeaves - 1 - (leaf a).depth (⟨⟩ : (leaf a).LeafPos) = 0 := by
        simp [RTree.depth]
      rw [hL, hk2, hd, pow_zero, one_mul]
      exact (pathE_one T B v).symm
  | node l r ihl ihr =>
      intro q v
      rcases q with q | q
      · have hsplit : (∑' y : (node l r).LeafPos → V,
            B (y (Sum.inl q)) * I417Base.wtE k (node l r) y v) =
            ∑' a : l.LeafPos → V, ∑' b : r.LeafPos → V, ∑' u : V,
              k v u * (B (a q) * I417Base.wtE k l a u) * I417Base.wtE k r b u := by
          calc
            (∑' y : (node l r).LeafPos → V,
                B (y (Sum.inl q)) * I417Base.wtE k (node l r) y v) =
                ∑' y : (node l r).LeafPos → V, ∑' u : V,
                  k v u * (B (y (Sum.inl q)) *
                    I417Base.wtE k l (fun p => y (Sum.inl p)) u) *
                    I417Base.wtE k r (fun p => y (Sum.inr p)) u := by
              apply tsum_congr
              intro y
              simp only [I417Base.wtE]
              rw [← ENNReal.tsum_mul_left]
              apply tsum_congr
              intro u
              ring
            _ = ∑' a : l.LeafPos → V, ∑' b : r.LeafPos → V, ∑' u : V,
                  k v u * (B (a q) * I417Base.wtE k l a u) *
                    I417Base.wtE k r b u :=
              I417Base.tsum_sumArrow
                (F := fun (a : l.LeafPos → V) (b : r.LeafPos → V) => ∑' u : V,
                  k v u * (B (a q) * I417Base.wtE k l a u) * I417Base.wtE k r b u)
        rw [hsplit, RTree.tsum_tsum_tsum_factor]
        have hstep : ∀ u : V,
            (∑' a : l.LeafPos → V, B (a q) * I417Base.wtE k l a u) =
              S ^ (2 * l.numLeaves - 1 - l.depth q) * pathE T B (l.depth q) u :=
          fun u => ihl q u
        have hunmarked : ∀ u : V, (∑' b : r.LeafPos → V, I417Base.wtE k r b u) =
            S ^ (2 * r.numLeaves - 1) := fun u => RTree.tsum_wtE_eq k S hS r u
        simp_rw [hstep, hunmarked]
        let C : ℝ≥0∞ := S ^ (2 * l.numLeaves - 1 - l.depth q) *
          S ^ (2 * r.numLeaves - 1)
        calc
          (∑' u : V, k v u *
              ((S ^ (2 * l.numLeaves - 1 - l.depth q) * pathE T B (l.depth q) u) *
                S ^ (2 * r.numLeaves - 1))) =
              C * ∑' u : V, k v u * pathE T B (l.depth q) u := by
            rw [← ENNReal.tsum_mul_left]
            apply tsum_congr
            intro u
            dsimp [C]
            ring
          _ = C * pathE T B (l.depth q + 1) v := by
            rw [pathE_succ_kernel k T B hk]
          _ = S ^ (2 * (node l r).numLeaves - 1 - (node l r).depth (Sum.inl q)) *
              pathE T B ((node l r).depth (Sum.inl q)) v := by
            have hidx : (2 * l.numLeaves - 1 - l.depth q) + (2 * r.numLeaves - 1) =
                2 * (node l r).numLeaves - 1 - (node l r).depth (Sum.inl q) := by
              have h1 := RTree.numLeaves_pos l
              have h2 := RTree.numLeaves_pos r
              have h3 := RTree.depth_le_numLeaves l q
              have h4 : (node l r).depth (Sum.inl q) = l.depth q + 1 := rfl
              have h5 := RTree.numLeaves_node l r
              omega
            change C * pathE T B (l.depth q + 1) v = _
            dsimp [C]
            rw [← pow_add, hidx]
            rfl
      · have hsplit : (∑' y : (node l r).LeafPos → V,
            B (y (Sum.inr q)) * I417Base.wtE k (node l r) y v) =
            ∑' a : l.LeafPos → V, ∑' b : r.LeafPos → V, ∑' u : V,
              k v u * I417Base.wtE k l a u * (B (b q) * I417Base.wtE k r b u) := by
          calc
            (∑' y : (node l r).LeafPos → V,
                B (y (Sum.inr q)) * I417Base.wtE k (node l r) y v) =
                ∑' y : (node l r).LeafPos → V, ∑' u : V,
                  k v u * I417Base.wtE k l (fun p => y (Sum.inl p)) u *
                    (B (y (Sum.inr q)) * I417Base.wtE k r (fun p => y (Sum.inr p)) u) := by
              apply tsum_congr
              intro y
              simp only [I417Base.wtE]
              rw [← ENNReal.tsum_mul_left]
              apply tsum_congr
              intro u
              ring
            _ = ∑' a : l.LeafPos → V, ∑' b : r.LeafPos → V, ∑' u : V,
                  k v u * I417Base.wtE k l a u * (B (b q) * I417Base.wtE k r b u) :=
              I417Base.tsum_sumArrow
                (F := fun (a : l.LeafPos → V) (b : r.LeafPos → V) => ∑' u : V,
                  k v u * I417Base.wtE k l a u * (B (b q) * I417Base.wtE k r b u))
        rw [hsplit, RTree.tsum_tsum_tsum_factor]
        have hstep : ∀ u : V,
            (∑' b : r.LeafPos → V, B (b q) * I417Base.wtE k r b u) =
              S ^ (2 * r.numLeaves - 1 - r.depth q) * pathE T B (r.depth q) u :=
          fun u => ihr q u
        have hunmarked : ∀ u : V, (∑' a : l.LeafPos → V, I417Base.wtE k l a u) =
            S ^ (2 * l.numLeaves - 1) := fun u => RTree.tsum_wtE_eq k S hS l u
        simp_rw [hstep, hunmarked]
        let C : ℝ≥0∞ := S ^ (2 * l.numLeaves - 1) *
          S ^ (2 * r.numLeaves - 1 - r.depth q)
        calc
          (∑' u : V, k v u *
              (S ^ (2 * l.numLeaves - 1) *
                (S ^ (2 * r.numLeaves - 1 - r.depth q) * pathE T B (r.depth q) u))) =
              C * ∑' u : V, k v u * pathE T B (r.depth q) u := by
            rw [← ENNReal.tsum_mul_left]
            apply tsum_congr
            intro u
            dsimp [C]
            ring
          _ = C * pathE T B (r.depth q + 1) v := by
            rw [pathE_succ_kernel k T B hk]
          _ = S ^ (2 * (node l r).numLeaves - 1 - (node l r).depth (Sum.inr q)) *
              pathE T B ((node l r).depth (Sum.inr q)) v := by
            have hidx : (2 * l.numLeaves - 1) + (2 * r.numLeaves - 1 - r.depth q) =
                2 * (node l r).numLeaves - 1 - (node l r).depth (Sum.inr q) := by
              have h1 := RTree.numLeaves_pos l
              have h2 := RTree.numLeaves_pos r
              have h3 := RTree.depth_le_numLeaves r q
              have h4 : (node l r).depth (Sum.inr q) = r.depth q + 1 := rfl
              have h5 := RTree.numLeaves_node l r
              omega
            change C * pathE T B (r.depth q + 1) v = _
            dsimp [C]
            rw [← pow_add, hidx]
            rfl

/-- The weighted factorization transported to the paper's finite leaf labels. -/
theorem tsum_wtE_weighted_labelled {V : Type*} [Countable V] [AddCommGroup V]
    (k : V → V → ℝ≥0∞) (T B : V → ℝ≥0∞)
    (hk : ∀ a b, k a b = T (b - a)) (S : ℝ≥0∞)
    (hS : ∀ v, ∑' y : V, k v y = S) {n : ℕ} {t : RTree (Fin n)}
    (ht : FullyLabelled t) (q : t.LeafPos) (v : V) :
    (∑' x : Fin n → V, B (x (t.leafOfPos q)) *
        I417Base.wtE k t (fun r => x (t.leafOfPos r)) v) =
      S ^ (2 * n - 1 - t.depth q) * pathE T B (t.depth q) v := by
  classical
  have hbij : Function.Bijective t.leafOfPos :=
    ⟨leafOfPos_injective ht.1,
      fun a => exists_leafOfPos t a (mem_leaves_of_fullyLabelled ht a)⟩
  have hlen : t.numLeaves = n := by
    have h := ht.2
    rw [Fintype.card_fin] at h
    exact h
  let e : t.LeafPos ≃ Fin n := Equiv.ofBijective t.leafOfPos hbij
  have h1 : (∑' x : Fin n → V, B (x (t.leafOfPos q)) *
      I417Base.wtE k t (fun r => x (t.leafOfPos r)) v) =
      ∑' x : Fin n → V,
        B ((Equiv.arrowCongr e (Equiv.refl V)).symm x q) *
          I417Base.wtE k t
            (fun r => (Equiv.arrowCongr e (Equiv.refl V)).symm x r) v := by
    apply tsum_congr
    intro x
    rfl
  rw [h1]
  refine (Equiv.tsum_eq (Equiv.arrowCongr e (Equiv.refl V)).symm
    (fun y : t.LeafPos → V => B (y q) * I417Base.wtE k t y v)).trans ?_
  have h := tsum_wtE_weighted k T B hk S hS (Fin n) t q v
  rwa [hlen] at h

/-- One fully labelled tree obeys the marked-leaf bound with coefficient `n^max(p,1)`. -/
theorem wtE_weighted_le {V : Type*} [Countable V] [AddCommGroup V]
    (k : V → V → ℝ≥0∞) (T : V → ℝ≥0∞) (o : V)
    (hk : ∀ a b, k a b = T (b - a)) (S : ℝ≥0∞)
    (hS : ∀ v, ∑' y : V, k v y = S) (hper : ∀ y, T (y - o) = T y)
    (A : V → ℝ) (hA0 : ∀ y, 0 ≤ A y) (hzero : A 0 = 0)
    (hsub : ∀ a b, A (a + b) ≤ A a + A b) {p : ℝ} (hp : 0 ≤ p)
    {n : ℕ} (hn : 1 ≤ n) (i : Fin n) {t : RTree (Fin n)} (ht : FullyLabelled t) :
    (∑' x : Fin n → V, ENNReal.ofReal (A (x i) ^ p) *
        I417Base.wtE k t (fun r => x (t.leafOfPos r)) o) ≤
      ENNReal.ofReal ((n : ℝ) ^ (max p 1)) * S ^ (2 * n - 2) *
        ∑' y : V, ENNReal.ofReal (A y ^ p) * T y := by
  classical
  let B : V → ℝ≥0∞ := fun y => ENNReal.ofReal (A y ^ p)
  let Q : ℝ≥0∞ := ∑' y : V, B y * T y
  obtain ⟨q, hq⟩ := exists_leafOfPos t i (mem_leaves_of_fullyLabelled ht i)
  have hfac : (∑' x : Fin n → V, B (x i) *
      I417Base.wtE k t (fun r => x (t.leafOfPos r)) o) =
      S ^ (2 * n - 1 - t.depth q) * pathE T B (t.depth q) o := by
    have h := tsum_wtE_weighted_labelled k T B hk S hS ht q o
    rwa [hq] at h
  have hdepth1 : 1 ≤ t.depth q := RTree.one_le_depth t q
  have hdepthn : t.depth q ≤ n := RTree.depth_le_of_fullyLabelled ht q
  have hTS : (∑' y : V, T y) = S := by
    calc
      (∑' y : V, T y) = ∑' y : V, T (y - o) :=
        tsum_congr fun y => (hper y).symm
      _ = ∑' y : V, k o y := tsum_congr fun y => (hk o y).symm
      _ = S := hS o
  have hps := pathE_bound T A o hA0 hzero hsub hper hp (t.depth q - 1)
  rw [Nat.sub_add_cancel hdepth1] at hps
  change pathE T B (t.depth q) o ≤ _ at hps
  rw [hTS, show (∑' y : V, ENNReal.ofReal (A y ^ p) * T y) = Q from rfl] at hps
  have hmono : ENNReal.ofReal ((t.depth q : ℝ) ^ (max p 1)) ≤
      ENNReal.ofReal ((n : ℝ) ^ (max p 1)) :=
    ENNReal.ofReal_le_ofReal (rpow_max_le_of_le hdepthn p)
  have hedge : S ^ (2 * n - 1 - t.depth q) * S ^ (t.depth q - 1) = S ^ (2 * n - 2) := by
    rw [← pow_add]
    congr 1
    omega
  change (∑' x : Fin n → V, B (x i) *
    I417Base.wtE k t (fun r => x (t.leafOfPos r)) o) ≤ _ * _ * Q
  rw [hfac]
  calc
    S ^ (2 * n - 1 - t.depth q) * pathE T B (t.depth q) o ≤
        S ^ (2 * n - 1 - t.depth q) *
          (ENNReal.ofReal ((t.depth q : ℝ) ^ (max p 1)) * S ^ (t.depth q - 1) * Q) := by
      gcongr
    _ = ENNReal.ofReal ((t.depth q : ℝ) ^ (max p 1)) *
          (S ^ (2 * n - 1 - t.depth q) * S ^ (t.depth q - 1)) * Q := by ring
    _ ≤ ENNReal.ofReal ((n : ℝ) ^ (max p 1)) *
          (S ^ (2 * n - 1 - t.depth q) * S ^ (t.depth q - 1)) * Q := by
      gcongr
    _ = ENNReal.ofReal ((n : ℝ) ^ (max p 1)) * S ^ (2 * n - 2) * Q := by
      rw [hedge]

end PercLib.CriticalLRP.I59


namespace PercLib.CriticalLRP.I59

open PercLib.CriticalLRP
open PercLib.CriticalLRP.TreeExpansion
open PercLib.CriticalLRP.TreeExpansion.RTree

/-- The marked-leaf estimate over one representative of every non-plane tree shape. -/
theorem transversal_weighted_le {V : Type*} [Countable V] [AddCommGroup V]
    (k : V → V → ℝ≥0∞) (T : V → ℝ≥0∞) (o : V)
    (hk : ∀ a b, k a b = T (b - a)) (S : ℝ≥0∞)
    (hS : ∀ v, ∑' y : V, k v y = S) (hper : ∀ y, T (y - o) = T y)
    (A : V → ℝ) (hA0 : ∀ y, 0 ≤ A y) (hzero : A 0 = 0)
    (hsub : ∀ a b, A (a + b) ≤ A a + A b) {p : ℝ} (hp : 0 ≤ p)
    {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (∑' x : Fin n → V, ENNReal.ofReal (A (x i) ^ p) *
        ∑ r ∈ RTree.transversal (Fin n),
          I417Base.wtE k r (fun q => x (r.leafOfPos q)) o) ≤
      (VolumeMoments.M (n - 1) : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ) ^ (max p 1)) *
        S ^ (2 * n - 2) * ∑' y : V, ENNReal.ofReal (A y ^ p) * T y := by
  classical
  let C : ℝ≥0∞ := ENNReal.ofReal ((n : ℝ) ^ (max p 1)) * S ^ (2 * n - 2) *
    ∑' y : V, ENNReal.ofReal (A y ^ p) * T y
  have hswap : (∑' x : Fin n → V, ENNReal.ofReal (A (x i) ^ p) *
      ∑ r ∈ RTree.transversal (Fin n),
        I417Base.wtE k r (fun q => x (r.leafOfPos q)) o) =
      ∑ r ∈ RTree.transversal (Fin n), ∑' x : Fin n → V,
        ENNReal.ofReal (A (x i) ^ p) *
          I417Base.wtE k r (fun q => x (r.leafOfPos q)) o := by
    calc
      (∑' x : Fin n → V, ENNReal.ofReal (A (x i) ^ p) *
          ∑ r ∈ RTree.transversal (Fin n),
            I417Base.wtE k r (fun q => x (r.leafOfPos q)) o) =
          ∑' x : Fin n → V, ∑' r : {r : RTree (Fin n) // r ∈ RTree.transversal (Fin n)},
            ENNReal.ofReal (A (x i) ^ p) *
              I417Base.wtE k r.1 (fun q => x (r.1.leafOfPos q)) o := by
        apply tsum_congr
        intro x
        rw [Finset.mul_sum, tsum_fintype]
        exact (Finset.sum_coe_sort _ _).symm
      _ = ∑' r : {r : RTree (Fin n) // r ∈ RTree.transversal (Fin n)},
            ∑' x : Fin n → V, ENNReal.ofReal (A (x i) ^ p) *
              I417Base.wtE k r.1 (fun q => x (r.1.leafOfPos q)) o :=
        ENNReal.tsum_comm
      _ = ∑ r ∈ RTree.transversal (Fin n), ∑' x : Fin n → V,
            ENNReal.ofReal (A (x i) ^ p) *
              I417Base.wtE k r (fun q => x (r.leafOfPos q)) o := by
        rw [tsum_fintype]
        exact Finset.sum_coe_sort (RTree.transversal (Fin n))
          (fun r => ∑' x : Fin n → V, ENNReal.ofReal (A (x i) ^ p) *
            I417Base.wtE k r (fun q => x (r.leafOfPos q)) o)
  rw [hswap]
  calc
    (∑ r ∈ RTree.transversal (Fin n), ∑' x : Fin n → V,
        ENNReal.ofReal (A (x i) ^ p) *
          I417Base.wtE k r (fun q => x (r.leafOfPos q)) o) ≤
        ∑ _r ∈ RTree.transversal (Fin n), C := by
      apply Finset.sum_le_sum
      intro r hr
      exact wtE_weighted_le k T o hk S hS hper A hA0 hzero hsub hp hn i
        (RTree.fullyLabelled_of_mem_transversal hr)
    _ = (VolumeMoments.M (n - 1) : ℝ≥0∞) * C := by
      rw [Finset.sum_const, nsmul_eq_mul,
        RTree.transversal_card_fin_eq_dfactorial n hn]
    _ = (VolumeMoments.M (n - 1) : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ) ^ (max p 1)) *
        S ^ (2 * n - 2) * ∑' y : V, ENNReal.ofReal (A y ^ p) * T y := by
      dsimp [C]
      ring

/-- The direct spatial tree-graph estimate for positive total exponent.  Its right side
uses the first weighted spatial moments; the printed larger moments are handled separately. -/
theorem weighted_labelled_sum_le_of_pos {V : Type*} [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval) (hπ : ∀ e, π e < 1) (o : V)
    (k : V → V → ℝ≥0∞) (T : V → ℝ≥0∞)
    (hk : ∀ a b, k a b = T (b - a)) (hper : ∀ y, T (y - o) = T y)
    (hprob : ∀ a b, edgeMeasure π (connSet a b) = k a b)
    {n : ℕ} (hn : 1 ≤ n) (q : Fin n → ℝ) (A : Fin n → V → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hP : 0 < ∑ i, q i)
    (hA0 : ∀ i y, 0 ≤ A i y) (hzero : ∀ i, A i 0 = 0)
    (hsub : ∀ i a b, A i (a + b) ≤ A i a + A i b) :
    (∑' x : Fin n → V, (∏ i, ENNReal.ofReal (A i (x i) ^ q i)) *
        edgeMeasure π (I417A.labelEvent o x)) ≤
      (VolumeMoments.M (n - 1) : ℝ≥0∞) *
        ENNReal.ofReal ((n : ℝ) ^ (max (∑ i, q i) 1)) *
        (∑' y : V, T y) ^ (2 * n - 2) *
        (Finset.univ.sup fun i => ∑' y : V,
          ENNReal.ofReal (A i y ^ (∑ j, q j)) * T y) := by
  classical
  let P : ℝ := ∑ i, q i
  let S : ℝ≥0∞ := ∑' y : V, T y
  have hSrow : ∀ v, ∑' y : V, k v y = S := by
    intro v
    calc
      (∑' y : V, k v y) = ∑' y : V, edgeMeasure π (connSet v y) :=
        tsum_congr fun y => (hprob v y).symm
      _ = ∑' z : V, T z :=
        CanonAtlas.Measure.rowSum_const_of_translationInvariant π T
          (fun a b => (hprob a b).trans (hk a b)) v
      _ = S := rfl
  let Q : Fin n → ℝ≥0∞ := fun i => ∑' y : V, ENNReal.ofReal (A i y ^ P) * T y
  let C : ℝ≥0∞ := (VolumeMoments.M (n - 1) : ℝ≥0∞) *
    ENNReal.ofReal ((n : ℝ) ^ (max P 1)) * S ^ (2 * n - 2)
  have hP0 : 0 ≤ P := hP.le
  have hgm : ∀ x : Fin n → V,
      (∏ i, ENNReal.ofReal (A i (x i) ^ q i)) ≤
        ∑ i, ENNReal.ofReal (q i / P) * ENNReal.ofReal (A i (x i) ^ P) := by
    intro x
    have hr := prod_rpow_le_sum_div (fun i => A i (x i)) q (fun i => hA0 i (x i)) hq hP
    have hreal : (∏ i, A i (x i) ^ q i) ≤
        ∑ i, (q i / P) * A i (x i) ^ P := by
      exact hr
    calc
      (∏ i, ENNReal.ofReal (A i (x i) ^ q i)) =
          ENNReal.ofReal (∏ i, A i (x i) ^ q i) :=
        (ENNReal.ofReal_prod_of_nonneg
          (fun i _ => Real.rpow_nonneg (hA0 i (x i)) _)).symm
      _ ≤ ENNReal.ofReal (∑ i, (q i / P) * A i (x i) ^ P) :=
        ENNReal.ofReal_le_ofReal hreal
      _ = ∑ i, ENNReal.ofReal (q i / P) * ENNReal.ofReal (A i (x i) ^ P) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        · apply Finset.sum_congr rfl
          intro i hi
          exact ENNReal.ofReal_mul (div_nonneg (hq i) hP0)
        · intro i hi
          exact mul_nonneg (div_nonneg (hq i) hP0)
            (Real.rpow_nonneg (hA0 i (x i)) _)
  have hweights : (∑ i, ENNReal.ofReal (q i / P)) = 1 := by
    have hr : (∑ i, q i / P) = 1 := by
      rw [← Finset.sum_div]
      exact div_self hP.ne'
    calc
      (∑ i, ENNReal.ofReal (q i / P)) = ENNReal.ofReal (∑ i, q i / P) :=
        (ENNReal.ofReal_sum_of_nonneg
          (fun i _ => div_nonneg (hq i) hP0)).symm
      _ = ENNReal.ofReal 1 := congrArg ENNReal.ofReal hr
      _ = 1 := ENNReal.ofReal_one
  calc
    (∑' x : Fin n → V, (∏ i, ENNReal.ofReal (A i (x i) ^ q i)) *
        edgeMeasure π (I417A.labelEvent o x)) ≤
        ∑' x : Fin n → V, (∑ i, ENNReal.ofReal (q i / P) *
          ENNReal.ofReal (A i (x i) ^ P)) * edgeMeasure π (I417A.labelEvent o x) := by
      apply ENNReal.tsum_le_tsum
      intro x
      gcongr
      exact hgm x
    _ = ∑ i, ENNReal.ofReal (q i / P) * ∑' x : Fin n → V,
          ENNReal.ofReal (A i (x i) ^ P) * edgeMeasure π (I417A.labelEvent o x) := by
      have hrewrite : ∀ x : Fin n → V,
          (∑ i, ENNReal.ofReal (q i / P) * ENNReal.ofReal (A i (x i) ^ P)) *
            edgeMeasure π (I417A.labelEvent o x) =
          ∑ i, ENNReal.ofReal (q i / P) *
            (ENNReal.ofReal (A i (x i) ^ P) * edgeMeasure π (I417A.labelEvent o x)) := by
        intro x
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      rw [tsum_congr hrewrite, tsum_finite_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [ENNReal.tsum_mul_left]
    _ ≤ ∑ i, ENNReal.ofReal (q i / P) * ∑' x : Fin n → V,
          ENNReal.ofReal (A i (x i) ^ P) *
            ∑ r ∈ RTree.transversal (Fin n),
              I417Base.wtE k r (fun p => x (r.leafOfPos p)) o := by
      apply Finset.sum_le_sum
      intro i hi
      gcongr
      have hker : (fun a b => edgeMeasure π (connSet a b)) = k := by
        funext a b
        exact hprob a b
      rw [← hker]
      exact CanonAtlas.Measure.measure_labelEvent_le_wtE_transversal_bk π hπ hn o x
    _ ≤ ∑ i, ENNReal.ofReal (q i / P) * (C * (Finset.univ.sup Q)) := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        ENNReal.ofReal (q i / P) *
            (∑' x : Fin n → V, ENNReal.ofReal (A i (x i) ^ P) *
              ∑ r ∈ RTree.transversal (Fin n),
                I417Base.wtE k r (fun p => x (r.leafOfPos p)) o) ≤
            ENNReal.ofReal (q i / P) * (C * Q i) := by
          gcongr
          have h := transversal_weighted_le k T o hk S hSrow hper (A i)
            (hA0 i) (hzero i) (hsub i) hP0 hn i
          change _ ≤ C * Q i
          exact h
        _ ≤ ENNReal.ofReal (q i / P) * (C * (Finset.univ.sup Q)) := by
          gcongr
          exact Finset.le_sup (Finset.mem_univ i)
    _ = (VolumeMoments.M (n - 1) : ℝ≥0∞) *
        ENNReal.ofReal ((n : ℝ) ^ (max (∑ i, q i) 1)) * S ^ (2 * n - 2) *
          (Finset.univ.sup fun i => ∑' y : V,
            ENNReal.ofReal (A i y ^ (∑ j, q j)) * T y) := by
      rw [← Finset.sum_mul, hweights, one_mul]

end PercLib.CriticalLRP.I59


namespace PercLib.CriticalLRP.I59

open PercLib.CriticalLRP
open PercLib.CriticalLRP.TreeExpansion
open PercLib.CriticalLRP.TreeExpansion.RTree

/-- The zero-total-exponent endpoint, proved without normalizing by the total exponent. -/
theorem weighted_labelled_sum_le_of_zero {V : Type*} [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval) (hπ : ∀ e, π e < 1) (o : V)
    (k : V → V → ℝ≥0∞) (T : V → ℝ≥0∞)
    (hk : ∀ a b, k a b = T (b - a))
    (hprob : ∀ a b, edgeMeasure π (connSet a b) = k a b)
    {n : ℕ} (hn : 1 ≤ n) (q : Fin n → ℝ) (A : Fin n → V → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hP : ∑ i, q i = 0) :
    (∑' x : Fin n → V, (∏ i, ENNReal.ofReal (A i (x i) ^ q i)) *
        edgeMeasure π (I417A.labelEvent o x)) ≤
      (VolumeMoments.M (n - 1) : ℝ≥0∞) *
        ENNReal.ofReal ((n : ℝ) ^ (max (∑ i, q i) 1)) *
        (∑' y : V, T y) ^ (2 * n - 2) *
        (Finset.univ.sup fun i => ∑' y : V,
          ENNReal.ofReal (A i y ^ (∑ j, q j)) * T y) := by
  classical
  let S : ℝ≥0∞ := ∑' y : V, T y
  have hSrow : ∀ v, ∑' y : V, k v y = S := by
    intro v
    calc
      (∑' y : V, k v y) = ∑' y : V, edgeMeasure π (connSet v y) :=
        tsum_congr fun y => (hprob v y).symm
      _ = ∑' z : V, T z :=
        CanonAtlas.Measure.rowSum_const_of_translationInvariant π T
          (fun a b => (hprob a b).trans (hk a b)) v
      _ = S := rfl
  have hqi : ∀ i, q i = 0 := by
    intro i
    have hi := Finset.single_le_sum (fun j _ => hq j) (Finset.mem_univ i)
    rw [hP] at hi
    exact le_antisymm hi (hq i)
  have hQi : ∀ i, (∑' y : V, ENNReal.ofReal (A i y ^ (∑ j, q j)) * T y) = S := by
    intro i
    simp [hP, S]
  have hQ : (Finset.univ.sup fun i => ∑' y : V,
      ENNReal.ofReal (A i y ^ (∑ j, q j)) * T y) = S := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i hi
      rw [hQi i]
    · let i0 : Fin n := ⟨0, hn⟩
      have hle := Finset.le_sup (f := fun i : Fin n => ∑' y : V,
        ENNReal.ofReal (A i y ^ (∑ j, q j)) * T y) (Finset.mem_univ i0)
      rwa [hQi i0] at hle
  have hprod : ∀ x : Fin n → V, (∏ i, ENNReal.ofReal (A i (x i) ^ q i)) = 1 := by
    intro x
    apply Finset.prod_eq_one
    intro i hi
    rw [hqi i, Real.rpow_zero, ENNReal.ofReal_one]
  have hSprob : ∀ v, ∑' y : V, edgeMeasure π (connSet v y) = S := by
    intro v
    calc
      (∑' y : V, edgeMeasure π (connSet v y)) = ∑' y : V, k v y :=
        tsum_congr fun y => hprob v y
      _ = S := hSrow v
  have hbase := CanonAtlas.Measure.tsum_labelEvent_le_dfactorial π hπ hn o S hSprob
  have hnpow : S ^ (2 * n - 2) * S = S ^ (2 * n - 1) := by
    calc
      S ^ (2 * n - 2) * S = S ^ (2 * n - 2) * S ^ 1 := by simp
      _ = S ^ ((2 * n - 2) + 1) := (pow_add _ _ _).symm
      _ = S ^ (2 * n - 1) := by congr 1; omega
  rw [hQ, hP, max_eq_right zero_le_one, Real.rpow_one, ENNReal.ofReal_natCast]
  have hL : (∑' x : Fin n → V, (∏ i, ENNReal.ofReal (A i (x i) ^ q i)) *
      edgeMeasure π (I417A.labelEvent o x)) =
      ∑' x : Fin n → V, edgeMeasure π (I417A.labelEvent o x) := by
    apply tsum_congr
    intro x
    rw [hprod x, one_mul]
  rw [hL]
  calc
    (∑' x : Fin n → V, edgeMeasure π (I417A.labelEvent o x)) ≤
        (VolumeMoments.M (n - 1) : ℝ≥0∞) * S ^ (2 * n - 1) := hbase
    _ = 1 * ((VolumeMoments.M (n - 1) : ℝ≥0∞) * S ^ (2 * n - 1)) := by simp
    _ ≤ (n : ℝ≥0∞) * ((VolumeMoments.M (n - 1) : ℝ≥0∞) * S ^ (2 * n - 1)) := by
      gcongr
      exact_mod_cast hn
    _ = (VolumeMoments.M (n - 1) : ℝ≥0∞) * (n : ℝ≥0∞) * S ^ (2 * n - 2) * S := by
      rw [← hnpow]
      ring

/-- The direct infinite-lattice spatial tree-graph estimate for every nonnegative exponent
family, including total exponent zero. -/
theorem weighted_labelled_sum_le {V : Type*} [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval) (hπ : ∀ e, π e < 1) (o : V)
    (k : V → V → ℝ≥0∞) (T : V → ℝ≥0∞)
    (hk : ∀ a b, k a b = T (b - a)) (hper : ∀ y, T (y - o) = T y)
    (hprob : ∀ a b, edgeMeasure π (connSet a b) = k a b)
    {n : ℕ} (hn : 1 ≤ n) (q : Fin n → ℝ) (A : Fin n → V → ℝ)
    (hq : ∀ i, 0 ≤ q i)
    (hA0 : ∀ i y, 0 ≤ A i y) (hzero : ∀ i, A i 0 = 0)
    (hsub : ∀ i a b, A i (a + b) ≤ A i a + A i b) :
    (∑' x : Fin n → V, (∏ i, ENNReal.ofReal (A i (x i) ^ q i)) *
        edgeMeasure π (I417A.labelEvent o x)) ≤
      (VolumeMoments.M (n - 1) : ℝ≥0∞) *
        ENNReal.ofReal ((n : ℝ) ^ (max (∑ i, q i) 1)) *
        (∑' y : V, T y) ^ (2 * n - 2) *
        (Finset.univ.sup fun i => ∑' y : V,
          ENNReal.ofReal (A i y ^ (∑ j, q j)) * T y) := by
  classical
  by_cases hP0 : (∑ i, q i) = 0
  · exact weighted_labelled_sum_le_of_zero π hπ o k T hk hprob hn q A hq hP0
  · have hP : 0 < ∑ i, q i :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hq i) (Ne.symm hP0)
    exact weighted_labelled_sum_le_of_pos π hπ o k T hk hper hprob hn q A hq hP
      hA0 hzero hsub

end PercLib.CriticalLRP.I59


namespace PercLib.CriticalLRP.I59

open PercLib.CriticalLRP
open PercLib.CriticalLRP.TreeExpansion

/-- The source's weighted sum over `n` labelled points of the cluster, written using its
joint connection-event indicators so that infinite clusters require no case split. -/
noncomputable def clusterWeightedSum {V : Type*} [Countable V] (o : V) {n : ℕ}
    (W : (Fin n → V) → ℝ≥0∞) (ω : Config V) : ℝ≥0∞ :=
  ∑' x : Fin n → V, W x * (I417A.labelEvent o x).indicator (fun _ => 1) ω

/-- The weighted sum over one labelled point of a cluster. -/
noncomputable def clusterSpatialSum {V : Type*} [Countable V]
    (B : V → ℝ≥0∞) (o : V) (ω : Config V) : ℝ≥0∞ :=
  ∑' y : V, B y * (cluster ω o).indicator (fun _ => 1) y

/-- Tonelli expansion of the labelled cluster sum into joint connection probabilities. -/
theorem lintegral_clusterWeightedSum {V : Type*} [Countable V]
    (π : Sym2 V → unitInterval) (o : V) {n : ℕ} (W : (Fin n → V) → ℝ≥0∞) :
    (∫⁻ ω, clusterWeightedSum o W ω ∂(edgeMeasure π)) =
      ∑' x : Fin n → V, W x * edgeMeasure π (I417A.labelEvent o x) := by
  unfold clusterWeightedSum
  rw [lintegral_tsum]
  · apply tsum_congr
    intro x
    calc
      (∫⁻ ω, W x * (I417A.labelEvent o x).indicator (fun _ => 1) ω ∂(edgeMeasure π)) =
          ∫⁻ ω, (I417A.labelEvent o x).indicator (fun _ => W x) ω ∂(edgeMeasure π) := by
        apply lintegral_congr
        intro ω
        by_cases h : ω ∈ I417A.labelEvent o x <;> simp [Set.indicator, h]
      _ = W x * edgeMeasure π (I417A.labelEvent o x) :=
        lintegral_indicator_const (I417A.measurableSet_labelEvent o x) _
  · intro x
    exact (measurable_const.mul (measurable_const.indicator
      (I417A.measurableSet_labelEvent o x))).aemeasurable

/-- Tonelli expansion of the one-point weighted cluster sum. -/
theorem lintegral_clusterSpatialSum {V : Type*} [Countable V]
    (π : Sym2 V → unitInterval) (B : V → ℝ≥0∞) (o : V) :
    (∫⁻ ω, clusterSpatialSum B o ω ∂(edgeMeasure π)) =
      ∑' y : V, B y * edgeMeasure π (connSet o y) := by
  unfold clusterSpatialSum
  rw [lintegral_tsum]
  · apply tsum_congr
    intro y
    calc
      (∫⁻ ω, B y * (cluster ω o).indicator (fun _ => 1) y ∂(edgeMeasure π)) =
          ∫⁻ ω, (cluster ω o).indicator (fun _ => B y) y ∂(edgeMeasure π) := by
        apply lintegral_congr
        intro ω
        by_cases h : y ∈ cluster ω o <;> simp [Set.indicator, h]
      _ = B y * edgeMeasure π (connSet o y) :=
        lintegral_indicator_const (measurableSet_cluster_mem o y) _
  · intro y
    exact (measurable_const.mul (measurable_const.indicator
      (measurableSet_cluster_mem o y))).aemeasurable

/-- The first spatial moment is dominated by the corresponding printed cluster-volume
multiple, because every cluster contains its root and hence has extended cardinality at least 1. -/
theorem clusterSpatialSum_le_pow_mul {V : Type*} [Countable V]
    (B : V → ℝ≥0∞) (o : V) (ω : Config V) (n : ℕ) :
    clusterSpatialSum B o ω ≤
      Percolation.cardFun (cluster ω o) ^ (n - 1) * clusterSpatialSum B o ω := by
  have hc : (1 : ℝ≥0∞) ≤ Percolation.cardFun (cluster ω o) ^ (n - 1) :=
    one_le_pow₀ (Hrest.MomentFiniteness.one_le_cardFun o ω)
  calc
    clusterSpatialSum B o ω = 1 * clusterSpatialSum B o ω := by simp
    _ ≤ Percolation.cardFun (cluster ω o) ^ (n - 1) * clusterSpatialSum B o ω := by
      gcongr

/-- The complete printed moment-shape inequality on a countable native translation-invariant
law.  All expectations are genuine extended-real expectations on the original infinite model. -/
theorem weighted_cluster_expectation_le {V : Type*} [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval) (hπ : ∀ e, π e < 1) (o : V)
    (k : V → V → ℝ≥0∞) (T : V → ℝ≥0∞)
    (hk : ∀ a b, k a b = T (b - a)) (hper : ∀ y, T (y - o) = T y)
    (hprob : ∀ a b, edgeMeasure π (connSet a b) = k a b)
    {n : ℕ} (hn : 1 ≤ n) (q : Fin n → ℝ) (A : Fin n → V → ℝ)
    (hq : ∀ i, 0 ≤ q i)
    (hA0 : ∀ i y, 0 ≤ A i y) (hzero : ∀ i, A i 0 = 0)
    (hsub : ∀ i a b, A i (a + b) ≤ A i a + A i b) :
    (∫⁻ ω, clusterWeightedSum o (fun x => ∏ i, ENNReal.ofReal (A i (x i) ^ q i)) ω
        ∂(edgeMeasure π)) ≤
      (VolumeMoments.M (n - 1) : ℝ≥0∞) *
        ENNReal.ofReal ((n : ℝ) ^ (max (∑ i, q i) 1)) *
        (∑' y : V, T y) ^ (2 * n - 2) *
        (Finset.univ.sup fun i => ∫⁻ ω,
          Percolation.cardFun (cluster ω o) ^ (n - 1) *
            clusterSpatialSum (fun y => ENNReal.ofReal (A i y ^ (∑ j, q j))) o ω
          ∂(edgeMeasure π)) := by
  classical
  rw [lintegral_clusterWeightedSum]
  refine (weighted_labelled_sum_le π hπ o k T hk hper hprob hn q A hq hA0 hzero hsub).trans ?_
  have hprob0 : ∀ y, edgeMeasure π (connSet o y) = T y := by
    intro y
    rw [hprob, hk]
    exact hper y
  have hsup : (Finset.univ.sup fun i => ∑' y : V,
      ENNReal.ofReal (A i y ^ (∑ j, q j)) * T y) ≤
      (Finset.univ.sup fun i => ∫⁻ ω,
        Percolation.cardFun (cluster ω o) ^ (n - 1) *
          clusterSpatialSum (fun y => ENNReal.ofReal (A i y ^ (∑ j, q j))) o ω
        ∂(edgeMeasure π)) := by
    apply Finset.sup_le
    intro i hi
    calc
      (∑' y : V, ENNReal.ofReal (A i y ^ (∑ j, q j)) * T y) =
          ∫⁻ ω, clusterSpatialSum (fun y => ENNReal.ofReal (A i y ^ (∑ j, q j))) o ω
            ∂(edgeMeasure π) := by
        rw [lintegral_clusterSpatialSum]
        apply tsum_congr
        intro y
        rw [hprob0 y]
      _ ≤ ∫⁻ ω, Percolation.cardFun (cluster ω o) ^ (n - 1) *
          clusterSpatialSum (fun y => ENNReal.ofReal (A i y ^ (∑ j, q j))) o ω
          ∂(edgeMeasure π) := by
        apply lintegral_mono
        intro ω
        exact clusterSpatialSum_le_pow_mul _ o ω n
      _ ≤ (Finset.univ.sup fun i => ∫⁻ ω,
          Percolation.cardFun (cluster ω o) ^ (n - 1) *
            clusterSpatialSum (fun y => ENNReal.ofReal (A i y ^ (∑ j, q j))) o ω
          ∂(edgeMeasure π)) := Finset.le_sup (f := fun j : Fin n => ∫⁻ ω,
          Percolation.cardFun (cluster ω o) ^ (n - 1) *
            clusterSpatialSum (fun y => ENNReal.ofReal (A j y ^ (∑ j, q j))) o ω
          ∂(edgeMeasure π)) (Finset.mem_univ i)
  gcongr

end PercLib.CriticalLRP.I59


namespace PercLib.CriticalLRP.I59

/-- The standard real inner product of an integer lattice vector with a real vector. -/
def latticeDot {d : ℕ} (x : Fin d → ℤ) (u : Fin d → ℝ) : ℝ :=
  ∑ j, (x j : ℝ) * u j

@[simp] theorem latticeDot_zero {d : ℕ} (u : Fin d → ℝ) :
    latticeDot 0 u = 0 := by
  simp [latticeDot]

theorem latticeDot_add {d : ℕ} (x y : Fin d → ℤ) (u : Fin d → ℝ) :
    latticeDot (x + y) u = latticeDot x u + latticeDot y u := by
  simp only [latticeDot, Pi.add_apply, Int.cast_add, add_mul]
  exact Finset.sum_add_distrib

theorem abs_latticeDot_add_le {d : ℕ} (x y : Fin d → ℤ) (u : Fin d → ℝ) :
    |latticeDot (x + y) u| ≤ |latticeDot x u| + |latticeDot y u| := by
  rw [latticeDot_add]
  exact abs_add_le _ _

end PercLib.CriticalLRP.I59

namespace PercLib.CriticalLRP.Orchestration.SourceModelData

open scoped ENNReal NNReal BigOperators
open MeasureTheory
open PercLib.CriticalLRP
open PercLib.CriticalLRP.I59

/-- The cutoff opening profile at arbitrary intensity, not only at `betaCrit`. -/
noncomputable def cutProbAt (M : SourceModelData) (β : ℝ≥0) (r : ℝ) :
    Sym2 M.V → unitInterval :=
  bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) β

/-- **Lemma I.5.9 at the actual normalized source cutoff model.**  The theorem is stated
for arbitrary `β`, `r`; hence its hypothesis set includes the paper's `β,r ≥ 0` range.
The `meanVol` factor is exactly the extended first cluster moment, and every other factor
is evaluated on that same infinite-volume cutoff law. -/
theorem lemma_I_5_9 (M : SourceModelData) (β : ℝ≥0) (r : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (u : Fin n → (Fin M.d → ℝ)) (q : Fin n → ℝ)
    (hq : ∀ i, 0 ≤ q i) :
    (∫⁻ ω, clusterWeightedSum 0
        (fun x => ∏ i, ENNReal.ofReal (|latticeDot (x i) (u i)| ^ q i)) ω
        ∂(longRangeMeasure (M.cutKernel r) (M.cutKernel_nonneg r) β)) ≤
      (VolumeMoments.M (n - 1) : ℝ≥0∞) *
        ENNReal.ofReal ((n : ℝ) ^ (max (∑ i, q i) 1)) *
        (I417.meanVol (M.cutProbAt β r) 0) ^ (2 * n - 2) *
        (Finset.univ.sup fun i => ∫⁻ ω,
          Percolation.cardFun (cluster ω 0) ^ (n - 1) *
            clusterSpatialSum
              (fun y => ENNReal.ofReal (|latticeDot y (u i)| ^ (∑ j, q j))) 0 ω
          ∂(longRangeMeasure (M.cutKernel r) (M.cutKernel_nonneg r) β)) := by
  classical
  let π := M.cutProbAt β r
  let k : M.V → M.V → ℝ≥0∞ := fun a b => edgeMeasure π (connSet a b)
  let T : M.V → ℝ≥0∞ := fun y => k 0 y
  have hk : ∀ a b, k a b = T (b - a) := by
    intro a b
    exact twoPointFunction_eq_origin (KernelPower.cutKernel_shift M r)
      (M.cutKernel_nonneg r) β a b
  have hper : ∀ y, T (y - 0) = T y := by
    intro y
    exact (hk 0 y).symm
  have hprob : ∀ a b, edgeMeasure π (connSet a b) = k a b := by
    intro a b
    rfl
  have hπ : ∀ e, π e < 1 := by
    intro e
    exact bernoulliEdgeProb_lt_one (M.cutKernel_nonneg r) β e
  have h := weighted_cluster_expectation_le π hπ 0 k T hk hper hprob hn q
    (fun i y => |latticeDot y (u i)|) hq
    (fun i y => abs_nonneg _) (fun i => by simp)
    (fun i a b => abs_latticeDot_add_le a b (u i))
  change (∫⁻ ω, clusterWeightedSum 0
    (fun x => ∏ i, ENNReal.ofReal (|latticeDot (x i) (u i)| ^ q i)) ω
    ∂(edgeMeasure π)) ≤ _
  change (∫⁻ ω, clusterWeightedSum 0
    (fun x => ∏ i, ENNReal.ofReal (|latticeDot (x i) (u i)| ^ q i)) ω
    ∂(edgeMeasure π)) ≤ _ at h
  exact h

/-- The critical special case, with `meanVol` normalized to the model's `cutMoment 1`. -/
theorem lemma_I_5_9_critical (M : SourceModelData) (r : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (u : Fin n → (Fin M.d → ℝ)) (q : Fin n → ℝ)
    (hq : ∀ i, 0 ≤ q i) :
    (∫⁻ ω, clusterWeightedSum 0
        (fun x => ∏ i, ENNReal.ofReal (|latticeDot (x i) (u i)| ^ q i)) ω
        ∂(M.cutLaw r)) ≤
      (VolumeMoments.M (n - 1) : ℝ≥0∞) *
        ENNReal.ofReal ((n : ℝ) ^ (max (∑ i, q i) 1)) *
        (M.cutMoment 1 r) ^ (2 * n - 2) *
        (Finset.univ.sup fun i => ∫⁻ ω,
          Percolation.cardFun (cluster ω 0) ^ (n - 1) *
            clusterSpatialSum
              (fun y => ENNReal.ofReal (|latticeDot y (u i)| ^ (∑ j, q j))) 0 ω
          ∂(M.cutLaw r)) := by
  have hmean : I417.meanVol (M.cutProbAt M.betaCrit r) 0 = M.cutMoment 1 r := by
    rw [I417.meanVol, I417.tsum_connSet_eq_lintegral, SourceModelData.cutMoment,
      SourceModelData.cutLaw, longRangeMeasure]
    simp only [pow_one]
    rfl
  have h := lemma_I_5_9 M M.betaCrit r hn u q hq
  rw [hmean] at h
  exact h

end PercLib.CriticalLRP.Orchestration.SourceModelData


/-! ## Axiom audit

Every analytic, combinatorial and model-facing target is checked in the focused build log.
The allowed logical axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/
set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.I59.tsum_pi_prod_fin
#print axioms PercLib.CriticalLRP.I59.tsum_pi_prod
#print axioms PercLib.CriticalLRP.I59.pathE_zero
#print axioms PercLib.CriticalLRP.I59.pathE_succ
#print axioms PercLib.CriticalLRP.I59.pathE_succ_kernel
#print axioms PercLib.CriticalLRP.I59.pathE_one
#print axioms PercLib.CriticalLRP.I59.tsum_finite_sum
#print axioms PercLib.CriticalLRP.I59.tsum_pi_mul_prod
#print axioms PercLib.CriticalLRP.I59.pathE_bound
#print axioms PercLib.CriticalLRP.I59.tsum_wtE_weighted
#print axioms PercLib.CriticalLRP.I59.tsum_wtE_weighted_labelled
#print axioms PercLib.CriticalLRP.I59.wtE_weighted_le
#print axioms PercLib.CriticalLRP.I59.transversal_weighted_le
#print axioms PercLib.CriticalLRP.I59.weighted_labelled_sum_le_of_pos
#print axioms PercLib.CriticalLRP.I59.weighted_labelled_sum_le_of_zero
#print axioms PercLib.CriticalLRP.I59.weighted_labelled_sum_le
#print axioms PercLib.CriticalLRP.I59.lintegral_clusterWeightedSum
#print axioms PercLib.CriticalLRP.I59.lintegral_clusterSpatialSum
#print axioms PercLib.CriticalLRP.I59.clusterSpatialSum_le_pow_mul
#print axioms PercLib.CriticalLRP.I59.weighted_cluster_expectation_le
#print axioms PercLib.CriticalLRP.I59.latticeDot_zero
#print axioms PercLib.CriticalLRP.I59.latticeDot_add
#print axioms PercLib.CriticalLRP.I59.abs_latticeDot_add_le
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.lemma_I_5_9
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.lemma_I_5_9_critical
