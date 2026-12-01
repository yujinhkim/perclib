/-
Gladkov's continuation/HK lower bound, Theorem 5.2 of arXiv:2408.08457v2.
The upper-monotone refinement case used in Section 6.2 is proved by structural
induction on the first tree.  The lower-monotone dual is recorded separately.
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.DecisionTree.HK.Continuation.Fibres
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Increasing-refinement continuation/HK

The old-root fibre decomposition and weighted Cauchy--Schwarz proof of the
increasing alternative of Gladkov Theorem 5.2.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open PercLib.Probability
open scoped ENNReal BigOperators

namespace PercLib.GladkovAmalgam.FiniteTree.GladkovCS

variable {ι : Type*}

/-- Weighted Cauchy--Schwarz over a finite type, with all finiteness premises
explicit. -/
theorem sum_sq_le_sum_mul_sum_of_finite {κ : Type*} [Fintype κ]
    (δ β j : κ → ℝ≥0∞) (hδ : ∀ i, δ i ≠ ∞) (hβ : ∀ i, β i ≠ ∞)
    (hj : ∀ i, j i ≠ ∞) (h : ∀ i, β i ^ 2 ≤ δ i * j i) :
    (∑ i, β i) ^ 2 ≤ (∑ i, δ i) * ∑ i, j i := by
  have hNN (i : κ) : (β i).toNNReal ^ 2 ≤
      (δ i).toNNReal * (j i).toNNReal := by
    have htop : δ i * j i ≠ ∞ := ENNReal.mul_ne_top (hδ i) (hj i)
    have hle := ENNReal.toNNReal_mono htop (h i)
    simpa only [ENNReal.toNNReal_pow, ENNReal.toNNReal_mul] using hle
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun _ _ => bot_le) (fun _ _ => bot_le) (fun i _ => hNN i)
  have hsumβ : (∑ i, (β i).toNNReal) = (∑ i, β i).toNNReal :=
    (ENNReal.toNNReal_sum (fun i _ => hβ i)).symm
  have hsumδ : (∑ i, (δ i).toNNReal) = (∑ i, δ i).toNNReal :=
    (ENNReal.toNNReal_sum (fun i _ => hδ i)).symm
  have hsumj : (∑ i, (j i).toNNReal) = (∑ i, j i).toNNReal :=
    (ENNReal.toNNReal_sum (fun i _ => hj i)).symm
  rw [hsumβ, hsumδ, hsumj] at hcs
  have hβtop : (∑ i, β i) ≠ ∞ := ENNReal.sum_ne_top.2 (fun i _ => hβ i)
  have hδtop : (∑ i, δ i) ≠ ∞ := ENNReal.sum_ne_top.2 (fun i _ => hδ i)
  have hjtop : (∑ i, j i) ≠ ∞ := ENNReal.sum_ne_top.2 (fun i _ => hj i)
  have hcoe := ENNReal.coe_le_coe.2 hcs
  simpa only [ENNReal.coe_pow, ENNReal.coe_mul, ENNReal.ofNNReal_finsetSum,
    ENNReal.coe_toNNReal hβtop, ENNReal.coe_toNNReal hδtop,
    ENNReal.coe_toNNReal hjtop] using hcoe

@[simp] theorem wt_ne_top (q : ι → unitInterval) (e : ι) (b : Bool) :
    wt q e b ≠ ∞ := by
  cases b <;> simp [wt]

/-- Freshness restricts to any smaller ancestor list. -/
theorem fresh_of_subset {t : FiniteTree ι} {seen seen' : List ι}
    (hsub : seen' ⊆ seen) (hf : Fresh seen t) : Fresh seen' t := by
  induction t generalizing seen seen' with
  | stop => trivial
  | node f c k ih =>
      refine ⟨fun hm => hf.1 (hsub hm), ?_⟩
      intro b₁ b₂
      exact ih b₁ b₂ (List.cons_subset_cons f hsub) (hf.2 b₁ b₂)

/-- **Gladkov Theorem 5.2, increasing-refinement case**, in the equivalent
division-free form.  `t₁` decides `A`, its continuation `t₂` decides `B`, and
`B = A ∩ D` for an increasing event `D`.  No upper-closed hypothesis is made
on `A` or `B`; this is essential for the first-hit route events. -/
theorem continuation_hk_sq_of_isUpperSet [Finite ι] (q : ι → unitInterval) :
    ∀ (t₁ t₂ : FiniteTree ι), Continues t₁ t₂ → AllS t₁ →
      WellFormed t₁ → WellFormed t₂ →
      ∀ {A B D : Set (Set ι)}, Decides t₁ A → Decides t₂ B →
        B = A ∩ D → IsUpperSet D →
        prodBernoulli q B ^ 2 ≤ prodBernoulli q A *
          prodBernoulli (twoProfile q) (joint t₂ B B) := by
  intro t₁
  induction t₁ with
  | stop =>
      intro t₂ hcont hS hf₁ hf₂ A B D hdec₁ hdec₂ hBD hD
      rcases decides_stop_eq_empty_or_univ hdec₁ with hA | hA
      · subst A
        simp [hBD]
      · have hBup : IsUpperSet B := by
          rw [hBD, hA]
          simpa using hD
        have hk := prodBernoulli_finiteTree_hk t₂ hf₂ q hBup hBup
        simpa [hA, pow_two] using hk
  | node e c k₁ ih =>
      intro t₂ hcont hS hf₁ hf₂ A B D hdec₁ hdec₂ hBD hD
      cases t₂ with
      | stop => exact hcont.elim
      | node f d k₂ =>
          obtain ⟨rfl, rfl, hcont⟩ := hcont
          have hc : c = true := hS.1
          subst c
          have hlocal (b₁ b₂ : Bool) :
              prodBernoulli q (slice e b₁ B) ^ 2 ≤
                prodBernoulli q (slice e b₁ A) *
                  prodBernoulli (twoProfile q)
                    (joint (k₂ b₁ b₂) (slice e b₁ B) (slice e b₁ B)) :=
            ih b₁ b₂ (k₂ b₁ b₂) (hcont b₁ b₂) (hS.2 b₁ b₂)
              (fresh_of_subset (by simp) (hf₁.2 b₁ b₂))
              (fresh_of_subset (by simp) (hf₂.2 b₁ b₂))
              (decides_slice_node hf₁ hdec₁ b₁ b₂)
              (decides_slice_node hf₂ hdec₂ b₁ b₂)
              (by rw [hBD, slice_inter]) (isUpperSet_slice hD e b₁)
          have hw : (∑ b : Bool, wt q e b) = 1 := by
            simpa [add_comm] using wt_false_add_true q e
          have hAgg (b₁ : Bool) :
              prodBernoulli q (slice e b₁ B) ^ 2 ≤
                prodBernoulli q (slice e b₁ A) *
                  ∑ b₂ : Bool, wt q e b₂ *
                    prodBernoulli (twoProfile q)
                      (joint (k₂ b₁ b₂) (slice e b₁ B) (slice e b₁ B)) := by
            calc
              prodBernoulli q (slice e b₁ B) ^ 2 =
                  ∑ b₂ : Bool, wt q e b₂ * prodBernoulli q (slice e b₁ B) ^ 2 := by
                rw [← Finset.sum_mul, hw, one_mul]
              _ ≤ ∑ b₂ : Bool, wt q e b₂ *
                    (prodBernoulli q (slice e b₁ A) *
                      prodBernoulli (twoProfile q)
                        (joint (k₂ b₁ b₂) (slice e b₁ B) (slice e b₁ B))) := by
                exact Finset.sum_le_sum (fun b₂ _ =>
                  mul_le_mul_right (hlocal b₁ b₂) _)
              _ = prodBernoulli q (slice e b₁ A) *
                    ∑ b₂ : Bool, wt q e b₂ *
                      prodBernoulli (twoProfile q)
                        (joint (k₂ b₁ b₂) (slice e b₁ B) (slice e b₁ B)) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro b₂ hb₂
                ring
          have hOuter (b₁ : Bool) :
              (wt q e b₁ * prodBernoulli q (slice e b₁ B)) ^ 2 ≤
                (wt q e b₁ * prodBernoulli q (slice e b₁ A)) *
                  ∑ b₂ : Bool, (wt q e b₁ * wt q e b₂) *
                    prodBernoulli (twoProfile q)
                      (joint (k₂ b₁ b₂) (slice e b₁ B) (slice e b₁ B)) := by
            have hγ : (∑ b₂ : Bool, (wt q e b₁ * wt q e b₂) *
                  prodBernoulli (twoProfile q)
                    (joint (k₂ b₁ b₂) (slice e b₁ B) (slice e b₁ B))) =
                wt q e b₁ * ∑ b₂ : Bool, wt q e b₂ *
                  prodBernoulli (twoProfile q)
                    (joint (k₂ b₁ b₂) (slice e b₁ B) (slice e b₁ B)) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro b₂ hb₂
              ring
            calc
              (wt q e b₁ * prodBernoulli q (slice e b₁ B)) ^ 2 =
                  (wt q e b₁) ^ 2 * prodBernoulli q (slice e b₁ B) ^ 2 := by ring
              _ ≤ (wt q e b₁) ^ 2 *
                    (prodBernoulli q (slice e b₁ A) *
                      ∑ b₂ : Bool, wt q e b₂ *
                        prodBernoulli (twoProfile q)
                          (joint (k₂ b₁ b₂) (slice e b₁ B) (slice e b₁ B))) :=
                mul_le_mul_right (hAgg b₁) _
              _ = (wt q e b₁ * prodBernoulli q (slice e b₁ A)) *
                    ∑ b₂ : Bool, (wt q e b₁ * wt q e b₂) *
                      prodBernoulli (twoProfile q)
                        (joint (k₂ b₁ b₂) (slice e b₁ B) (slice e b₁ B)) := by
                rw [hγ]
                ring
          have hδ (b₁ : Bool) :
              wt q e b₁ * prodBernoulli q (slice e b₁ A) ≠ ∞ :=
            ENNReal.mul_ne_top (wt_ne_top q e b₁) (measure_ne_top _ _)
          have hβ (b₁ : Bool) :
              wt q e b₁ * prodBernoulli q (slice e b₁ B) ≠ ∞ :=
            ENNReal.mul_ne_top (wt_ne_top q e b₁) (measure_ne_top _ _)
          have hj (b₁ : Bool) :
              (∑ b₂ : Bool, (wt q e b₁ * wt q e b₂) *
                prodBernoulli (twoProfile q)
                  (joint (k₂ b₁ b₂) (slice e b₁ B) (slice e b₁ B))) ≠ ∞ := by
            apply ENNReal.sum_ne_top.2
            intro b₂ hb₂
            exact ENNReal.mul_ne_top
              (ENNReal.mul_ne_top (wt_ne_top q e b₁) (wt_ne_top q e b₂))
              (measure_ne_top _ _)
          have hcs := sum_sq_le_sum_mul_sum_of_finite
            (fun b₁ => wt q e b₁ * prodBernoulli q (slice e b₁ A))
            (fun b₁ => wt q e b₁ * prodBernoulli q (slice e b₁ B))
            (fun b₁ => ∑ b₂ : Bool, (wt q e b₁ * wt q e b₂) *
              prodBernoulli (twoProfile q)
                (joint (k₂ b₁ b₂) (slice e b₁ B) (slice e b₁ B)))
            hδ hβ hj hOuter
          calc
            prodBernoulli q B ^ 2 =
                (∑ b₁ : Bool, wt q e b₁ * prodBernoulli q (slice e b₁ B)) ^ 2 :=
              congrArg (fun x => x ^ 2) (prodBernoulli_eq_sum_weight_slice q e B)
            _ ≤ (∑ b₁ : Bool, wt q e b₁ * prodBernoulli q (slice e b₁ A)) *
                  ∑ b₁ : Bool, ∑ b₂ : Bool, (wt q e b₁ * wt q e b₂) *
                    prodBernoulli (twoProfile q)
                      (joint (k₂ b₁ b₂) (slice e b₁ B) (slice e b₁ B)) := hcs
            _ = prodBernoulli q A * prodBernoulli (twoProfile q)
                  (joint (node e true k₂) B B) := by
              rw [← prodBernoulli_eq_sum_weight_slice q e A,
                ← prodBernoulli_joint_node_true q e k₂ B (fun b₁ b₂ => hf₂.2 b₁ b₂)]

/-- Literal ratio conclusion of Gladkov Theorem 5.2 in the increasing case.
Zero-mass `A` is handled using `B ⊆ A`; no nonzero-history premise is added. -/
theorem continuation_hk_of_isUpperSet [Finite ι] (q : ι → unitInterval)
    (t₁ t₂ : FiniteTree ι) (hcont : Continues t₁ t₂) (hS : AllS t₁)
    (hf₁ : WellFormed t₁) (hf₂ : WellFormed t₂)
    {A B D : Set (Set ι)} (hdec₁ : Decides t₁ A) (hdec₂ : Decides t₂ B)
    (hBD : B = A ∩ D) (hD : IsUpperSet D) :
    prodBernoulli q B ^ 2 / prodBernoulli q A ≤
      prodBernoulli (twoProfile q) (joint t₂ B B) := by
  have hsq := continuation_hk_sq_of_isUpperSet q t₁ t₂ hcont hS hf₁ hf₂
    hdec₁ hdec₂ hBD hD
  by_cases hA : prodBernoulli q A = 0
  · have hsub : B ⊆ A := by rw [hBD]; exact Set.inter_subset_left
    have hB : prodBernoulli q B = 0 := measure_mono_null hsub hA
    simp [hA, hB]
  · rw [ENNReal.div_le_iff' hA (measure_ne_top _ _)]
    exact hsq

/-- Continuation is reflexive. -/
theorem continues_refl (t : FiniteTree ι) : Continues t t := by
  induction t with
  | stop => trivial
  | node e c k ih => exact ⟨rfl, rfl, fun b₁ b₂ => ih b₁ b₂⟩

/-- A one-query source leaf decides whether its edge is open in the first
configuration. -/
theorem decides_leaf_mem (e : ι) :
    Decides (leaf e true) {ω | e ∈ ω} := by
  rintro ν p ⟨hf, hstop⟩ η ⟨hf', hstop'⟩
  cases p with
  | nil => simp [subtree] at hstop
  | cons a p =>
      obtain ⟨b₁, b₂⟩ := a
      cases p with
      | nil =>
          change (e, false) ∈ ν ↔ (e, false) ∈ η
          rw [← bit_eq_true, ← bit_eq_true, hf.1, hf'.1]
      | cons a' p' =>
          exact hf.2.2.elim

/-- Non-vacuity on an arbitrary finite edge type: the first tree stops after
one genuine query, the continuation is nontrivial, and the ratio contains the
actual nontrivial marginal of that query rather than a universally certain
preliminary event. -/
example [Finite ι] (q : ι → unitInterval) (e : ι) :
    let A : Set (Set ι) := {ω | e ∈ ω}
    prodBernoulli q A ^ 2 / prodBernoulli q A ≤
      prodBernoulli (twoProfile q) (joint (leaf e true) A A) := by
  intro A
  apply continuation_hk_of_isUpperSet (D := Set.univ) q (leaf e true) (leaf e true)
    (continues_refl _) ⟨rfl, fun _ _ => trivial⟩
    ⟨by simp, fun _ _ => trivial⟩ ⟨by simp, fun _ _ => trivial⟩
    (decides_leaf_mem e) (decides_leaf_mem e) (by simp)
  exact isUpperSet_univ

end PercLib.GladkovAmalgam.FiniteTree.GladkovCS

set_option linter.hashCommand false

#print axioms PercLib.GladkovAmalgam.FiniteTree.GladkovCS.continuation_hk_sq_of_isUpperSet
#print axioms PercLib.GladkovAmalgam.FiniteTree.GladkovCS.continuation_hk_of_isUpperSet
#print axioms PercLib.GladkovAmalgam.FiniteTree.GladkovCS.decides_leaf_mem
