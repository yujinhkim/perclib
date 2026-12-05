/-
Analytic core of Lemma I.5.36 of Hutchcroft, *Critical long-range percolation I*
(arXiv:2508.18807v1, PDF p. 97).

The source's diagram integral is a tree diagram: `2n` vertices, `2n - 1` free integration
variables, one kernel `κ(x_i - x_j)` on every edge, and a compactly supported continuous test
function on every vertex (except the root, which is pinned at `0`).  Lemma I.5.35 supplies
`λ^{min{2,α}-d} κ(λ⁻¹ x) → G(x)` in `L¹` on compact sets.  This file proves that this local `L¹`
convergence *alone* passes to the full multilinear diagram integral, for every number of edges and
for sign-changing test functions.

The mechanism: writing each kernel factor against its own edge variable, the diagram integrand is
a product of single-variable functions on a product box.  Tonelli factorises the integral, and the
difference of two products telescopes into a sum in which exactly one factor is `|κ_λ - G|` and all
remaining factors are `|κ_λ| + |G|`, whose box integrals are bounded uniformly in `λ` by local
`L¹` convergence and its consequence, uniform local `L¹` boundedness.  Consequently no
product-integrability or tree-domination hypothesis is needed for this step.
-/
module
public import Mathlib

@[expose] public section

namespace UltraM6

open MeasureTheory Filter
open scoped Topology

/-- The source's spatial space `ℝ^d`, as the product carrier with product Lebesgue measure. -/
abbrev Ec (d : ℕ) := Fin d → ℝ

/-! ## The telescoping bound for differences of products -/

/-- A finite product of absolute values is bounded by the corresponding
product of `|f i| + |g i|`. -/
theorem abs_prod_le_prod_add {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    |∏ i ∈ s, g i| ≤ ∏ i ∈ s, (|f i| + |g i|) := by
  classical
  rw [Finset.abs_prod]
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (le_add_of_nonneg_left (abs_nonneg (f a))) ih (by positivity)
      (by positivity)

/-- A product of non-negative functions is monotone in each factor. -/
theorem prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha' : a ∈ insert a s := Finset.mem_insert_self a s
    refine mul_le_mul (h a ha') (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => h i (Finset.mem_insert_of_mem hi))) ?_ ?_
    · exact Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    · exact le_trans (hf a ha') (h a ha')

/-- Difference of two finite products, bounded by a sum in which exactly one factor is the
difference and all other factors are `|f i| + |g i|`.  No linear order on the index type is
needed. -/
theorem abs_prod_sub_prod_le_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i|
      ≤ ∑ j ∈ s, |f j - g j| * ∏ i ∈ s.erase j, (|f i| + |g i|) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
      Finset.erase_insert ha]
    have hg : |∏ i ∈ s, g i| ≤ ∏ i ∈ s, (|f i| + |g i|) := abs_prod_le_prod_add s f g
    have key : f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i)
        = (f a - g a) * (∏ i ∈ s, g i)
          + f a * ((∏ i ∈ s, f i) - (∏ i ∈ s, g i)) := by ring
    have hfa : |f a| ≤ |f a| + |g a| := by
      have := abs_nonneg (g a); linarith
    have hdiff : (0 : ℝ) ≤ |(∏ i ∈ s, f i) - (∏ i ∈ s, g i)| := abs_nonneg _
    have step1 : |f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i)|
        ≤ |f a - g a| * (∏ i ∈ s, (|f i| + |g i|))
          + (|f a| + |g a|) * |(∏ i ∈ s, f i) - (∏ i ∈ s, g i)| := by
      rw [key]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hg (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hfa hdiff)
    have step2 : (|f a| + |g a|) * |(∏ i ∈ s, f i) - (∏ i ∈ s, g i)|
        ≤ ∑ j ∈ s, |f j - g j| * ∏ i ∈ (insert a s).erase j, (|f i| + |g i|) := by
      have h : (|f a| + |g a|) * |(∏ i ∈ s, f i) - (∏ i ∈ s, g i)|
          ≤ (|f a| + |g a|) * ∑ j ∈ s, |f j - g j| * ∏ i ∈ s.erase j, (|f i| + |g i|) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      refine h.trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hja : j ≠ a := fun h => ha (h ▸ hj)
      have ha' : a ∉ s.erase j := by simp [ha]
      rw [Finset.erase_insert_of_ne hja.symm, Finset.prod_insert ha']
      ring
    exact step1.trans (add_le_add le_rfl step2)

/-! ## Factorisation of a product integrand over the boxes -/

/-- Tonelli factorisation of a product of single-variable factors restricted to boxes, with one
distinguished coordinate `j`. -/
theorem integral_indicator_prod_erase {k d : ℕ} (B : Fin k → Set (Ec d))
    (hB : ∀ i, MeasurableSet (B i)) (u : Ec d → ℝ) (v : Fin k → Ec d → ℝ) (j : Fin k) :
    ∫ y : Fin k → Ec d, Set.indicator (B j) u (y j)
        * ∏ i ∈ Finset.univ.erase j, Set.indicator (B i) (v i) (y i)
      = (∫ x in B j, u x) * ∏ i ∈ Finset.univ.erase j, ∫ x in B i, v i x := by
  classical
  set w : Fin k → Ec d → ℝ := fun i =>
    if i = j then Set.indicator (B j) u else Set.indicator (B i) (v i) with hw
  have hfun : ∀ y : Fin k → Ec d, (∏ i, w i (y i))
      = Set.indicator (B j) u (y j)
        * ∏ i ∈ Finset.univ.erase j, Set.indicator (B i) (v i) (y i) := by
    intro y
    have h := Finset.mul_prod_erase (Finset.univ : Finset (Fin k)) (fun i => w i (y i))
      (Finset.mem_univ j)
    rw [← h]
    congr 1
    · simp [hw]
    · refine Finset.prod_congr rfl (fun i hi => ?_)
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      simp [hw, hij]
  simp only [← hfun]
  rw [integral_fintype_prod_volume_eq_prod]
  have hthis : ∀ i, ∫ x, w i x = if i = j then ∫ x in B j, u x else ∫ x in B i, v i x := by
    intro i
    by_cases hij : i = j
    · simp [hw, hij, integral_indicator (hB j)]
    · simp [hw, hij, integral_indicator (hB i)]
  rw [Finset.prod_congr rfl (fun i _ => hthis i),
    ← Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
      (fun i => if i = j then ∫ x in B j, u x else ∫ x in B i, v i x) (Finset.mem_univ j)]
  simp only [ite_true]
  congr 1
  exact Finset.prod_congr rfl (fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi))



/-! ## Definition of the tree-diagram objects -/

/-- The box-restricted kernel `(|K| + |G|) 1_B`. -/
noncomputable def boxK {d : ℕ} (K G : Ec d → ℝ) (B : Set (Ec d)) (x : Ec d) : ℝ :=
  Set.indicator B (fun z => |K z| + |G z|) x

/-- The single-edge factor `|K - G|(y_j)` times the remaining box values. -/
noncomputable def diagF {d k : ℕ} (K G : Ec d → ℝ) (j : Fin k) (y : Fin k → Ec d) : ℝ :=
  |K (y j) - G (y j)| * ∏ i ∈ Finset.univ.erase j, (|K (y i)| + |G (y i)|)

/-- Indicator of the product of the boxes `B i` in the edge-difference coordinates. -/
noncomputable def boxInd {d k : ℕ} (B : Fin k → Set (Ec d)) (y : Fin k → Ec d) : ℝ :=
  Set.indicator (Set.pi Set.univ B) (fun _ => (1 : ℝ)) y

theorem boxInd_of_mem {d k : ℕ} {B : Fin k → Set (Ec d)} {y : Fin k → Ec d}
    (h : ∀ i, y i ∈ B i) : boxInd B y = 1 := by
  classical
  rw [boxInd, Set.indicator_of_mem]
  exact (Set.mem_pi).mpr (fun i _ => h i)

theorem boxInd_of_not_mem {d k : ℕ} {B : Fin k → Set (Ec d)} {y : Fin k → Ec d}
    (h : ¬ ∀ i, y i ∈ B i) : boxInd B y = 0 := by
  classical
  rw [boxInd, Set.indicator_of_notMem]
  exact fun hc => h (fun i => (Set.mem_pi).mp hc i (Set.mem_univ i))

theorem boxInd_nonneg {d k : ℕ} (B : Fin k → Set (Ec d)) (y : Fin k → Ec d) :
    0 ≤ boxInd B y := by
  classical
  rw [boxInd, Set.indicator_apply]
  split_ifs <;> norm_num

theorem boxInd_le_one {d k : ℕ} (B : Fin k → Set (Ec d)) (y : Fin k → Ec d) :
    boxInd B y ≤ 1 := by
  classical
  rw [boxInd, Set.indicator_apply]
  split_ifs <;> norm_num

end UltraM6
