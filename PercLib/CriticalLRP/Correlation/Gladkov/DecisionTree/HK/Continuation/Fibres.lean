/-
Finite product-law calculations for Gladkov's Theorem 5.2.  Every identity is
proved by reindexing configuration atoms; no conditional-HK statement is assumed.
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.DecisionTree.HK.Continuation.Basic

/-!
# Exact product-law fibre calculations

Finite Bernoulli fibre weights and the exact sliced-joint mass identities used
by the continuation/HK induction.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open PercLib.Probability
open scoped ENNReal BigOperators

attribute [-instance] Fintype.subtypeEq

namespace PercLib.GladkovAmalgam.FiniteTree.GladkovCS

variable {ι : Type*}

@[simp] theorem bitOf_oneFibre_root {e : ι} (ρ : Set (OneOffEdge e)) (b : Bool) :
    bitOf (oneFibre ρ b) e = b := by
  cases b
  · exact bitOf_eq_false.2 (by simp [oneFibre])
  · exact bitOf_eq_true.2 (by simp [oneFibre])

@[simp] theorem bitOf_oneFibre_off {e : ι} (ρ : Set (OneOffEdge e)) (b : Bool)
    (i : OneOffEdge e) : bitOf (oneFibre ρ b) (i : ι) = bitOf (oneInflate ρ) (i : ι) := by
  apply bitOf_congr
  simp [oneFibre, mem_writeVertex_ne i.2]

/-- Exact atom-weight factorization on a single-copy fibre. -/
theorem prodBernoulli_singleton_oneFibre [Fintype ι] (q : ι → unitInterval) (e : ι)
    (ρ : Set (OneOffEdge e)) (b : Bool) :
    prodBernoulli q {oneFibre ρ b} = wt q e b * oneOffWeight q e ρ := by
  classical
  let f : ι → ℝ≥0∞ := fun i => wt q i (bitOf (oneFibre ρ b) i)
  have hsplit := Fintype.prod_subtype_mul_prod_subtype (fun i : ι => i = e) f
  have hOn : (∏ i : {i : ι // i = e}, f i) = wt q e b := by
    rw [Fintype.prod_subsingleton _ ⟨e, rfl⟩]
    simp [f]
  have hOff : (∏ i : OneOffEdge e, f i) = oneOffWeight q e ρ := by
    unfold oneOffWeight
    apply Finset.prod_congr rfl
    intro i hi
    simp [f]
  calc
    prodBernoulli q {oneFibre ρ b} = ∏ i, f i := prodBernoulli_singleton q _
    _ = (∏ i : {i : ι // i = e}, f i) * ∏ i : OneOffEdge e, f i := hsplit.symm
    _ = wt q e b * oneOffWeight q e ρ := by rw [hOn, hOff]

open Classical in
/-- Finite single-copy product mass as a sum of atom masses. -/
theorem prodBernoulli_one_eq_sum_ite [Fintype ι] (q : ι → unitInterval)
    (D : Set (Set ι)) :
    prodBernoulli q D = ∑ ω : Set ι, if ω ∈ D then prodBernoulli q {ω} else 0 := by
  rw [measure_eq_sum_filter]
  simp only [Finset.sum_filter]

open Classical in
/-- Reindex a single-copy product mass over the off-edge/root fibres. -/
theorem prodBernoulli_eq_sum_oneFibre [Fintype ι] (q : ι → unitInterval) (e : ι)
    (D : Set (Set ι)) :
    prodBernoulli q D = ∑ ρ : Set (OneOffEdge e), ∑ b : Bool,
      if oneFibre ρ b ∈ D then wt q e b * oneOffWeight q e ρ else 0 := by
  classical
  rw [prodBernoulli_one_eq_sum_ite]
  rw [← (oneFibreEquiv e).sum_comp
    (fun ω : Set ι => if ω ∈ D then prodBernoulli q {ω} else 0)]
  simp only [oneFibreEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ρ hρ
  apply Finset.sum_congr rfl
  intro b hb
  rw [prodBernoulli_singleton_oneFibre]
  by_cases hP : oneFibre ρ b ∈ D <;> simp [hP]

@[simp] theorem mem_slice_oneFibre {e : ι} (ρ : Set (OneOffEdge e))
    (A : Set (Set ι)) (b c : Bool) :
    oneFibre ρ c ∈ slice e b A ↔ oneFibre ρ b ∈ A := by
  simp only [slice, Set.mem_ofPred_eq, oneFibre, writeVertex_writeVertex]

open Classical in
/-- A one-coordinate slice has no residual root weight. -/
theorem prodBernoulli_slice [Fintype ι] (q : ι → unitInterval) (e : ι)
    (A : Set (Set ι)) (b : Bool) :
    prodBernoulli q (slice e b A) = ∑ ρ : Set (OneOffEdge e),
      if oneFibre ρ b ∈ A then oneOffWeight q e ρ else 0 := by
  classical
  rw [prodBernoulli_eq_sum_oneFibre]
  apply Finset.sum_congr rfl
  intro ρ hρ
  by_cases hP : oneFibre ρ b ∈ A
  · simp [hP, ← add_mul, add_comm, wt_false_add_true]
  · simp [hP]

open Classical in
/-- Total probability across the two values at one coordinate, in the exact
slice normalization used by the continuation induction. -/
theorem prodBernoulli_eq_sum_weight_slice [Finite ι] (q : ι → unitInterval)
    (e : ι) (A : Set (Set ι)) :
    prodBernoulli q A = ∑ b : Bool, wt q e b * prodBernoulli q (slice e b A) := by
  let _ := Fintype.ofFinite ι
  classical
  rw [prodBernoulli_eq_sum_oneFibre (e := e)]
  simp_rw [prodBernoulli_slice, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ρ hρ
  apply Finset.sum_congr rfl
  intro b hb
  by_cases hP : oneFibre ρ b ∈ A <;> simp [hP]

/-- Slicing erases any dependence of the amalgamation on an already-seen edge. -/
theorem writeVertex_evalFirst_fibre_of_mem_seen {seen : List ι} {t : FiniteTree ι}
    {ν : Set (ι × Bool)} {e : ι} (he : e ∈ seen) (hf : Fresh seen t)
    (b b₁ b₂ : Bool) :
    writeVertex e b (evalFirst t (fibre ν e b₁ b₂)) =
      writeVertex e b (evalFirst t ν) := by
  have hs := evalSet_fibre_of_mem_seen (ν := ν) he hf b₁ b₂
  ext i
  by_cases hie : i = e
  · subst i
    simp
  · rw [mem_writeVertex_ne hie, mem_writeVertex_ne hie]
    simp [evalFirst, amalFirst, hs, fibre_mem_of_ne hie]

/-- Membership in a sliced joint event is independent of both values at an
already-seen coordinate. -/
theorem joint_slice_fibre {seen : List ι} {t : FiniteTree ι}
    {ν : Set (ι × Bool)} {e : ι} (he : e ∈ seen) (hf : Fresh seen t)
    (A B : Set (Set ι)) (b b₁ b₂ : Bool) :
    fibre ν e b₁ b₂ ∈ joint t (slice e b A) (slice e b B) ↔
      ν ∈ joint t (slice e b A) (slice e b B) := by
  change (writeVertex e b (copy false (fibre ν e b₁ b₂)) ∈ A ∧
      writeVertex e b (evalFirst t (fibre ν e b₁ b₂)) ∈ B) ↔
    (writeVertex e b (copy false ν) ∈ A ∧ writeVertex e b (evalFirst t ν) ∈ B)
  rw [copy_false_fibre, writeVertex_writeVertex,
    writeVertex_evalFirst_fibre_of_mem_seen he hf]

open Classical in
/-- Exact sliced joint mass on off-edge fibres. -/
theorem prodBernoulli_slice_joint [Fintype ι] {seen : List ι} {t : FiniteTree ι}
    {e : ι} (he : e ∈ seen) (hf : Fresh seen t) (q : ι → unitInterval)
    (A B : Set (Set ι)) (b : Bool) :
    prodBernoulli (twoProfile q) (joint t (slice e b A) (slice e b B)) =
      ∑ ρ : Set (OffEdge e),
        if fibre (inflate ρ) e false false ∈ joint t (slice e b A) (slice e b B)
        then offWeight q e ρ else 0 := by
  classical
  rw [prodBernoulli_eq_sum_ite]
  rw [← (fibreEquiv e).sum_comp
    (fun ν : Set (ι × Bool) =>
      if ν ∈ joint t (slice e b A) (slice e b B)
      then prodBernoulli (twoProfile q) {ν} else 0)]
  simp only [fibreEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ρ hρ
  simp_rw [prodBernoulli_singleton_fibre]
  have hinv (b₁ b₂ : Bool) :
      fibre (inflate ρ) e b₁ b₂ ∈ joint t (slice e b A) (slice e b B) ↔
        fibre (inflate ρ) e false false ∈ joint t (slice e b A) (slice e b B) :=
    (joint_slice_fibre (ν := inflate ρ) he hf A B b b₁ b₂).trans
      (joint_slice_fibre (ν := inflate ρ) he hf A B b false false).symm
  simp_rw [hinv]
  by_cases hP : fibre (inflate ρ) e false false ∈
      joint t (slice e b A) (slice e b B)
  · simp only [hP, ite_true]
    simp_rw [← Finset.sum_mul]
    rw [← Fintype.sum_mul_sum]
    have hw : (∑ b : Bool, wt q e b) = 1 := by
      simpa [add_comm] using wt_false_add_true q e
    rw [hw, one_mul, one_mul]
  · simp [hP]

/-- The first and amalgamated membership at an all-`S` root are precisely the
corresponding sliced memberships in the selected child. -/
theorem joint_node_true_fibre (ν : Set (ι × Bool)) (e : ι)
    (k : Bool → Bool → FiniteTree ι) (B : Set (Set ι)) (b₁ b₂ : Bool) :
    fibre ν e b₁ b₂ ∈ joint (node e true k) B B ↔
      fibre ν e b₁ b₂ ∈ joint (k b₁ b₂) (slice e b₁ B) (slice e b₁ B) := by
  change (copy false (fibre ν e b₁ b₂) ∈ B ∧
      evalFirst (node e true k) (fibre ν e b₁ b₂) ∈ B) ↔
    (writeVertex e b₁ (copy false (fibre ν e b₁ b₂)) ∈ B ∧
      writeVertex e b₁ (evalFirst (k b₁ b₂) (fibre ν e b₁ b₂)) ∈ B)
  rw [evalFirst_node_true]
  simp only [bit_fibre_fst, bit_fibre_snd]
  rw [copy_false_fibre, writeVertex_idem]

open Classical in
/-- Root-fibre decomposition of the genuine finite-tree joint mass. -/
theorem prodBernoulli_joint_node_true [Finite ι] (q : ι → unitInterval) (e : ι)
    (k : Bool → Bool → FiniteTree ι) (B : Set (Set ι))
    (hf : ∀ b₁ b₂, Fresh [e] (k b₁ b₂)) :
    prodBernoulli (twoProfile q) (joint (node e true k) B B) =
      ∑ b₁ : Bool, ∑ b₂ : Bool, (wt q e b₁ * wt q e b₂) *
        prodBernoulli (twoProfile q)
          (joint (k b₁ b₂) (slice e b₁ B) (slice e b₁ B)) := by
  let _ := Fintype.ofFinite ι
  classical
  have hm (b₁ b₂ : Bool) := prodBernoulli_slice_joint
    (e := e) (seen := [e]) (t := k b₁ b₂) (by simp) (hf b₁ b₂) q B B b₁
  rw [prodBernoulli_eq_sum_ite]
  rw [← (fibreEquiv e).sum_comp
    (fun ν : Set (ι × Bool) => if ν ∈ joint (node e true k) B B
      then prodBernoulli (twoProfile q) {ν} else 0)]
  simp only [fibreEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type]
  simp_rw [prodBernoulli_singleton_fibre]
  simp_rw [hm]
  have hinv (ρ : Set (OffEdge e)) (b₁ b₂ : Bool) :
      fibre (inflate ρ) e b₁ b₂ ∈ joint (node e true k) B B ↔
        fibre (inflate ρ) e false false ∈
          joint (k b₁ b₂) (slice e b₁ B) (slice e b₁ B) :=
    (joint_node_true_fibre (inflate ρ) e k B b₁ b₂).trans
      ((joint_slice_fibre (ν := inflate ρ) (by simp) (hf b₁ b₂) B B b₁ b₁ b₂).trans
        (joint_slice_fibre (ν := inflate ρ) (by simp) (hf b₁ b₂) B B b₁ false false).symm)
  simp_rw [hinv]
  conv_rhs =>
    simp only [Finset.mul_sum, mul_ite, mul_zero]
  let F : Set (OffEdge e) → Bool → Bool → ℝ≥0∞ := fun ρ b₁ b₂ =>
    if fibre (inflate ρ) e false false ∈
        joint (k b₁ b₂) (slice e b₁ B) (slice e b₁ B)
    then (wt q e b₁ * wt q e b₂) * offWeight q e ρ else 0
  change (∑ ρ, ∑ b₁, ∑ b₂, F ρ b₁ b₂) = ∑ b₁, ∑ b₂, ∑ ρ, F ρ b₁ b₂
  calc
    (∑ ρ, ∑ b₁, ∑ b₂, F ρ b₁ b₂) = ∑ b₁, ∑ ρ, ∑ b₂, F ρ b₁ b₂ :=
      Finset.sum_comm
    _ = ∑ b₁, ∑ b₂, ∑ ρ, F ρ b₁ b₂ := by
      apply Finset.sum_congr rfl
      intro b₁ hb₁
      exact Finset.sum_comm

end PercLib.GladkovAmalgam.FiniteTree.GladkovCS

set_option linter.hashCommand false

#print axioms PercLib.GladkovAmalgam.FiniteTree.GladkovCS.prodBernoulli_eq_sum_weight_slice
#print axioms PercLib.GladkovAmalgam.FiniteTree.GladkovCS.prodBernoulli_joint_node_true
