module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I514Slab.Defs

/-! # Finite integer geometry of angled slabs -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I514

open PercLib.CriticalLRP Orchestration M2

lemma angledSlab_neg (M : SourceModelData) (s R ε : ℝ) (u : Fin M.d → ℝ) :
    angledSlab M s R ε (-u) = angledSlab M s R ε u := by
  ext x
  simp only [angledSlab, mem_ofPred_eq]
  have hdot : dot (toVec x) (-u) = -dot (toVec x) u := by
    unfold dot
    simp
  rw [hdot, abs_neg]

lemma dropCoordinate_apply_self {d : ℕ} (j : Fin d) (x : Fin d → ℤ) :
    dropCoordinate j x j = 0 := by
  simp [dropCoordinate]

lemma dropCoordinate_apply_of_ne {d : ℕ} {i j : Fin d} (hij : i ≠ j) (x : Fin d → ℤ) :
    dropCoordinate j x i = x i := by
  simp [dropCoordinate, Function.update_of_ne hij]

lemma update_dropCoordinate {d : ℕ} (j : Fin d) (x : Fin d → ℤ) :
    Function.update (dropCoordinate j x) j (x j) = x := by
  funext i
  by_cases h : i = j
  · subst i
    simp [dropCoordinate]
  · simp [dropCoordinate, Function.update_of_ne h]

lemma dropCoordinate_injOn_fiber (M : SourceModelData) (s R ε : ℝ)
    (u : Fin M.d → ℝ) (j : Fin M.d) (y : Fin M.d → ℤ) :
    Set.InjOn (fun x : M.V => x j) (slabFiber M s R ε u j y) := by
  intro x₁ hx₁ x₂ hx₂ heq
  have hy₁ : dropCoordinate j x₁ = y := hx₁.2
  have hy₂ : dropCoordinate j x₂ = y := hx₂.2
  calc
    x₁ = Function.update (dropCoordinate j x₁) j (x₁ j) := (update_dropCoordinate j x₁).symm
    _ = Function.update y j (x₁ j) := by rw [hy₁]
    _ = Function.update y j (x₂ j) := congrArg (Function.update y j) heq
    _ = Function.update (dropCoordinate j x₂) j (x₂ j) := by rw [hy₂]
    _ = x₂ := update_dropCoordinate j x₂

lemma toVec_dropCoordinate {d : ℕ} (j : Fin d) (x : Fin d → ℤ) :
    toVec (dropCoordinate j x) = Function.update (toVec x) j 0 := by
  funext i
  by_cases h : i = j
  · subst i
    simp [dropCoordinate, toVec]
  · simp [dropCoordinate, Function.update_of_ne h, toVec]

lemma dot_dropCoordinate {d : ℕ} (j : Fin d) (x : Fin d → ℤ) (u : Fin d → ℝ) :
    dot (toVec x) u = (x j : ℝ) * u j + dot (toVec (dropCoordinate j x)) u := by
  classical
  have hx := Finset.add_sum_erase (Finset.univ : Finset (Fin d))
    (fun i => (x i : ℝ) * u i) (Finset.mem_univ j)
  have hy := Finset.add_sum_erase (Finset.univ : Finset (Fin d))
    (fun i => ((dropCoordinate j x i : ℤ) : ℝ) * u i) (Finset.mem_univ j)
  have heq : (∑ i ∈ Finset.univ.erase j, ((dropCoordinate j x i : ℤ) : ℝ) * u i) =
      ∑ i ∈ Finset.univ.erase j, (x i : ℝ) * u i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    rw [dropCoordinate_apply_of_ne hij]
  unfold dot
  change (∑ i, (x i : ℝ) * u i) = (x j : ℝ) * u j +
    ∑ i, ((dropCoordinate j x i : ℤ) : ℝ) * u i
  rw [← hx, ← hy, heq]
  simp [dropCoordinate]

lemma coordinateBox_finite {d : ℕ} (j : Fin d) (N : ℤ) :
    (coordinateBox j N).Finite := by
  apply Set.Finite.pi
  intro i
  split_ifs
  · exact Set.finite_singleton 0
  · exact Set.finite_Icc _ _

lemma coordinateBox_mem_iff {d : ℕ} (j : Fin d) (N : ℤ) (x : Fin d → ℤ) :
    x ∈ coordinateBox j N ↔ x j = 0 ∧ ∀ i, i ≠ j → -N ≤ x i ∧ x i ≤ N := by
  constructor
  · intro hx
    constructor
    · have hxi := hx j (Set.mem_univ j)
      simpa using hxi
    · intro i hij
      have hxi := hx i (Set.mem_univ i)
      simpa [hij] using hxi
  · intro hx i hi
    by_cases hij : i = j
    · subst i
      simp [hx.1]
    · simpa [hij] using hx.2 i hij

lemma coordinateBox_ncard {d : ℕ} (j : Fin d) (N : ℤ) (hN : 0 ≤ N) :
    (coordinateBox j N).ncard = (2 * N + 1).toNat ^ (d - 1) := by
  classical
  have hp := Set.encard_pi_eq_prod_encard
    (s := fun i : Fin d => if i = j then ({0} : Set ℤ) else Set.Icc (-N) N)
  have hcf : (coordinateBox j N).encard =
      ∏ i : Fin d, (if i = j then (1 : ℕ∞) else
        ((2 * N + 1).toNat : ℕ)) := by
    change (Set.pi Set.univ _).encard = _
    rw [hp]
    apply Finset.prod_congr rfl
    intro i hi
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ite_false]
      rw [Set.encard_Icc, Int.card_Icc]
      congr 1
      omega
  have hfin := coordinateBox_finite j N
  have hnc : ((coordinateBox j N).ncard : ℕ∞) =
      ∏ i : Fin d, (if i = j then (1 : ℕ∞) else ((2 * N + 1).toNat : ℕ)) := by
    rw [hfin.cast_ncard_eq, hcf]
  have hc : ((coordinateBox j N).ncard : ℕ∞) =
      (((2 * N + 1).toNat ^ (d - 1) : ℕ) : ℕ∞) := by
    rw [hnc]
    rw [← Finset.prod_erase (s := (Finset.univ : Finset (Fin d)))
      (f := fun i => if i = j then (1 : ℕ∞) else ((2 * N + 1).toNat : ℕ))
      (a := j) (by simp)]
    calc
      (∏ x ∈ Finset.univ.erase j, if x = j then (1 : ℕ∞) else
          ((2 * N + 1).toNat : ℕ)) =
          ∏ _x ∈ Finset.univ.erase j, (((2 * N + 1).toNat : ℕ) : ℕ∞) := by
        apply Finset.prod_congr rfl
        intro i hi
        simp [(Finset.mem_erase.mp hi).1]
      _ = (((2 * N + 1).toNat ^ (d - 1) : ℕ) : ℕ∞) := by
        simp
  exact ENat.natCast_inj.mp hc

lemma realIntegerInterval_finite (a b : ℝ) : (realIntegerInterval a b).Finite := by
  apply Set.Finite.subset (Set.finite_Icc ⌈a⌉ ⌊b⌋)
  intro z hz
  exact ⟨Int.ceil_le.mpr hz.1, Int.le_floor.mpr hz.2⟩

lemma realIntegerInterval_ncard_le (a b : ℝ) (hab : a ≤ b) :
    ((realIntegerInterval a b).ncard : ℝ) ≤ b - a + 1 := by
  have hsub : realIntegerInterval a b ⊆ Set.Icc ⌈a⌉ ⌊b⌋ := by
    intro z hz
    exact ⟨Int.ceil_le.mpr hz.1, Int.le_floor.mpr hz.2⟩
  have hc := Set.ncard_le_ncard hsub (Set.finite_Icc ⌈a⌉ ⌊b⌋)
  rw [Set.ncard_Icc, Int.card_Icc] at hc
  have hcast : ((realIntegerInterval a b).ncard : ℝ) ≤
      (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℕ) : ℝ) := by exact_mod_cast hc
  apply hcast.trans
  by_cases h : 0 ≤ ⌊b⌋ + 1 - ⌈a⌉
  · have heq : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℕ) : ℝ) =
        ((⌊b⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h
    rw [heq, Int.cast_sub, Int.cast_add, Int.cast_one]
    have hb := Int.floor_le b
    have ha := Int.le_ceil a
    linarith
  · simp only [Int.toNat_of_nonpos (le_of_not_ge h), Nat.cast_zero]
    have hb := Int.floor_le b
    have ha := Int.le_ceil a
    linarith

end PercLib.CriticalLRP.I514
