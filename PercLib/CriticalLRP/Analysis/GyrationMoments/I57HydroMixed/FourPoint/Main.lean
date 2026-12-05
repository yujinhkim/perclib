module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57HydroMixed.FourPoint.Defs

/-!
# Rooted four-point comparison as an explicit sum of nine splits
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators Asymptotics

namespace PercLib.CriticalLRP.I57CaseFour

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond
open PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS
open PercLib.CriticalLRP.Correlation.Gladkov.Higher

/-- A nonempty subset of a two-element set is one of exactly three sets. -/
theorem eq_of_nonempty_subset_pair {V : Type*} [DecidableEq V]
    {S : Finset V} {a b : V} (hne : S.Nonempty) (hsub : S ⊆ {a, b}) :
    S = {a} ∨ S = {b} ∨ S = {a, b} := by
  classical
  by_cases ha : a ∈ S
  · by_cases hb : b ∈ S
    · refine Or.inr (Or.inr (Finset.Subset.antisymm hsub ?_))
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb
    · refine Or.inl ?_
      ext x
      constructor
      · intro hx
        have hx' : x = a ∨ x = b := by simpa using hsub hx
        rcases hx' with rfl | rfl
        · simp
        · exact (hb hx).elim
      · intro hx
        simp only [Finset.mem_singleton] at hx
        subst x
        exact ha
  · by_cases hb : b ∈ S
    · refine Or.inr (Or.inl ?_)
      ext x
      constructor
      · intro hx
        have hx' : x = a ∨ x = b := by simpa using hsub hx
        rcases hx' with rfl | rfl
        · exact (ha hx).elim
        · simp
      · intro hx
        simp only [Finset.mem_singleton] at hx
        subst x
        exact hb
    · obtain ⟨x, hx⟩ := hne
      have hx' : x = a ∨ x = b := by simpa using hsub hx
      rcases hx' with rfl | rfl
      · exact (ha hx).elim
      · exact (hb hx).elim

/-- Joint connection of a two-element set is just connection of the pair. -/
theorem jointConn_pair_eq_conn {V : Type*} [Countable V] (a b : V) :
    (jointConn {a, b} : Set (Config V)) = conn a b := by
  ext ω
  constructor
  · intro h
    exact h a (by simp) b (by simp)
  · intro hab x hx y hy
    have hxx : x = a ∨ x = b := by simpa using hx
    have hyy : y = a ∨ y = b := by simpa using hy
    rcases hxx with hxa | hxb <;> rcases hyy with hya | hyb
    · rw [hxa, hya]
      exact connects_refl ω a
    · rw [hxa, hyb]
      exact hab
    · rw [hxb, hya]
      exact connects_symm hab
    · rw [hxb, hyb]
      exact connects_refl ω b

/-- The probability of pair joint connection in its original orientation. -/
theorem law_jointConn_pair_eq {V : Type*} [Countable V]
    (p : Sym2 V → unitInterval) (a b : V) :
    law p (jointConn {a, b}) = law p (conn a b) := by
  rw [jointConn_pair_eq_conn]

/-- The symmetric probability form, convenient for ordered split terms. -/
theorem law_jointConn_pair_symm {V : Type*} [Countable V]
    (p : Sym2 V → unitInterval) (a b : V) :
    law p (jointConn {a, b}) = law p (conn b a) := by
  rw [jointConn_pair_eq_conn, conn_symm]

/-- The first three-split family sits inside the nine-term bound. -/
theorem rootedFourPointSplit_yzx_le_nineBound {V : Type*} [DecidableEq V]
    (p : Sym2 V → unitInterval) (o y z x : V) (i : Fin 3) :
    rootedFourPointSplit p o y z x i ≤ rootedFourPointNineBound p o y z x := by
  unfold rootedFourPointNineBound
  apply (Finset.single_le_sum (s := Finset.univ)
    (f := rootedFourPointSplit p o y z x) (fun _ _ => bot_le) (Finset.mem_univ i)).trans
  exact (le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le)

/-- The second three-split family sits inside the nine-term bound. -/
theorem rootedFourPointSplit_zxy_le_nineBound {V : Type*} [DecidableEq V]
    (p : Sym2 V → unitInterval) (o y z x : V) (i : Fin 3) :
    rootedFourPointSplit p o z x y i ≤ rootedFourPointNineBound p o y z x := by
  unfold rootedFourPointNineBound
  apply (Finset.single_le_sum (s := Finset.univ)
    (f := rootedFourPointSplit p o z x y) (fun _ _ => bot_le) (Finset.mem_univ i)).trans
  exact (le_add_of_nonneg_left bot_le).trans (le_add_of_nonneg_right bot_le)

/-- The third three-split family sits inside the nine-term bound. -/
theorem rootedFourPointSplit_xyz_le_nineBound {V : Type*} [DecidableEq V]
    (p : Sym2 V → unitInterval) (o y z x : V) (i : Fin 3) :
    rootedFourPointSplit p o x y z i ≤ rootedFourPointNineBound p o y z x := by
  unfold rootedFourPointNineBound
  apply (Finset.single_le_sum (s := Finset.univ)
    (f := rootedFourPointSplit p o x y z) (fun _ _ => bot_le) (Finset.mem_univ i)).trans
  exact le_add_of_nonneg_left bot_le

set_option maxHeartbeats 2000000 in
-- The explicit nine-way split and probability normalizations are elaboration-heavy.
/-- The actual rooted higher-Gladkov majorant is bounded by the sum of all
nine ordered four-point split products. -/
theorem higherGladkov_four_sq_le_54_rootedNineBound {V : Type*}
    [Countable V] [DecidableEq V] (p : Sym2 V → unitInterval)
    (o y z x : V) (hoy : o ≠ y) (hoz : o ≠ z) (hox : o ≠ x)
    (hyz : y ≠ z) (hyx : y ≠ x) (hzx : z ≠ x) :
    law p (jointConn (↑({o, y, z, x} : Finset V) : Set V)) ^ 2 ≤
      54 * rootedFourPointNineBound p o y z x := by
  classical
  let A : Finset V := {o, y, z, x}
  have hcard : A.card = 4 := by
    simp [A, hoy, hoz, hox, hyz, hyx, hzx]
  have hroot : o ∈ A := by simp [A]
  have h := higherGladkov_four_sq_le_54_majorant_countable_native p A o hroot hcard
  refine h.trans (mul_le_mul_of_nonneg_left ?_ bot_le)
  unfold higherGladkovMajorant
  apply Finset.sup_le
  intro missing hmissing
  have hmcases : missing = y ∨ missing = z ∨ missing = x := by
    have hm := Finset.mem_erase.mp hmissing
    have hmA : missing ∈ A := Finset.mem_of_mem_erase hmissing
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hmA
    rcases hmA with rfl | rfl | rfl | rfl
    · exact (hm.1 rfl).elim
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases hmcases with hm | hm | hm
  · subst missing
    apply Finset.sup_le
    intro S hS
    have hbase : (A.erase o).erase y = {z, x} := by
      ext v; simp [A, hoy, hoz, hox, hyz, hyx, hzx]
    have hSsub : S ⊆ ({z, x} : Finset V) := by
      have hpow := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS)
      rw [hbase] at hpow
      exact hpow
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
    rcases eq_of_nonempty_subset_pair hSne hSsub with hS | hS | hS
    · subst S
      have hret : A.erase y = {o, z, x} := by
        ext v; simp [A, hoy, hoz, hox, hyz, hyx, hzx]; aesop
      have hdiff : A \ {z} = {o, y, x} := by
        ext v; simp [A, hoy, hoz, hox, hyz, hyx, hzx]; aesop
      rw [hret, hdiff]
      simpa [rootedFourPointSplit,
        law_jointConn_pair_symm p y z,
        show (({o, y, x} : Set V) = {o, x, y}) from by ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto] using rootedFourPointSplit_zxy_le_nineBound p o y z x 0
    · subst S
      have hret : A.erase y = {o, z, x} := by
        ext v; simp [A, hoy, hoz, hox, hyz, hyx, hzx]; aesop
      have hdiff : A \ {x} = {o, y, z} := by
        ext v; simp [A, hoy, hoz, hox, hyz, hyx, hzx]; aesop
      rw [hret, hdiff]
      simpa [rootedFourPointSplit,
        law_jointConn_pair_symm p y x,
        show (({o, y, z} : Set V) = {o, z, y}) from by ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto] using rootedFourPointSplit_zxy_le_nineBound p o y z x 1
    · subst S
      have hret : A.erase y = {o, z, x} := by
        ext v; simp [A, hoy, hoz, hox, hyz, hyx, hzx]; aesop
      have hdiff : A \ {z, x} = {o, y} := by
        ext v; simp [A, hoy, hoz, hox, hyz, hyx, hzx]; aesop
      rw [hret, hdiff]
      simpa [rootedFourPointSplit,
        law_jointConn_pair_eq p o y,
        show (({y, z, x} : Set V) = {z, x, y}) from by ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto] using rootedFourPointSplit_zxy_le_nineBound p o y z x 2
  · subst missing
    apply Finset.sup_le
    intro S hS
    have hbase : (A.erase o).erase z = {y, x} := by
      ext v; simp [A, hoy, hoz, hox, hyz, hyx, hzx]; aesop
    have hSsub : S ⊆ ({y, x} : Finset V) := by
      have hpow := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS)
      rw [hbase] at hpow
      exact hpow
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
    rcases eq_of_nonempty_subset_pair hSne hSsub with hS | hS | hS
    · subst S
      have hret : A.erase z = {o, y, x} := by
        ext v; simp [A, hoy, hoz, hox, hyz, hyx, hzx]; aesop
      have hdiff : A \ {y} = {o, z, x} := by
        ext v; simp [A, hoy, hoz, hox, hyz, hyx, hzx]; aesop
      rw [hret, hdiff]
      simpa [rootedFourPointSplit,
        law_jointConn_pair_symm p z y,
        show (({o, y, x} : Set V) = {o, x, y}) from by ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto,
        show (({o, z, x} : Set V) = {o, x, z}) from by ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto] using rootedFourPointSplit_xyz_le_nineBound p o y z x 1
    · subst S
      have hret : A.erase z = {o, y, x} := by
        ext v; simp [A, hoy, hoz, hox, hyz, hyx, hzx]; aesop
      have hdiff : A \ {x} = {o, y, z} := by
        ext v; simp [A, hoy, hoz, hox, hyz, hyx, hzx]; aesop
      rw [hret, hdiff]
      simpa [rootedFourPointSplit,
        law_jointConn_pair_symm p z x,
        show (({o, y, x} : Set V) = {o, x, y}) from by ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto] using rootedFourPointSplit_xyz_le_nineBound p o y z x 0
    · subst S
      have hret : A.erase z = {o, y, x} := by
        ext v; simp [A, hoy, hoz, hox, hyz, hyx, hzx]; aesop
      have hdiff : A \ {y, x} = {o, z} := by
        ext v; simp [A, hoy, hoz, hox, hyz, hyx, hzx]; aesop
      rw [hret, hdiff]
      simpa [rootedFourPointSplit,
        law_jointConn_pair_eq p o z,
        show (({o, y, x} : Set V) = {o, x, y}) from by ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto,
        show (({z, y, x} : Set V) = {x, y, z}) from by ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto] using rootedFourPointSplit_xyz_le_nineBound p o y z x 2
  · subst missing
    apply Finset.sup_le
    intro S hS
    have hbase : (A.erase o).erase x = {y, z} := by
      ext v; simp [A, hoy, hoz, hox, hyz, hyx, hzx]; aesop
    have hSsub : S ⊆ ({y, z} : Finset V) := by
      have hpow := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS)
      rw [hbase] at hpow
      exact hpow
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
    rcases eq_of_nonempty_subset_pair hSne hSsub with hS | hS | hS
    · subst S
      have hret : A.erase x = {o, y, z} := by
        ext v; simp [A, hoy, hoz, hox, hyz, hyx, hzx]; aesop
      have hdiff : A \ {y} = {o, x, z} := by
        ext v; simp [A, hoy, hoz, hox, hyz, hyx, hzx]; aesop
      rw [hret, hdiff]
      simpa [rootedFourPointSplit,
        law_jointConn_pair_symm p x y,
        show (({o, x, z} : Set V) = {o, z, x}) from by ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto] using rootedFourPointSplit_yzx_le_nineBound p o y z x 0
    · subst S
      have hret : A.erase x = {o, y, z} := by
        ext v; simp [A, hoy, hoz, hox, hyz, hyx, hzx]; aesop
      have hdiff : A \ {z} = {o, x, y} := by
        ext v; simp [A, hoy, hoz, hox, hyz, hyx, hzx]; aesop
      rw [hret, hdiff]
      simpa [rootedFourPointSplit,
        law_jointConn_pair_symm p x z,
        show (({o, x, y} : Set V) = {o, y, x}) from by ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto] using rootedFourPointSplit_yzx_le_nineBound p o y z x 1
    · subst S
      have hret : A.erase x = {o, y, z} := by
        ext v; simp [A, hoy, hoz, hox, hyz, hyx, hzx]; aesop
      have hdiff : A \ {y, z} = {o, x} := by
        ext v; simp [A, hoy, hoz, hox, hyz, hyx, hzx]; aesop
      rw [hret, hdiff]
      simpa [rootedFourPointSplit,
        law_jointConn_pair_symm p o x, conn_symm o x,
        show (({y, z, x} : Set V) = {x, y, z}) from by ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto] using rootedFourPointSplit_yzx_le_nineBound p o y z x 2

end PercLib.CriticalLRP.I57CaseFour
