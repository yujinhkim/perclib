module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57HydroMixed.FourPoint.Main

/-! # Exact duplicate reduction for the rooted four-point nine-term bound -/

set_option autoImplicit false
set_option linter.style.longLine false

@[expose] public section

noncomputable section

namespace PercLib.CriticalLRP.I57CaseFour

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond
open PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS
open scoped ENNReal BigOperators

/-- The `i=1` split with missing `y` is literally the `i=0` split with
missing `x`. -/
theorem rootedSplit_zxy_one_eq_yzx_zero {V : Type*} [Countable V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (o y z x : V) :
    rootedFourPointSplit p o z x y 1 = rootedFourPointSplit p o y z x 0 := by
  have hset : ({o, z, y} : Finset V) = {o, y, z} := by
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  simp only [rootedFourPointSplit]
  rw [hset, conn_symm x y]
  ring

/-- The `i=0` split with missing `z` is literally the `i=1` split with
missing `x`. -/
theorem rootedSplit_xyz_zero_eq_yzx_one {V : Type*} [Countable V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (o y z x : V) :
    rootedFourPointSplit p o x y z 0 = rootedFourPointSplit p o y z x 1 := by
  have hset : ({o, x, y} : Finset V) = {o, y, x} := by
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  simp only [rootedFourPointSplit]
  rw [hset, conn_symm x z]
  ring

/-- The two remaining `i=0/1` retained-`x` splits are the same product. -/
theorem rootedSplit_xyz_one_eq_zxy_zero {V : Type*} [Countable V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (o y z x : V) :
    rootedFourPointSplit p o x y z 1 = rootedFourPointSplit p o z x y 0 := by
  have hset : ({o, x, z} : Finset V) = {o, z, x} := by
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  simp only [rootedFourPointSplit]
  rw [hset, conn_symm y z]
  ring

/-- Exact reduction of the nine ordered summands.  Only the last three
families on the right have a retained triple containing the spatial point;
the first three are precisely the already-summed missing-`x` families. -/
theorem rootedFourPointNineBound_eq_missingX_add_retained {V : Type*}
    [Countable V] [DecidableEq V] (p : Sym2 V → unitInterval) (o y z x : V) :
    rootedFourPointNineBound p o y z x =
      2 * rootedFourPointSplit p o y z x 0 +
        2 * rootedFourPointSplit p o y z x 1 +
        rootedFourPointSplit p o y z x 2 +
        2 * rootedFourPointSplit p o z x y 0 +
        rootedFourPointSplit p o z x y 2 +
        rootedFourPointSplit p o x y z 2 := by
  have hB :
      rootedFourPointSplit p o z x y 0 + rootedFourPointSplit p o z x y 1 +
          rootedFourPointSplit p o z x y 2 =
        rootedFourPointSplit p o z x y 0 + rootedFourPointSplit p o y z x 0 +
          rootedFourPointSplit p o z x y 2 := by
    exact congrArg (fun t => rootedFourPointSplit p o z x y 0 + t +
      rootedFourPointSplit p o z x y 2)
      (rootedSplit_zxy_one_eq_yzx_zero p o y z x)
  have hC :
      rootedFourPointSplit p o x y z 0 + rootedFourPointSplit p o x y z 1 +
          rootedFourPointSplit p o x y z 2 =
        rootedFourPointSplit p o y z x 1 + rootedFourPointSplit p o z x y 0 +
          rootedFourPointSplit p o x y z 2 := by
    exact
      (congrArg (fun t => t + rootedFourPointSplit p o x y z 1 +
          rootedFourPointSplit p o x y z 2)
        (rootedSplit_xyz_zero_eq_yzx_one p o y z x)).trans
        (congrArg (fun t => rootedFourPointSplit p o y z x 1 + t +
          rootedFourPointSplit p o x y z 2)
          (rootedSplit_xyz_one_eq_zxy_zero p o y z x))
  unfold rootedFourPointNineBound
  simp only [Fin.sum_univ_three]
  rw [hB, hC]
  ring

end PercLib.CriticalLRP.I57CaseFour

namespace PercLib.CriticalLRP.I57CaseFour

/-- After interchanging the two window terminals, the remaining `i=2`
retained-`x` split shapes agree. -/
theorem rootedSplit_zxy_two_eq_xyz_two_swap {V : Type*} [Countable V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (o y z x : V) :
    rootedFourPointSplit p o z x y 2 = rootedFourPointSplit p o x z y 2 := by
  have hset : ({z, x, y} : Finset V) = {x, z, y} := by
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hroot : ({o, z, x} : Finset V) = {o, x, z} := by
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  simp only [rootedFourPointSplit]
  rw [hset, hroot]

/-- Consequently the two `i=2` residual families have exactly the same sum
over a square window. -/
theorem sum_rootedSplit_zxy_two_eq_xyz_two {V : Type*} [Countable V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (o x : V) (B : Finset V) :
    (∑ y ∈ B, ∑ z ∈ B, rootedFourPointSplit p o z x y 2) =
      ∑ y ∈ B, ∑ z ∈ B, rootedFourPointSplit p o x y z 2 := by
  calc
    _ = ∑ y ∈ B, ∑ z ∈ B, rootedFourPointSplit p o x z y 2 := by
      apply Finset.sum_congr rfl
      intro y hy
      apply Finset.sum_congr rfl
      intro z hz
      exact rootedSplit_zxy_two_eq_xyz_two_swap p o y z x
    _ = _ := Finset.sum_comm

end PercLib.CriticalLRP.I57CaseFour
