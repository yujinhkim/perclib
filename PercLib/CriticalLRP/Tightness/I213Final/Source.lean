/-
Integration source:
`.ultramath/smx9xhkmx/m1/src/PercLib/CriticalLRP/Tightness/I213Final/Source.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Remaining source/maths inputs stay explicit at their conditional scope.
-/

/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.
-/
module

public import PercLib.CriticalLRP.Tightness.I213Final.Interpolation

/-!
# I.2.13: actual normalized-source-norm assembly
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I213Final

open PercLib.CriticalLRP Orchestration
open PercLib.CriticalLRP.FiniteVolume

/-- **Conditional Theorem I.2.13 at the genuine final-block predecessor.**
The conclusion is the actual uncut critical law and arbitrary normalized source
norm, for every real `r ≥ 1`.  The only probabilistic inputs are the explicit
finite-block package `hI` and positivity of the source critical intensity. -/
theorem spatialTwoPointAverage_of_hierarchicalFinalBlocks
    (M : SourceModelData) (L : ℕ) (A : ℝ)
    (hI : HierarchicalFinalBlockInput M L A) (hβc : 0 < M.betaCrit) :
    M2I215.SpatialTwoPointAverage M := by
  classical
  let c : ℝ := CriticalLRPConv.srcLowerUnit M.S
  let F : ℝ := (((L - 2) ^ M.d : ℕ) : ℝ)
  let D : ℝ := (A * (L : ℝ) ^ ((M.d : ℝ) + M.α) * (L : ℝ) ^ M.α *
      (2 / c) ^ M.α) / ((M.betaCrit : ℝ) * F)
  have hc : 0 < c := CriticalLRPConv.srcLowerUnit_pos M.S M.hd
  have hcle : c ≤ 1 := CriticalLRPConv.srcLowerUnit_le_one M.S
  have hFposNat : 0 < (L - 2) ^ M.d := by
    have hL3 : 3 ≤ L := hI.1
    exact pow_pos (by omega) _
  have hFpos : 0 < F := by
    dsimp [F]
    exact_mod_cast hFposNat
  have hD : 0 < D := by
    have hA : 0 < A := hI.2.1
    have hL : 0 < (L : ℝ) := by have := hI.1; positivity
    dsimp [D, c]
    positivity
  refine ⟨D, hD, fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have hrc : 1 ≤ r / c := by
    apply (le_div_iff₀ hc).2
    nlinarith
  let n : ℕ := ⌈r / c⌉₊
  have hn : 1 ≤ n := Nat.one_le_ceil_iff.mpr (by positivity)
  have hsub : (M.finite_ball r).toFinset ⊆ box M.d n := by
    intro x hx
    rw [mem_box_iff]
    have hxρ : M.S.ρ (toVec x) ≤ r := (M.finite_ball r).mem_toFinset.mp hx
    have hlow : c * (linfNorm x : ℝ) ≤ M.S.ρ (toVec x) :=
      CriticalLRPConv.srcLowerUnit_mul_linfNorm_le M.S M.hd x
    have hxr : (linfNorm x : ℝ) ≤ r / c := by
      apply (le_div_iff₀ hc).2
      calc
        (linfNorm x : ℝ) * c = c * (linfNorm x : ℝ) := mul_comm _ _
        _ ≤ M.S.ρ (toVec x) := hlow
        _ ≤ r := hxρ
    have hceil : (linfNorm x : ℝ) ≤ (n : ℝ) := hxr.trans (Nat.le_ceil _)
    exact_mod_cast hceil
  have hnle : (n : ℝ) ≤ (2 / c) * r := by
    have hceil : (n : ℝ) ≤ r / c + 1 :=
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ r / c)).le
    calc
      (n : ℝ) ≤ r / c + 1 := hceil
      _ ≤ 2 * (r / c) := by linarith
      _ = (2 / c) * r := by ring
  have hnpow : (n : ℝ) ^ M.α ≤ ((2 / c) * r) ^ M.α :=
    Real.rpow_le_rpow (by positivity) hnle M.hα.le
  have hK : 0 ≤ (A * (L : ℝ) ^ ((M.d : ℝ) + M.α) * (L : ℝ) ^ M.α) /
      ((M.betaCrit : ℝ) * F) := by
    have hA : 0 < A := hI.2.1
    have hL : 0 < (L : ℝ) := by have := hI.1; positivity
    positivity
  calc
    ∑ x ∈ (M.finite_ball r).toFinset, M.tau x =
        ∑ x ∈ (M.finite_ball r).toFinset, M.twoPoint M.betaCrit 0 x := by
      apply Finset.sum_congr rfl
      intro x _hx
      rw [M.tau_eq_twoPoint]
    _ ≤ ∑ x ∈ box M.d n, M.twoPoint M.betaCrit 0 x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun x _ _ => M.twoPoint_nonneg M.betaCrit 0 x)
    _ ≤ (A * (L : ℝ) ^ ((M.d : ℝ) + M.α) * (L : ℝ) ^ M.α) /
        ((M.betaCrit : ℝ) * F) * (n : ℝ) ^ M.α :=
      critical_nat_box_bound M L A hI hβc hn
    _ ≤ (A * (L : ℝ) ^ ((M.d : ℝ) + M.α) * (L : ℝ) ^ M.α) /
        ((M.betaCrit : ℝ) * F) * ((2 / c) * r) ^ M.α :=
      mul_le_mul_of_nonneg_left hnpow hK
    _ = D * r ^ M.α := by
      rw [Real.mul_rpow (by positivity) hr0.le]
      dsimp [D]
      ring

/-- The assigned non-HD range `1 ≤ α < d`, with exactly the same two
predecessor facts.  The range is explicit here even though the algebraic
transfer theorem above is valid without it. -/
theorem spatialTwoPointAverage_of_hierarchicalFinalBlocks_nonHD
    (M : SourceModelData) (_hα1 : 1 ≤ M.α) (_hαd : M.α < (M.d : ℝ))
    (L : ℕ) (A : ℝ) (hI : HierarchicalFinalBlockInput M L A)
    (hβc : 0 < M.betaCrit) : M2I215.SpatialTwoPointAverage M :=
  spatialTwoPointAverage_of_hierarchicalFinalBlocks M L A hI hβc

/-- **I.2.13 at its corrected conditional source scope.**  The `d ≤ α`
branch is the proved vacuous-volume estimate.  In the genuinely non-vacuous
branch, the only remaining citation input is positivity of `β_c` together
with some authentic finite-block lower/upper package.  In particular, this
theorem has no `SpatialTwoPointAverage` premise and fixes no arbitrary values
of `L` or `A`. -/
theorem spatialTwoPointAverage_of_sourceRegimes (M : SourceModelData)
    (h : (M.d : ℝ) ≤ M.α ∨ (M.α < (M.d : ℝ) ∧
      (0 < M.betaCrit ∧ ∃ L : ℕ, ∃ A : ℝ, HierarchicalFinalBlockInput M L A))) :
    M2I215.SpatialTwoPointAverage M := by
  rcases h with hd | ⟨_hαd, hβc, L, A, hI⟩
  · exact M2I215.spatialTwoPointAverage_of_le_d M hd
  · exact spatialTwoPointAverage_of_hierarchicalFinalBlocks M L A hI hβc

end PercLib.CriticalLRP.I213Final

set_option linter.hashCommand false
#print axioms PercLib.CriticalLRP.I213Final.spatialTwoPointAverage_of_hierarchicalFinalBlocks
open PercLib.CriticalLRP.I213Final in
#print axioms spatialTwoPointAverage_of_hierarchicalFinalBlocks_nonHD
#print axioms PercLib.CriticalLRP.I213Final.spatialTwoPointAverage_of_sourceRegimes
