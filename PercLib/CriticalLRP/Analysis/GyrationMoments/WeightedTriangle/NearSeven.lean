/-
Accepted and independently rebuilt from Ultramath `smx46t47y`, member `m6`.
Production review base `9dd6fbfa87e027bb8195943fa5460c8398657e48`;
reviewed scratch source `.ultramath/smx46t47y/m6/NearSeven.lean`.

Case 2 of Lemma I.5.12: the d = 7 near-kernel regime.

Source: Tom Hutchcroft, Critical long-range percolation I,
arXiv:2508.18807v1, p. 65 (paper-tex.txt lines 1953--1967).
The finite-window proof uses Cauchy--Schwarz and the exact weighted
ball-shell estimate.  Squaring the two exponent-three weights gives the
exponent-six = 7-1 radial weight, whose ball sum grows linearly.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.Basic
public import PercLib.CriticalLRP.Analysis.LatticeConvolution.WeightLp

/-!
# The `d = 7` near-kernel regime

Finite Cauchy--Schwarz and the weighted ball-shell estimate bound the exact
indicator family; the general source-model adapter remains a separate step.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false

@[expose] public section

open scoped ENNReal BigOperators

namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv

/-- Finite-window form of the `d=7` estimate.  Every summand is retained:
Cauchy--Schwarz bounds its square by two squared-kernel sums, and each of
those is evaluated by the literal lattice ball-shell theorem. -/
theorem sum_case2NearProduct_seven_le (z : Fin 7 → ℤ) {R : ℝ} (hR : 0 ≤ R)
    (F : Finset (Fin 7 → ℤ))
    (hF : ∀ x ∈ F, 1 + ‖z - x‖ ≤ R) :
    (∑ x ∈ F, Wt 3 0 ‖x‖ * Wt 3 0 ‖z - x‖) ≤
      CriticalLRPConv.ballShellConst 7 1 0 * (1 + ‖z‖ + R) := by
  classical
  have hsq (x : Fin 7 → ℤ) : (Wt 3 0 ‖x‖) ^ 2 = Wt 6 0 ‖x‖ := by
    rw [CriticalLRPConv.Wt_sq (norm_nonneg _)]
    norm_num
  have hsqshift (x : Fin 7 → ℤ) : (Wt 3 0 ‖z - x‖) ^ 2 = Wt 6 0 ‖z - x‖ := by
    rw [CriticalLRPConv.Wt_sq (norm_nonneg _)]
    norm_num
  have hball : CriticalLRPConv.ballShellConst 7 1 0 =
      2 * (2 ^ (7 : ℝ) * (1 + (6 + 2) * CriticalLRPConv.coreConst 1 0)) := by
    unfold CriticalLRPConv.ballShellConst
    congr 3 <;> norm_num
  have hK : 0 ≤ CriticalLRPConv.ballShellConst 7 1 0 :=
    CriticalLRPConv.ballShellConst_nonneg (by norm_num) (by norm_num) (by norm_num)
  have hrad1 : ∀ x ∈ F, ‖x‖ ≤ ‖z‖ + R := by
    intro x hx
    have hnear := hF x hx
    have htri : ‖x‖ ≤ ‖z‖ + ‖z - x‖ := by
      simpa using norm_sub_le z (z - x)
    linarith
  have h1raw := CriticalLRPConv.ball_shell_bound_latticeInt 7
    (a := 1) (c := 0) (S := ‖z‖ + R) (F := F)
    (by norm_num) (by norm_num) (by norm_num) (by positivity) hrad1
  have h1 : (∑ x ∈ F, (Wt 3 0 ‖x‖) ^ 2) ≤
      CriticalLRPConv.ballShellConst 7 1 0 * (1 + (‖z‖ + R)) := by
    simp_rw [hsq]
    have he : ((7 : ℕ) : ℝ) - 1 = (6 : ℝ) := by norm_num
    rw [he] at h1raw
    rw [hball]
    simpa using h1raw
  let G := F.image (fun x : Fin 7 → ℤ => z - x)
  have hinj : Set.InjOn (fun x : Fin 7 → ℤ => z - x) (F : Set (Fin 7 → ℤ)) := by
    intro x _ y _ hxy
    have h := congrArg (fun u : Fin 7 → ℤ => z - u) hxy
    simpa using h
  have hrad2 : ∀ u ∈ G, ‖u‖ ≤ R := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    have hnear := hF x hx
    linarith
  have h2raw := CriticalLRPConv.ball_shell_bound_latticeInt 7
    (a := 1) (c := 0) (S := R) (F := G)
    (by norm_num) (by norm_num) (by norm_num) hR hrad2
  have h2 : (∑ x ∈ F, (Wt 3 0 ‖z - x‖) ^ 2) ≤
      CriticalLRPConv.ballShellConst 7 1 0 * (1 + R) := by
    rw [show (∑ x ∈ F, (Wt 3 0 ‖z - x‖) ^ 2) =
      ∑ u ∈ G, (Wt 3 0 ‖u‖) ^ 2 from
        (Finset.sum_image (f := fun u : Fin 7 → ℤ => (Wt 3 0 ‖u‖) ^ 2) hinj).symm]
    simp_rw [hsq]
    have he : ((7 : ℕ) : ℝ) - 1 = (6 : ℝ) := by norm_num
    rw [he] at h2raw
    rw [hball]
    simpa using h2raw
  have hsq1nonneg : 0 ≤ ∑ x ∈ F, (Wt 3 0 ‖x‖) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq2nonneg : 0 ≤ ∑ x ∈ F, (Wt 3 0 ‖z - x‖) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsmall : CriticalLRPConv.ballShellConst 7 1 0 * (1 + R) ≤
      CriticalLRPConv.ballShellConst 7 1 0 * (1 + (‖z‖ + R)) := by
    apply mul_le_mul_of_nonneg_left _ hK
    linarith [norm_nonneg z]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq F
    (fun x : Fin 7 → ℤ => Wt 3 0 ‖x‖) (fun x : Fin 7 → ℤ => Wt 3 0 ‖z - x‖)
  have hsquare : (∑ x ∈ F, Wt 3 0 ‖x‖ * Wt 3 0 ‖z - x‖) ^ 2 ≤
      (CriticalLRPConv.ballShellConst 7 1 0 * (1 + ‖z‖ + R)) ^ 2 := by
    calc
      (∑ x ∈ F, Wt 3 0 ‖x‖ * Wt 3 0 ‖z - x‖) ^ 2 ≤
          (∑ x ∈ F, (Wt 3 0 ‖x‖) ^ 2) * ∑ x ∈ F, (Wt 3 0 ‖z - x‖) ^ 2 := hcs
      _ ≤ (CriticalLRPConv.ballShellConst 7 1 0 * (1 + (‖z‖ + R))) *
          (CriticalLRPConv.ballShellConst 7 1 0 * (1 + R)) :=
        mul_le_mul h1 h2 hsq2nonneg (mul_nonneg hK (by positivity))
      _ ≤ (CriticalLRPConv.ballShellConst 7 1 0 * (1 + (‖z‖ + R))) *
          (CriticalLRPConv.ballShellConst 7 1 0 * (1 + (‖z‖ + R))) :=
        mul_le_mul_of_nonneg_left hsmall (mul_nonneg hK (by positivity))
      _ = (CriticalLRPConv.ballShellConst 7 1 0 * (1 + ‖z‖ + R)) ^ 2 := by ring
  have hsum : 0 ≤ ∑ x ∈ F, Wt 3 0 ‖x‖ * Wt 3 0 ‖z - x‖ :=
    Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Wt_nonneg (norm_nonneg _)) (Wt_nonneg (norm_nonneg _))
  exact (sq_le_sq₀ hsum (mul_nonneg hK (by positivity))).mp hsquare

/-- The exact dimension-seven indicator sum underlying `case2Near` is bounded
by a constant times `1 + ‖z‖ + R`.  Its supported family is reduced to a
finite filtered integer box before applying the finite estimate. -/
theorem case2NearProduct_indicator_le_seven (z : Fin 7 → ℤ) {R : ℝ} (hR : 0 ≤ R) :
    (∑' x : Fin 7 → ℤ, if 1 + ‖z - x‖ ≤ R then ENNReal.ofReal
      (Wt 3 0 ‖x‖ * Wt 3 0 ‖z - x‖) else 0) ≤ ENNReal.ofReal
        (CriticalLRPConv.ballShellConst 7 1 0 * (1 + ‖z‖ + R)) := by
  classical
  let N : ℕ := ⌊R⌋₊ + 1
  let B : Finset (Fin 7 → ℤ) :=
    (Finset.Icc (fun _ => -(N : ℤ)) (fun _ => (N : ℤ))).filter
      (fun u => 1 + ‖u‖ ≤ R)
  let F : Finset (Fin 7 → ℤ) := B.image (fun u : Fin 7 → ℤ => z - u)
  have hF : ∀ x ∈ F, 1 + ‖z - x‖ ≤ R := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    have huB := (Finset.mem_filter.mp hu).2
    simpa using huB
  have hmem_of_near : ∀ x : Fin 7 → ℤ, 1 + ‖z - x‖ ≤ R → x ∈ F := by
    intro x hx
    have hRN : R ≤ (N : ℝ) := by
      simpa [N] using (Nat.lt_floor_add_one R).le
    have hnorm : ‖z - x‖ ≤ (N : ℝ) := by linarith
    have huIcc : z - x ∈ Finset.Icc (fun _ => -(N : ℤ)) (fun _ => (N : ℤ)) :=
      (PercLib.Models.LongRange.mem_Icc_iff_norm_le (z - x) N).2 hnorm
    have huB : z - x ∈ B := Finset.mem_filter.2 ⟨huIcc, hx⟩
    apply Finset.mem_image.2
    exact ⟨z - x, huB, by simp⟩
  have hreal : (∑ x ∈ F, Wt 3 0 ‖x‖ * Wt 3 0 ‖z - x‖) ≤
      CriticalLRPConv.ballShellConst 7 1 0 * (1 + ‖z‖ + R) :=
    sum_case2NearProduct_seven_le z hR F hF
  calc
    (∑' x : Fin 7 → ℤ, if 1 + ‖z - x‖ ≤ R then ENNReal.ofReal
        (Wt 3 0 ‖x‖ * Wt 3 0 ‖z - x‖) else 0) =
      ∑' x : Fin 7 → ℤ, if x ∈ F then ENNReal.ofReal
        (Wt 3 0 ‖x‖ * Wt 3 0 ‖z - x‖) else 0 := by
      apply tsum_congr
      intro x
      by_cases hxF : x ∈ F
      · have hnear := hF x hxF
        norm_num [hxF, hnear]
      · have hnot : ¬ 1 + ‖z - x‖ ≤ R := by
          intro hnear
          exact hxF (hmem_of_near x hnear)
        norm_num [hxF, hnot]
    _ = ∑ x ∈ F, (if x ∈ F then ENNReal.ofReal
        (Wt 3 0 ‖x‖ * Wt 3 0 ‖z - x‖) else 0) := by
      exact tsum_eq_sum
        (f := fun x : Fin 7 → ℤ => if x ∈ F then ENNReal.ofReal
          (Wt 3 0 ‖x‖ * Wt 3 0 ‖z - x‖) else 0)
        (s := F) (fun x hx => by simp only [hx, ite_false])
    _ = ∑ x ∈ F, ENNReal.ofReal (Wt 3 0 ‖x‖ * Wt 3 0 ‖z - x‖) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp only [hx, ite_true]
    _ = ENNReal.ofReal (∑ x ∈ F, Wt 3 0 ‖x‖ * Wt 3 0 ‖z - x‖) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro x _
      exact mul_nonneg (Wt_nonneg (norm_nonneg _)) (Wt_nonneg (norm_nonneg _))
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

/-- At the source's relative scale `‖z‖ ≤ R/2`, the dimension-seven near
sum has the claimed `O(R)` upper bound for every `R ≥ 1`. -/
theorem case2NearProduct_indicator_le_seven_sourceScale (z : Fin 7 → ℤ)
    {R : ℝ} (hR : 1 ≤ R) (hz : ‖z‖ ≤ R / 2) :
    (∑' x : Fin 7 → ℤ, if 1 + ‖z - x‖ ≤ R then ENNReal.ofReal
      (Wt 3 0 ‖x‖ * Wt 3 0 ‖z - x‖) else 0) ≤ ENNReal.ofReal
        ((5 / 2 : ℝ) * CriticalLRPConv.ballShellConst 7 1 0 * R) := by
  have hK : 0 ≤ CriticalLRPConv.ballShellConst 7 1 0 :=
    CriticalLRPConv.ballShellConst_nonneg (by norm_num) (by norm_num) (by norm_num)
  refine (case2NearProduct_indicator_le_seven z (by linarith)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hs : 1 + ‖z‖ + R ≤ (5 / 2 : ℝ) * R := by linarith
  calc
    CriticalLRPConv.ballShellConst 7 1 0 * (1 + ‖z‖ + R) ≤
        CriticalLRPConv.ballShellConst 7 1 0 * ((5 / 2 : ℝ) * R) :=
      mul_le_mul_of_nonneg_left hs hK
    _ = (5 / 2 : ℝ) * CriticalLRPConv.ballShellConst 7 1 0 * R := by ring

/-- Non-vacuity in dimension seven: at `z=0`, `R=2`, the origin summand is
one, so the positive near sum bounded above is not identically zero. -/
example : (1 : ℝ≥0∞) ≤ ∑' x : Fin 7 → ℤ,
    if 1 + ‖(0 : Fin 7 → ℤ) - x‖ ≤ (2 : ℝ) then ENNReal.ofReal
      (Wt 3 0 ‖x‖ * Wt 3 0 ‖(0 : Fin 7 → ℤ) - x‖) else 0 := by
  calc
    (1 : ℝ≥0∞) = (if 1 + ‖(0 : Fin 7 → ℤ) - 0‖ ≤ (2 : ℝ) then ENNReal.ofReal
        (Wt 3 0 ‖(0 : Fin 7 → ℤ)‖ * Wt 3 0 ‖(0 : Fin 7 → ℤ) - 0‖) else 0) := by
      norm_num [CriticalLRPConv.Wt_zero_log]
    _ ≤ _ := ENNReal.le_tsum
      (f := fun x : Fin 7 → ℤ => if 1 + ‖(0 : Fin 7 → ℤ) - x‖ ≤ (2 : ℝ) then
        ENNReal.ofReal (Wt 3 0 ‖x‖ * Wt 3 0 ‖(0 : Fin 7 → ℤ) - x‖) else 0) 0

end PercLib.CriticalLRP.Orchestration.I512

#print axioms PercLib.CriticalLRP.Orchestration.I512.sum_case2NearProduct_seven_le
#print axioms PercLib.CriticalLRP.Orchestration.I512.case2NearProduct_indicator_le_seven
#print axioms PercLib.CriticalLRP.Orchestration.I512.case2NearProduct_indicator_le_seven_sourceScale
