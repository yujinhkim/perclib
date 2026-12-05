module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.AdapterSeven

/-!
# A centred near-ball estimate for Lemma I.5.12, dimension seven

This repairs the printed radius argument without assuming `2 ≤ α`.  When the
near radius is at most `(1 + ‖z‖) / 4`, the origin kernel is frozen on the
near ball and the centred kernel is summed by the lattice ball-shell bound.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

@[expose] public section

open scoped ENNReal BigOperators

namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv

/-- Freezing a pure power at a shifted half-radius costs exactly `8` for the
power `-3`. -/
theorem wt_three_freeze_shift {A v : ℝ} (hA : 0 < A) (hv : A / 2 ≤ 1 + v) :
    Wt 3 0 v ≤ 8 * A ^ (-3 : ℝ) := by
  rw [Wt_zero_log]
  have hbase : 0 < A / 2 := by linarith
  have hpow := Real.rpow_le_rpow_of_nonpos hbase hv (by norm_num : (-3 : ℝ) ≤ 0)
  have hdiv : (A / 2) ^ (-3 : ℝ) = 8 * A ^ (-3 : ℝ) := by
    rw [Real.div_rpow hA.le (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : (2 : ℝ) ^ (-3 : ℝ) = 1 / 8 := by
      norm_num [Real.rpow_neg, Real.rpow_natCast]
    rw [h2]
    ring
  exact hpow.trans_eq hdiv

/-- On a near ball small compared with `1 + ‖z‖`, the dimension-seven
near-kernel sum has order `(1 + ‖z‖)^(-3) * (1 + R)^4`. -/
theorem sum_case2NearProduct_seven_frozen (z : Fin 7 → ℤ) {R : ℝ}
    (hR : 0 ≤ R) (hRA : R ≤ (1 + ‖z‖) / 4)
    (F : Finset (Fin 7 → ℤ)) (hF : ∀ x ∈ F, 1 + ‖z - x‖ ≤ R) :
    (∑ x ∈ F, Wt 3 0 ‖x‖ * Wt 3 0 ‖z - x‖) ≤
      8 * CriticalLRPConv.ballShellConst 7 4 0 *
        (1 + ‖z‖) ^ (-3 : ℝ) * (1 + R) ^ (4 : ℝ) := by
  classical
  let A : ℝ := 1 + ‖z‖
  have hA : 0 < A := by dsimp [A]; linarith [norm_nonneg z]
  have hRA' : R ≤ A / 4 := by exact hRA
  have hterm : ∀ x ∈ F, Wt 3 0 ‖x‖ * Wt 3 0 ‖z - x‖ ≤
      (8 * A ^ (-3 : ℝ)) * Wt 3 0 ‖z - x‖ := by
    intro x hx
    have htri : ‖z‖ ≤ ‖x‖ + ‖z - x‖ := by
      calc
        ‖z‖ = ‖x + (z - x)‖ := by congr 1; abel
        _ ≤ ‖x‖ + ‖z - x‖ := norm_add_le _ _
    have hxnorm : A / 2 ≤ 1 + ‖x‖ := by
      have hnear := hF x hx
      dsimp [A]
      linarith
    exact mul_le_mul_of_nonneg_right (wt_three_freeze_shift hA hxnorm)
      (Wt_nonneg (norm_nonneg _))
  have hrad : ∀ x ∈ F, ‖z - x‖ ≤ R := by
    intro x hx
    linarith [hF x hx]
  have hballraw := CriticalLRPConv.ball_shell_bound_centred
    (d := 7) (a := 4) (c := 0) (S := R) (x := z) (F := F)
    (by norm_num) (by norm_num) (by norm_num) hR hrad
  have hball : (∑ x ∈ F, Wt 3 0 ‖z - x‖) ≤
      CriticalLRPConv.ballShellConst 7 4 0 * (1 + R) ^ (4 : ℝ) := by
    simpa only [Nat.cast_ofNat, show (7 : ℝ) - 4 = 3 by norm_num,
      neg_zero, Real.rpow_zero, mul_one] using hballraw
  have hconst : 0 ≤ 8 * A ^ (-3 : ℝ) := by positivity
  have hB : 0 ≤ CriticalLRPConv.ballShellConst 7 4 0 :=
    CriticalLRPConv.ballShellConst_nonneg (by norm_num) (by norm_num) (by norm_num)
  change (∑ x ∈ F, Wt 3 0 ‖x‖ * Wt 3 0 ‖z - x‖) ≤
    8 * CriticalLRPConv.ballShellConst 7 4 0 * A ^ (-3 : ℝ) * (1 + R) ^ (4 : ℝ)
  calc
    (∑ x ∈ F, Wt 3 0 ‖x‖ * Wt 3 0 ‖z - x‖) ≤
        ∑ x ∈ F, (8 * A ^ (-3 : ℝ)) * Wt 3 0 ‖z - x‖ :=
      Finset.sum_le_sum hterm
    _ = (8 * A ^ (-3 : ℝ)) * ∑ x ∈ F, Wt 3 0 ‖z - x‖ := by
      rw [Finset.mul_sum]
    _ ≤ (8 * A ^ (-3 : ℝ)) *
        (CriticalLRPConv.ballShellConst 7 4 0 * (1 + R) ^ (4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hball hconst
    _ = 8 * CriticalLRPConv.ballShellConst 7 4 0 * A ^ (-3 : ℝ) *
        (1 + R) ^ (4 : ℝ) := by ring

/-- Indicator-tsum form of the frozen near-ball bound. -/
theorem case2NearProduct_indicator_le_seven_frozen (z : Fin 7 → ℤ) {R : ℝ}
    (hR : 0 ≤ R) (hRA : R ≤ (1 + ‖z‖) / 4) :
    (∑' x : Fin 7 → ℤ, if 1 + ‖z - x‖ ≤ R then ENNReal.ofReal
      (Wt 3 0 ‖x‖ * Wt 3 0 ‖z - x‖) else 0) ≤ ENNReal.ofReal
        (8 * CriticalLRPConv.ballShellConst 7 4 0 *
          (1 + ‖z‖) ^ (-3 : ℝ) * (1 + R) ^ (4 : ℝ)) := by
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
      8 * CriticalLRPConv.ballShellConst 7 4 0 *
        (1 + ‖z‖) ^ (-3 : ℝ) * (1 + R) ^ (4 : ℝ) :=
    sum_case2NearProduct_seven_frozen z hR hRA F hF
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

/-- Arbitrary-source adapter for the frozen dimension-seven near bound. -/
theorem case2Near_le_ofReal_seven_frozen (M : SourceModelData) (hd : M.d = 7)
    (z : M.V) {R : ℝ} (hR : 0 ≤ R) (hRA : R ≤ (1 + ‖z‖) / 4) :
    case2Near M z R ≤ ENNReal.ofReal
      (8 * CriticalLRPConv.ballShellConst 7 4 0 *
        (1 + ‖z‖) ^ (-3 : ℝ) * (1 + R) ^ (4 : ℝ)) := by
  rcases M with ⟨d, hd1, α, hα, S, K, hK, hKa, hKd, hKi, he⟩
  dsimp only at hd z hRA ⊢
  subst d
  rw [case2Near]
  norm_num only [Nat.cast_ofNat, show (7 : ℝ) - 4 = 3 by norm_num]
  exact case2NearProduct_indicator_le_seven_frozen z hR hRA

#print axioms wt_three_freeze_shift
#print axioms sum_case2NearProduct_seven_frozen
#print axioms case2NearProduct_indicator_le_seven_frozen
#print axioms case2Near_le_ofReal_seven_frozen

end PercLib.CriticalLRP.Orchestration.I512
