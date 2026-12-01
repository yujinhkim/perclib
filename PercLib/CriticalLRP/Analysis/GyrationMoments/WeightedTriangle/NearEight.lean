/-
Case 2 of Lemma I.5.12: the d = 8 near-kernel regime.

Accepted and independently rebuilt from Ultramath `smx51hdph`, member `m2`.
Production review base `4f348f826f329cf3c8df23a179d1110bcfee1680`;
reviewed scratch source `.ultramath/smx51hdph/m2/NearEight.lean`.

Source: Tom Hutchcroft, Critical long-range percolation I,
arXiv:2508.18807v1, p. 65 (paper-tex.txt lines 1953--1967).
The proof is a finite radial-layer estimate followed by Cauchy--Schwarz.
No marginal infinite-volume convolution theorem is used.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.Basic
public import PercLib.CriticalLRP.Analysis.LatticeConvolution.WeightLp
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The `d = 8` near-kernel regime

The squared exponent-four kernels have the critical radial exponent eight.
Exact lattice layer counts reduce their finite ball sums to harmonic sums.
Cauchy--Schwarz then gives the literal finite near estimate; all radii remain
finite and the final indicator sum is converted exactly to `ℝ≥0∞`.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false

@[expose] public section

open scoped ENNReal BigOperators

namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv
open PercLib.CriticalLRP.FiniteVolume

/-- One critical radial layer has at most a constant times the reciprocal
of its radius.  This is the endpoint `s = d` of the layer-counting argument. -/
lemma card_mul_Wt_critical_le {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    ((box d (m + 1) \ box d m).card : ℝ) * Wt (d : ℝ) 0 ((m + 1 : ℕ) : ℝ) ≤
      (2 * (d : ℝ) * 3 ^ (d - 1)) * (((m + 1 : ℕ) : ℝ))⁻¹ := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hbase : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hcard : ((box d (m + 1) \ box d m).card : ℝ) ≤
      2 * (d : ℝ) * ((2 * m + 3 : ℕ) : ℝ) ^ (d - 1) := by
    rw [card_box_sdiff]
    exact layer_le d m
  have h3m : ((2 * m + 3 : ℕ) : ℝ) ≤ 3 * ((m + 1 : ℕ) : ℝ) := by
    have h : 2 * m + 3 ≤ 3 * (m + 1) := by omega
    exact_mod_cast h
  have hpow : ((2 * m + 3 : ℕ) : ℝ) ^ (d - 1) ≤
      3 ^ (d - 1) * ((m + 1 : ℕ) : ℝ) ^ (d - 1) := by
    calc
      ((2 * m + 3 : ℕ) : ℝ) ^ (d - 1) ≤
          (3 * ((m + 1 : ℕ) : ℝ)) ^ (d - 1) :=
        pow_le_pow_left₀ (by positivity) h3m _
      _ = 3 ^ (d - 1) * ((m + 1 : ℕ) : ℝ) ^ (d - 1) := by rw [mul_pow]
  have hrpow : (1 + ((m + 1 : ℕ) : ℝ)) ^ (-(d : ℝ)) ≤
      ((m + 1 : ℕ) : ℝ) ^ (-(d : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hbase (by linarith) (by linarith)
  have hpoweq : ((m + 1 : ℕ) : ℝ) ^ (d - 1) *
      ((m + 1 : ℕ) : ℝ) ^ (-(d : ℝ)) =
        ((m + 1 : ℕ) : ℝ) ^ (-1 : ℝ) := by
    rw [← Real.rpow_natCast ((m + 1 : ℕ) : ℝ) (d - 1),
      ← Real.rpow_add hbase, Nat.cast_sub hd]
    congr 1
    ring
  rw [Wt_zero_log]
  calc
    ((box d (m + 1) \ box d m).card : ℝ) *
        (1 + ((m + 1 : ℕ) : ℝ)) ^ (-(d : ℝ)) ≤
      (2 * (d : ℝ) * ((2 * m + 3 : ℕ) : ℝ) ^ (d - 1)) *
        (1 + ((m + 1 : ℕ) : ℝ)) ^ (-(d : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (by positivity) _)
    _ ≤ (2 * (d : ℝ) * (3 ^ (d - 1) * ((m + 1 : ℕ) : ℝ) ^ (d - 1))) *
        ((m + 1 : ℕ) : ℝ) ^ (-(d : ℝ)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hrpow
        (Real.rpow_nonneg (by positivity) _) (by positivity)
    _ = (2 * (d : ℝ) * 3 ^ (d - 1)) *
        (((m + 1 : ℕ) : ℝ) ^ (d - 1) *
          ((m + 1 : ℕ) : ℝ) ^ (-(d : ℝ))) := by ring
    _ = (2 * (d : ℝ) * 3 ^ (d - 1)) *
        ((m + 1 : ℕ) : ℝ) ^ (-1 : ℝ) := by rw [hpoweq]
    _ = (2 * (d : ℝ) * 3 ^ (d - 1)) * (((m + 1 : ℕ) : ℝ))⁻¹ := by
      rw [Real.rpow_neg_one]

/-- The exact critical weight over an integer lattice box is bounded by a
constant times `1 + log (2 + N)`. -/
theorem sum_box_Wt_critical_le {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    (∑ y ∈ box d N, Wt (d : ℝ) 0 ‖y‖) ≤
      1 + (2 * (d : ℝ) * 3 ^ (d - 1)) * (1 + LamR (N : ℝ)) := by
  classical
  let K : ℝ := 2 * (d : ℝ) * 3 ^ (d - 1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hzero : Wt (d : ℝ) 0 ((0 : ℕ) : ℝ) = 1 := by
    norm_num [Wt_zero_log]
  have hHreal : (harmonic N : ℝ) =
      ∑ m ∈ Finset.range N, (((m + 1 : ℕ) : ℝ))⁻¹ := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Nat.cast_add, Nat.cast_one]
    push_cast
    rfl
  have hsum : (∑ m ∈ Finset.range N,
      ((box d (m + 1) \ box d m).card : ℝ) * Wt (d : ℝ) 0 ((m + 1 : ℕ) : ℝ)) ≤
        K * (harmonic N : ℝ) := by
    calc
      (∑ m ∈ Finset.range N,
          ((box d (m + 1) \ box d m).card : ℝ) *
            Wt (d : ℝ) 0 ((m + 1 : ℕ) : ℝ)) ≤
        ∑ m ∈ Finset.range N, K * (((m + 1 : ℕ) : ℝ))⁻¹ := by
          apply Finset.sum_le_sum
          intro m _
          exact card_mul_Wt_critical_le hd m
      _ = K * ∑ m ∈ Finset.range N, (((m + 1 : ℕ) : ℝ))⁻¹ := by
        rw [Finset.mul_sum]
      _ = K * (harmonic N : ℝ) := by rw [hHreal]
  have hlog : Real.log (N : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) := by
    by_cases hN : N = 0
    · simp [hN]
    · apply Real.log_le_log
      · exact_mod_cast Nat.pos_of_ne_zero hN
      · exact_mod_cast Nat.le_succ N
  have hlam : Real.log ((N + 1 : ℕ) : ℝ) ≤ LamR (N : ℝ) := by
    unfold LamR
    apply Real.log_le_log (by positivity)
    push_cast
    linarith
  have hH : (harmonic N : ℝ) ≤ 1 + LamR (N : ℝ) := by
    have h := harmonic_le_one_add_log N
    dsimp only [K] at hK ⊢
    linarith
  calc
    (∑ y ∈ box d N, Wt (d : ℝ) 0 ‖y‖) =
        Wt (d : ℝ) 0 ((0 : ℕ) : ℝ) + ∑ m ∈ Finset.range N,
          ((box d (m + 1) \ box d m).card : ℝ) *
            Wt (d : ℝ) 0 ((m + 1 : ℕ) : ℝ) := by
      simpa only [coe_norm_eq_linfNorm] using
        (sum_box_eq d N (fun n : ℕ => Wt (d : ℝ) 0 (n : ℝ)))
    _ = 1 + ∑ m ∈ Finset.range N,
          ((box d (m + 1) \ box d m).card : ℝ) *
            Wt (d : ℝ) 0 ((m + 1 : ℕ) : ℝ) := by rw [hzero]
    _ ≤ 1 + K * (harmonic N : ℝ) := by gcongr
    _ ≤ 1 + K * (1 + LamR (N : ℝ)) := by gcongr
    _ = 1 + (2 * (d : ℝ) * 3 ^ (d - 1)) * (1 + LamR (N : ℝ)) := rfl

/-- Finite-set form of the critical-ball estimate at a nonnegative real radius. -/
theorem sum_Wt_critical_of_norm_le {d : ℕ} (hd : 1 ≤ d) {S : ℝ} (hS : 0 ≤ S)
    (F : Finset (Fin d → ℤ)) (hF : ∀ y ∈ F, ‖y‖ ≤ S) :
    (∑ y ∈ F, Wt (d : ℝ) 0 ‖y‖) ≤
      1 + (2 * (d : ℝ) * 3 ^ (d - 1)) * (1 + LamR S) := by
  classical
  let N : ℕ := ⌊S⌋₊
  have hsub : F ⊆ box d N := by
    intro y hy
    apply mem_box_iff.mpr
    apply Nat.le_floor
    rw [← coe_norm_eq_linfNorm]
    exact hF y hy
  have hLam : LamR (N : ℝ) ≤ LamR S :=
    LamR_mono (by positivity) (Nat.floor_le hS)
  have hK : 0 ≤ (2 * (d : ℝ) * 3 ^ (d - 1)) := by positivity
  calc
    (∑ y ∈ F, Wt (d : ℝ) 0 ‖y‖) ≤ ∑ y ∈ box d N, Wt (d : ℝ) 0 ‖y‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => Wt_nonneg (norm_nonneg _))
    _ ≤ 1 + (2 * (d : ℝ) * 3 ^ (d - 1)) * (1 + LamR (N : ℝ)) :=
      sum_box_Wt_critical_le hd N
    _ ≤ 1 + (2 * (d : ℝ) * 3 ^ (d - 1)) * (1 + LamR S) := by gcongr

end PercLib.CriticalLRP.Orchestration.I512

#print axioms PercLib.CriticalLRP.Orchestration.I512.card_mul_Wt_critical_le
#print axioms PercLib.CriticalLRP.Orchestration.I512.sum_box_Wt_critical_le
#print axioms PercLib.CriticalLRP.Orchestration.I512.sum_Wt_critical_of_norm_le


namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv
open PercLib.CriticalLRP.FiniteVolume

/-- Finite-window form of the `d=8` near estimate.  Cauchy--Schwarz
bounds the square by two critical-ball sums; no infinite sum is formed. -/
theorem sum_case2NearProduct_eight_le (z : Fin 8 → ℤ) {R : ℝ} (hR : 0 ≤ R)
    (F : Finset (Fin 8 → ℤ)) (hF : ∀ x ∈ F, 1 + ‖z - x‖ ≤ R) :
    (∑ x ∈ F, Wt 4 0 ‖x‖ * Wt 4 0 ‖z - x‖) ≤
      1 + (2 * (8 : ℝ) * 3 ^ (8 - 1)) * (1 + LamR (‖z‖ + R)) := by
  classical
  let K : ℝ := 2 * (8 : ℝ) * 3 ^ (8 - 1)
  let B : ℝ → ℝ := fun S => 1 + K * (1 + LamR S)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hB (S : ℝ) (hS : 0 ≤ S) : 0 ≤ B S := by
    have hL := LamR_nonneg hS
    dsimp [B]
    positivity
  have hsq (x : Fin 8 → ℤ) : (Wt 4 0 ‖x‖) ^ 2 = Wt 8 0 ‖x‖ := by
    rw [CriticalLRPConv.Wt_sq (norm_nonneg _)]
    norm_num
  have hsqshift (x : Fin 8 → ℤ) : (Wt 4 0 ‖z - x‖) ^ 2 = Wt 8 0 ‖z - x‖ := by
    rw [CriticalLRPConv.Wt_sq (norm_nonneg _)]
    norm_num
  have hrad1 : ∀ x ∈ F, ‖x‖ ≤ ‖z‖ + R := by
    intro x hx
    have hnear := hF x hx
    have htri : ‖x‖ ≤ ‖z‖ + ‖z - x‖ := by
      simpa using norm_sub_le z (z - x)
    linarith
  have h1raw := sum_Wt_critical_of_norm_le (d := 8) (by norm_num)
    (S := ‖z‖ + R) (by positivity) F hrad1
  have h1 : (∑ x ∈ F, (Wt 4 0 ‖x‖) ^ 2) ≤ B (‖z‖ + R) := by
    simp_rw [hsq]
    simpa only [B, K, Nat.cast_ofNat, Nat.reduceSub] using h1raw
  let G := F.image (fun x : Fin 8 → ℤ => z - x)
  have hinj : Set.InjOn (fun x : Fin 8 → ℤ => z - x) (F : Set (Fin 8 → ℤ)) := by
    intro x _ y _ hxy
    have h := congrArg (fun u : Fin 8 → ℤ => z - u) hxy
    simpa using h
  have hrad2 : ∀ u ∈ G, ‖u‖ ≤ R := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    have hnear := hF x hx
    linarith
  have h2raw := sum_Wt_critical_of_norm_le (d := 8) (by norm_num) hR G hrad2
  have h2 : (∑ x ∈ F, (Wt 4 0 ‖z - x‖) ^ 2) ≤ B R := by
    rw [show (∑ x ∈ F, (Wt 4 0 ‖z - x‖) ^ 2) =
      ∑ u ∈ G, (Wt 4 0 ‖u‖) ^ 2 from
        (Finset.sum_image (f := fun u : Fin 8 → ℤ => (Wt 4 0 ‖u‖) ^ 2) hinj).symm]
    simp_rw [hsq]
    simpa only [B, K, Nat.cast_ofNat, Nat.reduceSub] using h2raw
  have hsmall : B R ≤ B (‖z‖ + R) := by
    dsimp [B]
    have hL := LamR_mono hR (by linarith [norm_nonneg z] : R ≤ ‖z‖ + R)
    gcongr
  have hsq1nonneg : 0 ≤ ∑ x ∈ F, (Wt 4 0 ‖x‖) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq2nonneg : 0 ≤ ∑ x ∈ F, (Wt 4 0 ‖z - x‖) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq F
    (fun x : Fin 8 → ℤ => Wt 4 0 ‖x‖) (fun x : Fin 8 → ℤ => Wt 4 0 ‖z - x‖)
  have hsquare : (∑ x ∈ F, Wt 4 0 ‖x‖ * Wt 4 0 ‖z - x‖) ^ 2 ≤
      (B (‖z‖ + R)) ^ 2 := by
    calc
      (∑ x ∈ F, Wt 4 0 ‖x‖ * Wt 4 0 ‖z - x‖) ^ 2 ≤
          (∑ x ∈ F, (Wt 4 0 ‖x‖) ^ 2) * ∑ x ∈ F, (Wt 4 0 ‖z - x‖) ^ 2 := hcs
      _ ≤ B (‖z‖ + R) * B R :=
        mul_le_mul h1 h2 hsq2nonneg (hB _ (by positivity))
      _ ≤ B (‖z‖ + R) * B (‖z‖ + R) :=
        mul_le_mul_of_nonneg_left hsmall (hB _ (by positivity))
      _ = (B (‖z‖ + R)) ^ 2 := by ring
  have hsum : 0 ≤ ∑ x ∈ F, Wt 4 0 ‖x‖ * Wt 4 0 ‖z - x‖ :=
    Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Wt_nonneg (norm_nonneg _)) (Wt_nonneg (norm_nonneg _))
  exact ((sq_le_sq₀ hsum (hB _ (by positivity))).mp hsquare).trans_eq (by rfl)

/-- The exact dimension-eight indicator sum is bounded by the displayed
finite logarithmic expression.  The filtered integer box contains precisely
all potentially nonzero summands. -/
theorem case2NearProduct_indicator_le_eight (z : Fin 8 → ℤ) {R : ℝ} (hR : 0 ≤ R) :
    (∑' x : Fin 8 → ℤ, if 1 + ‖z - x‖ ≤ R then ENNReal.ofReal
      (Wt 4 0 ‖x‖ * Wt 4 0 ‖z - x‖) else 0) ≤ ENNReal.ofReal
        (1 + (2 * (8 : ℝ) * 3 ^ (8 - 1)) * (1 + LamR (‖z‖ + R))) := by
  classical
  let N : ℕ := ⌊R⌋₊ + 1
  let B : Finset (Fin 8 → ℤ) :=
    (Finset.Icc (fun _ => -(N : ℤ)) (fun _ => (N : ℤ))).filter
      (fun u => 1 + ‖u‖ ≤ R)
  let F : Finset (Fin 8 → ℤ) := B.image (fun u : Fin 8 → ℤ => z - u)
  have hF : ∀ x ∈ F, 1 + ‖z - x‖ ≤ R := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    have huB := (Finset.mem_filter.mp hu).2
    simpa using huB
  have hmem_of_near : ∀ x : Fin 8 → ℤ, 1 + ‖z - x‖ ≤ R → x ∈ F := by
    intro x hx
    have hRN : R ≤ (N : ℝ) := by
      simpa [N] using (Nat.lt_floor_add_one R).le
    have hnorm : ‖z - x‖ ≤ (N : ℝ) := by linarith
    have huIcc : z - x ∈ Finset.Icc (fun _ => -(N : ℤ)) (fun _ => (N : ℤ)) :=
      (PercLib.Models.LongRange.mem_Icc_iff_norm_le (z - x) N).2 hnorm
    have huB : z - x ∈ B := Finset.mem_filter.2 ⟨huIcc, hx⟩
    apply Finset.mem_image.2
    exact ⟨z - x, huB, by simp⟩
  have hreal : (∑ x ∈ F, Wt 4 0 ‖x‖ * Wt 4 0 ‖z - x‖) ≤
      1 + (2 * (8 : ℝ) * 3 ^ (8 - 1)) * (1 + LamR (‖z‖ + R)) :=
    sum_case2NearProduct_eight_le z hR F hF
  calc
    (∑' x : Fin 8 → ℤ, if 1 + ‖z - x‖ ≤ R then ENNReal.ofReal
        (Wt 4 0 ‖x‖ * Wt 4 0 ‖z - x‖) else 0) =
      ∑' x : Fin 8 → ℤ, if x ∈ F then ENNReal.ofReal
        (Wt 4 0 ‖x‖ * Wt 4 0 ‖z - x‖) else 0 := by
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
        (Wt 4 0 ‖x‖ * Wt 4 0 ‖z - x‖) else 0) := by
      exact tsum_eq_sum
        (f := fun x : Fin 8 → ℤ => if x ∈ F then ENNReal.ofReal
          (Wt 4 0 ‖x‖ * Wt 4 0 ‖z - x‖) else 0)
        (s := F) (fun x hx => by simp only [hx, ite_false])
    _ = ∑ x ∈ F, ENNReal.ofReal (Wt 4 0 ‖x‖ * Wt 4 0 ‖z - x‖) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp only [hx, ite_true]
    _ = ENNReal.ofReal (∑ x ∈ F, Wt 4 0 ‖x‖ * Wt 4 0 ‖z - x‖) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro x _
      exact mul_nonneg (Wt_nonneg (norm_nonneg _)) (Wt_nonneg (norm_nonneg _))
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

/-- At the source's relative scale, the two logarithmic radii are comparable. -/
lemma LamR_norm_add_le_two_LamR (z : Fin 8 → ℤ) {R : ℝ} (hR : 1 ≤ R)
    (hz : ‖z‖ ≤ R / 2) :
    LamR (‖z‖ + R) ≤ 2 * LamR R := by
  have hn := norm_nonneg z
  have harg : 2 + (‖z‖ + R) ≤ (2 + R) ^ 2 := by nlinarith [sq_nonneg R]
  have hlog := Real.log_le_log (show 0 < 2 + (‖z‖ + R) by positivity) harg
  rw [Real.log_pow] at hlog
  norm_num at hlog
  exact hlog

/-- Source-scale form: for `R ≥ 1` and `‖z‖ ≤ R/2`, the literal near sum is
at most an explicit constant multiple of `1 + log (2 + R)`. -/
theorem case2NearProduct_indicator_le_eight_sourceScale (z : Fin 8 → ℤ)
    {R : ℝ} (hR : 1 ≤ R) (hz : ‖z‖ ≤ R / 2) :
    (∑' x : Fin 8 → ℤ, if 1 + ‖z - x‖ ≤ R then ENNReal.ofReal
      (Wt 4 0 ‖x‖ * Wt 4 0 ‖z - x‖) else 0) ≤ ENNReal.ofReal
        (2 * (1 + (2 * (8 : ℝ) * 3 ^ (8 - 1)) * (1 + LamR R))) := by
  let K : ℝ := 2 * (8 : ℝ) * 3 ^ (8 - 1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hL : 0 ≤ LamR R := LamR_nonneg (by linarith)
  have hlog := LamR_norm_add_le_two_LamR z hR hz
  refine (case2NearProduct_indicator_le_eight z (by linarith)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  dsimp only [K] at hK hL ⊢
  nlinarith

end PercLib.CriticalLRP.Orchestration.I512

#print axioms PercLib.CriticalLRP.Orchestration.I512.sum_case2NearProduct_eight_le
#print axioms PercLib.CriticalLRP.Orchestration.I512.case2NearProduct_indicator_le_eight
#print axioms PercLib.CriticalLRP.Orchestration.I512.LamR_norm_add_le_two_LamR
#print axioms PercLib.CriticalLRP.Orchestration.I512.case2NearProduct_indicator_le_eight_sourceScale


namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv

/-- The same source-scale estimate with `log R` rather than `log (2+R)`.
The additive one keeps the bound nontrivial at `R=1`. -/
theorem case2NearProduct_indicator_le_eight_log (z : Fin 8 → ℤ)
    {R : ℝ} (hR : 1 ≤ R) (hz : ‖z‖ ≤ R / 2) :
    (∑' x : Fin 8 → ℤ, if 1 + ‖z - x‖ ≤ R then ENNReal.ofReal
      (Wt 4 0 ‖x‖ * Wt 4 0 ‖z - x‖) else 0) ≤ ENNReal.ofReal
        ((2 + 6 * (2 * (8 : ℝ) * 3 ^ (8 - 1))) * (1 + Real.log R)) := by
  let K : ℝ := 2 * (8 : ℝ) * 3 ^ (8 - 1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  have hlog3 : Real.log 3 ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    norm_num at h ⊢
    exact h
  have hlog : LamR R ≤ 2 + Real.log R := by
    calc
      LamR R = Real.log (2 + R) := rfl
      _ ≤ Real.log (3 * R) := Real.log_le_log (by positivity) (by nlinarith)
      _ = Real.log 3 + Real.log R := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 2 + Real.log R := by linarith
  have hmul := mul_le_mul_of_nonneg_left hlog hK
  have hKlog : 0 ≤ K * Real.log R := mul_nonneg hK hlogR
  refine (case2NearProduct_indicator_le_eight_sourceScale z hR hz).trans
    (ENNReal.ofReal_le_ofReal ?_)
  dsimp only [K] at hK hmul hKlog ⊢
  nlinarith

/-- Non-vacuity in dimension eight: at `z=0`, `R=2`, the origin summand is
one, so the finite near family bounded above is not identically zero. -/
example : (1 : ℝ≥0∞) ≤ ∑' x : Fin 8 → ℤ,
    if 1 + ‖(0 : Fin 8 → ℤ) - x‖ ≤ (2 : ℝ) then ENNReal.ofReal
      (Wt 4 0 ‖x‖ * Wt 4 0 ‖(0 : Fin 8 → ℤ) - x‖) else 0 := by
  calc
    (1 : ℝ≥0∞) = (if 1 + ‖(0 : Fin 8 → ℤ) - 0‖ ≤ (2 : ℝ) then ENNReal.ofReal
        (Wt 4 0 ‖(0 : Fin 8 → ℤ)‖ * Wt 4 0 ‖(0 : Fin 8 → ℤ) - 0‖) else 0) := by
      norm_num [CriticalLRPConv.Wt_zero_log]
    _ ≤ _ := ENNReal.le_tsum
      (f := fun x : Fin 8 → ℤ => if 1 + ‖(0 : Fin 8 → ℤ) - x‖ ≤ (2 : ℝ) then
        ENNReal.ofReal (Wt 4 0 ‖x‖ * Wt 4 0 ‖(0 : Fin 8 → ℤ) - x‖) else 0) 0

end PercLib.CriticalLRP.Orchestration.I512

#print axioms PercLib.CriticalLRP.Orchestration.I512.case2NearProduct_indicator_le_eight_log


namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv

/-- Logarithmic near estimate at any fixed relative scale `‖z‖ ≤ q R`.
This version is the one used for a general source ball: `q` need not be `1/2`. -/
theorem case2NearProduct_indicator_le_eight_log_of_norm_le (z : Fin 8 → ℤ)
    {q R : ℝ} (hq : 0 ≤ q) (hR : 4 ≤ R) (hz : ‖z‖ ≤ q * R) :
    (∑' x : Fin 8 → ℤ, if 1 + ‖z - x‖ ≤ R then ENNReal.ofReal
      (Wt 4 0 ‖x‖ * Wt 4 0 ‖z - x‖) else 0) ≤ ENNReal.ofReal
        ((1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) * (1 + q)) *
          (1 + Real.log R)) := by
  let K : ℝ := 2 * (8 : ℝ) * 3 ^ (8 - 1)
  let A : ℝ := 1 + q
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hApos : 0 < A := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hrad : ‖z‖ + R ≤ A * R := by
    calc
      ‖z‖ + R ≤ q * R + R := add_le_add hz le_rfl
      _ = A * R := by dsimp [A]; ring
  have hAR : 2 ≤ A * R := by
    have hRA : R ≤ A * R := by
      calc
        R = 1 * R := (one_mul _).symm
        _ ≤ A * R := mul_le_mul_of_nonneg_right hA hR0
    linarith
  have harg : 2 + (‖z‖ + R) ≤ (2 * A) * R := by linarith
  have hlog : LamR (‖z‖ + R) ≤ (2 * A - 1) + Real.log R := by
    calc
      LamR (‖z‖ + R) = Real.log (2 + (‖z‖ + R)) := rfl
      _ ≤ Real.log ((2 * A) * R) :=
        Real.log_le_log (by positivity) harg
      _ = Real.log (2 * A) + Real.log R :=
        Real.log_mul (by positivity) (by linarith)
      _ ≤ (2 * A - 1) + Real.log R := by
        have h := Real.log_le_sub_one_of_pos (show 0 < 2 * A by positivity)
        linarith
  have hmul := mul_le_mul_of_nonneg_left hlog hK
  have hKlog : 0 ≤ K * Real.log R := mul_nonneg hK hlogR
  refine (case2NearProduct_indicator_le_eight z hR0).trans
    (ENNReal.ofReal_le_ofReal ?_)
  dsimp only [K, A] at hK hmul hKlog ⊢
  nlinarith

end PercLib.CriticalLRP.Orchestration.I512

#print axioms PercLib.CriticalLRP.Orchestration.I512.case2NearProduct_indicator_le_eight_log_of_norm_le


namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv

/-- General-model adapter for the exact finite-radius dimension-eight near
indicator estimate.  The vertex type is definitionally `Fin M.d → ℤ`. -/
theorem case2Near_le_ofReal_eight (M : SourceModelData) (hd : M.d = 8)
    (z : M.V) {R : ℝ} (hR : 0 ≤ R) :
    case2Near M z R ≤ ENNReal.ofReal
      (1 + (2 * (8 : ℝ) * 3 ^ (8 - 1)) * (1 + LamR (‖z‖ + R))) := by
  rcases M with ⟨d, hd1, α, hα, S, K, hK, hKa, hKd, hKi, he⟩
  dsimp only at hd z ⊢
  subst d
  rw [case2Near]
  norm_num only [Nat.cast_ofNat, show (8 : ℝ) - 4 = 4 by norm_num]
  convert case2NearProduct_indicator_le_eight z hR using 1
  norm_num

/-- The general-model logarithmic near estimate at an explicit relative
scale.  No identification of `q` with `1/2` is made. -/
theorem case2Near_le_ofReal_eight_log_of_norm_le (M : SourceModelData)
    (hd : M.d = 8) (z : M.V) {q R : ℝ}
    (hq : 0 ≤ q) (hR : 4 ≤ R) (hz : ‖z‖ ≤ q * R) :
    case2Near M z R ≤ ENNReal.ofReal
      ((1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) * (1 + q)) *
        (1 + Real.log R)) := by
  rcases M with ⟨d, hd1, α, hα, S, K, hK, hKa, hKd, hKi, he⟩
  dsimp only at hd z ⊢
  subst d
  rw [case2Near]
  norm_num only [Nat.cast_ofNat, show (8 : ℝ) - 4 = 4 by norm_num]
  convert case2NearProduct_indicator_le_eight_log_of_norm_le z hq hR hz using 1
  norm_num

/-- Source-ball form of the dimension-eight near estimate.  The constant
contains the actual source-to-supremum norm denominator `srcLowerUnit`. -/
theorem case2Near_le_ofReal_eight_log_sourceBall (M : SourceModelData)
    (hd : M.d = 8) {r R : ℝ} (hr : 2 ≤ r) (hR : 2 * r ≤ R)
    (z : M.V) (hz : z ∈ M.ball r) :
    case2Near M z R ≤ ENNReal.ofReal
      ((1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
          (1 + 1 / (2 * srcLowerUnit M.S))) * (1 + Real.log R)) := by
  have hc : 0 < srcLowerUnit M.S := srcLowerUnit_pos M.S M.hd
  have hR4 : 4 ≤ R := by linarith
  have hzS : M.S.ρ (toVec z) ≤ r := hz
  have hlow := srcLowerUnit_mul_linfNorm_le M.S M.hd z
  rw [← coe_norm_eq_linfNorm] at hlow
  have hn : srcLowerUnit M.S * ‖z‖ ≤ r := hlow.trans hzS
  have hznorm : ‖z‖ ≤ (1 / (2 * srcLowerUnit M.S)) * R := by
    have hdiv : ‖z‖ ≤ R / (2 * srcLowerUnit M.S) := by
      apply (le_div_iff₀ (show 0 < 2 * srcLowerUnit M.S by positivity)).2
      nlinarith
    calc
      ‖z‖ ≤ R / (2 * srcLowerUnit M.S) := hdiv
      _ = (1 / (2 * srcLowerUnit M.S)) * R := by field_simp
  exact case2Near_le_ofReal_eight_log_of_norm_le M hd z
    (q := 1 / (2 * srcLowerUnit M.S)) (by positivity) hR4 hznorm

/-- Source-radius near/far estimate in dimension eight with the near kernel
evaluated logarithmically.  The finite-`R` far coefficient and the exact
cutoff first moment are retained unchanged. -/
theorem weightedTriangleX_le_eight_near_eval_add_far_sourceBall
    (M : SourceModelData) (hd : M.d = 8) {C : ℝ} (hC : 1 ≤ C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (r R : ℝ) (z : M.V) (hr : 2 ≤ r) (hR : 2 * r ≤ R) (hz : z ∈ M.ball r) :
    weightedTriangleX M r z ≤
      ENNReal.ofReal (case2NearConst M C) * ENNReal.ofReal
          ((1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
            (1 + 1 / (2 * srcLowerUnit M.S))) * (1 + Real.log R)) +
        ENNReal.ofReal (case2FarConst M C (1 / (2 * srcLowerUnit M.S)) R) *
          M.cutMoment 1 r := by
  refine (weightedTriangleX_le_case2Near_add_far_sourceBall M (by omega) hC hHD
    r R z hr hR hz).trans ?_
  exact add_le_add
    (mul_le_mul le_rfl (case2Near_le_ofReal_eight_log_sourceBall M hd hr hR z hz)
      bot_le bot_le) le_rfl

end PercLib.CriticalLRP.Orchestration.I512

#print axioms PercLib.CriticalLRP.Orchestration.I512.case2Near_le_ofReal_eight
#print axioms PercLib.CriticalLRP.Orchestration.I512.case2Near_le_ofReal_eight_log_of_norm_le
#print axioms PercLib.CriticalLRP.Orchestration.I512.case2Near_le_ofReal_eight_log_sourceBall
#print axioms PercLib.CriticalLRP.Orchestration.I512.weightedTriangleX_le_eight_near_eval_add_far_sourceBall
