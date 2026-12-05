
module
public import PercLib.CriticalLRP.Analysis.LatticeBallRiemann
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I518.Defs

/-!
Source: T. Hutchcroft, Critical long-range percolation I, arXiv:2508.18807v1,
the lattice-ball replacement in the proofs of Lemmas I.5.18 and I.5.29.

This file packages the existing cell discrepancy as an actual power-law error.
No probabilistic input is assumed.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology Pointwise Asymptotics

namespace LongRangePercolation.LatticeBallRiemann.SourceNormData

variable {d : ℕ}

/-- The shell estimate used by the weighted Riemann-sum error, with the same
explicit constant as in `ncard_latticeBall_sub_pow_isBigO`. -/
theorem pow_shell_le_explicit (N : SourceNormData d) (hd : 0 < d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, max 1 N.cubeConst ≤ R →
      (R + N.cubeConst) ^ d - (R - N.cubeConst) ^ d ≤ K * R ^ (d - 1) := by
  have hC : (0 : ℝ) ≤ N.cubeConst := N.cubeConst_nonneg
  refine ⟨(d : ℝ) * (2 * N.cubeConst) * (1 + N.cubeConst) ^ (d - 1), ?_, ?_⟩
  · have h1 : (0 : ℝ) ≤ (d : ℝ) * (2 * N.cubeConst) := by positivity
    exact mul_nonneg h1 (pow_nonneg (by linarith) _)
  · intro R hR
    have hR1 : (1 : ℝ) ≤ R := le_trans (le_max_left _ _) hR
    have hRC : N.cubeConst ≤ R := le_trans (le_max_right _ _) hR
    have hCd0 : (0 : ℝ) ≤ R - N.cubeConst := by linarith
    have hshell : (R + N.cubeConst) ^ d - (R - N.cubeConst) ^ d
        ≤ (d : ℝ) * (2 * N.cubeConst) * (R + N.cubeConst) ^ (d - 1) := by
      have hpow := pow_succ_sub_pow_succ_le (a := R + N.cubeConst)
        (b := R - N.cubeConst) hCd0 (by linarith) (d - 1)
      have hdd : d - 1 + 1 = d := Nat.sub_add_cancel hd
      rw [hdd] at hpow
      have hcast : (((d - 1 : ℕ)) : ℝ) + 1 = (d : ℝ) := by
        rw [Nat.cast_sub hd]
        norm_num
      rw [hcast] at hpow
      calc (R + N.cubeConst) ^ d - (R - N.cubeConst) ^ d
          ≤ (d : ℝ) * ((R + N.cubeConst) - (R - N.cubeConst))
              * (R + N.cubeConst) ^ (d - 1) := hpow
        _ = (d : ℝ) * (2 * N.cubeConst) * (R + N.cubeConst) ^ (d - 1) := by ring
    refine hshell.trans ?_
    have hBR : R + N.cubeConst ≤ (1 + N.cubeConst) * R := by nlinarith
    calc (d : ℝ) * (2 * N.cubeConst) * (R + N.cubeConst) ^ (d - 1)
        ≤ (d : ℝ) * (2 * N.cubeConst)
            * (((1 + N.cubeConst) * R) ^ (d - 1)) := by
          have h0 : (0 : ℝ) ≤ (d : ℝ) * (2 * N.cubeConst) := by positivity
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hBR _) h0
      _ = (d : ℝ) * (2 * N.cubeConst)
            * ((1 + N.cubeConst) ^ (d - 1) * R ^ (d - 1)) := by rw [mul_pow]
      _ = ((d : ℝ) * (2 * N.cubeConst) * (1 + N.cubeConst) ^ (d - 1))
            * R ^ (d - 1) := by ring

/-- **Power-law Riemann discrepancy.**  For every even directional monomial,
the lattice sum over the arbitrary normalized source ball differs from
`R^(d+2m)` times its unit-ball integral by `O(R^(d+2m-1))`. -/
theorem latticeBall_wmono_sub_scaledIntegral_isBigO
    (N : SourceNormData d) (hd : 0 < d) (u : Fin d → ℝ) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, max 1 N.cubeConst ≤ R →
      |(∑ x ∈ N.ballFinset hd R, wmono u m (toReal x))
          - R ^ (d + 2 * m) * (∫ z in normBall N 1, wmono u m z)|
        ≤ K * R ^ (d + 2 * m - 1) := by
  obtain ⟨c, hc, _hlow, hdisc⟩ := N.latticeBall_wmono_discrepancy hd u m
  obtain ⟨Ks, hKs, hshell⟩ := N.pow_shell_le_explicit hd
  let A : ℝ := (∑ i, ‖u i‖) / c
  have hA : 0 ≤ A := by
    exact div_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _) hc.le
  have hC : 0 ≤ N.cubeConst := N.cubeConst_nonneg
  let K₁ : ℝ := 2 * (m : ℝ) * A * N.cubeConst * A ^ (2 * m - 1) *
    (1 + N.cubeConst) ^ (2 * m - 1 + d)
  let K₂ : ℝ := 2 * A ^ (2 * m) * (1 + N.cubeConst) ^ (2 * m) * Ks
  have hK₁ : 0 ≤ K₁ := by
    dsimp [K₁]
    positivity
  have hK₂ : 0 ≤ K₂ := by
    dsimp [K₂]
    positivity
  refine ⟨K₁ + K₂, add_nonneg hK₁ hK₂, ?_⟩
  intro R hR
  have hR1 : (1 : ℝ) ≤ R := le_trans (le_max_left _ _) hR
  have hRC : N.cubeConst ≤ R := le_trans (le_max_right _ _) hR
  have hRpos : (0 : ℝ) < R := one_pos.trans_le hR1
  have hR0 : 0 ≤ R := hRpos.le
  have hRC0 : 0 ≤ R + N.cubeConst := by linarith
  have hBR : R + N.cubeConst ≤ (1 + N.cubeConst) * R := by nlinarith
  have honeC : 0 ≤ 1 + N.cubeConst := by linarith
  have hcard : ((N.latticeBall R).ncard : ℝ) ≤ (R + N.cubeConst) ^ d :=
    N.ncard_latticeBall_le hd hR0
  have hint := N.setIntegral_wmono_normBall hRpos u m
  rw [← hint]
  refine (hdisc R hR).trans ?_
  change (2 * (m : ℝ) * A * (A * (R + N.cubeConst)) ^ (2 * m - 1)) *
      N.cubeConst * ((N.latticeBall R).ncard : ℝ) +
    2 * (A * (R + N.cubeConst)) ^ (2 * m) *
      ((R + N.cubeConst) ^ d - (R - N.cubeConst) ^ d) ≤ _
  have hcell : (2 * (m : ℝ) * A * (A * (R + N.cubeConst)) ^ (2 * m - 1)) *
      N.cubeConst * ((N.latticeBall R).ncard : ℝ) ≤ K₁ * R ^ (d + 2 * m - 1) := by
    by_cases hm : m = 0
    · subst m
      simp [K₁]
    · have hn : 0 < 2 * m := Nat.mul_pos (by norm_num) (Nat.pos_of_ne_zero hm)
      have hstep : (2 * (m : ℝ) * A * (A * (R + N.cubeConst)) ^ (2 * m - 1)) *
          N.cubeConst * ((N.latticeBall R).ncard : ℝ) ≤
          (2 * (m : ℝ) * A * (A * ((1 + N.cubeConst) * R)) ^ (2 * m - 1)) *
            N.cubeConst * (((1 + N.cubeConst) * R) ^ d) := by
        have hcard' : ((N.latticeBall R).ncard : ℝ) ≤
            (((1 + N.cubeConst) * R) ^ d) := hcard.trans
          (pow_le_pow_left₀ hRC0 hBR d)
        have hpow : (A * (R + N.cubeConst)) ^ (2 * m - 1) ≤
            (A * ((1 + N.cubeConst) * R)) ^ (2 * m - 1) := by
          apply pow_le_pow_left₀ (mul_nonneg hA hRC0)
          exact mul_le_mul_of_nonneg_left hBR hA
        have hcoef : 0 ≤ 2 * (m : ℝ) * A * N.cubeConst := by positivity
        calc
          (2 * (m : ℝ) * A * (A * (R + N.cubeConst)) ^ (2 * m - 1)) *
              N.cubeConst * ((N.latticeBall R).ncard : ℝ)
              = (2 * (m : ℝ) * A * N.cubeConst) *
                ((A * (R + N.cubeConst)) ^ (2 * m - 1)) *
                ((N.latticeBall R).ncard : ℝ) := by ring
          _ ≤ (2 * (m : ℝ) * A * N.cubeConst) *
                (A * ((1 + N.cubeConst) * R)) ^ (2 * m - 1) *
                (((1 + N.cubeConst) * R) ^ d) := by
              have hp0 : 0 ≤ (A * (R + N.cubeConst)) ^ (2 * m - 1) :=
                pow_nonneg (mul_nonneg hA hRC0) _
              have hn0 : 0 ≤ ((N.latticeBall R).ncard : ℝ) := by positivity
              exact mul_le_mul (mul_le_mul_of_nonneg_left hpow hcoef) hcard' hn0
                (mul_nonneg hcoef (pow_nonneg (mul_nonneg hA (mul_nonneg honeC hR0)) _))
          _ = (2 * (m : ℝ) * A * (A * ((1 + N.cubeConst) * R)) ^ (2 * m - 1)) *
                N.cubeConst * (((1 + N.cubeConst) * R) ^ d) := by ring
      refine hstep.trans (le_of_eq ?_)
      calc
        _ = (2 * (m : ℝ) * A * N.cubeConst * A ^ (2 * m - 1) *
              (1 + N.cubeConst) ^ (2 * m - 1) * (1 + N.cubeConst) ^ d) *
            (R ^ (2 * m - 1) * R ^ d) := by
              simp only [mul_pow]
              ring
        _ = K₁ * (R ^ (2 * m - 1) * R ^ d) := by
              dsimp [K₁]
              rw [pow_add]
              ring
        _ = K₁ * R ^ (2 * m - 1 + d) := by rw [pow_add]
        _ = K₁ * R ^ (d + 2 * m - 1) := by
              have he : 2 * m - 1 + d = d + 2 * m - 1 := by omega
              rw [he]
  have hspace : 2 * (A * (R + N.cubeConst)) ^ (2 * m) *
      ((R + N.cubeConst) ^ d - (R - N.cubeConst) ^ d) ≤ K₂ * R ^ (d + 2 * m - 1) := by
    have hstep : 2 * (A * (R + N.cubeConst)) ^ (2 * m) *
        ((R + N.cubeConst) ^ d - (R - N.cubeConst) ^ d) ≤
        2 * (A * ((1 + N.cubeConst) * R)) ^ (2 * m) * (Ks * R ^ (d - 1)) := by
      have hpow : (A * (R + N.cubeConst)) ^ (2 * m) ≤
          (A * ((1 + N.cubeConst) * R)) ^ (2 * m) := by
        apply pow_le_pow_left₀ (mul_nonneg hA hRC0)
        exact mul_le_mul_of_nonneg_left hBR hA
      have hs := hshell R hR
      have hspos : 0 ≤ (A * (R + N.cubeConst)) ^ (2 * m) :=
        pow_nonneg (mul_nonneg hA hRC0) _
      have hs0 : 0 ≤ (R + N.cubeConst) ^ d - (R - N.cubeConst) ^ d := by
        apply sub_nonneg.mpr
        exact pow_le_pow_left₀ (by linarith) (by linarith) d
      have hKsR : 0 ≤ Ks * R ^ (d - 1) := mul_nonneg hKs (pow_nonneg hR0 _)
      calc
        2 * (A * (R + N.cubeConst)) ^ (2 * m) *
            ((R + N.cubeConst) ^ d - (R - N.cubeConst) ^ d)
            ≤ 2 * (A * ((1 + N.cubeConst) * R)) ^ (2 * m) *
              ((R + N.cubeConst) ^ d - (R - N.cubeConst) ^ d) := by
                apply mul_le_mul_of_nonneg_right _ hs0
                exact mul_le_mul_of_nonneg_left hpow (by norm_num)
        _ ≤ 2 * (A * ((1 + N.cubeConst) * R)) ^ (2 * m) * (Ks * R ^ (d - 1)) := by
              exact mul_le_mul_of_nonneg_left hs (by positivity)
    refine hstep.trans (le_of_eq ?_)
    calc
      _ = (2 * A ^ (2 * m) * (1 + N.cubeConst) ^ (2 * m) * Ks) *
          (R ^ (2 * m) * R ^ (d - 1)) := by
            simp only [mul_pow]
            ring
      _ = K₂ * (R ^ (2 * m) * R ^ (d - 1)) := by
            rfl
      _ = K₂ * R ^ (2 * m + (d - 1)) := by rw [pow_add]
      _ = K₂ * R ^ (d + 2 * m - 1) := by
            have he : 2 * m + (d - 1) = d + 2 * m - 1 := by omega
            rw [he]
  calc
    _ ≤ K₁ * R ^ (d + 2 * m - 1) + K₂ * R ^ (d + 2 * m - 1) :=
      add_le_add hcell hspace
    _ = (K₁ + K₂) * R ^ (d + 2 * m - 1) := by ring

/-- The same power-law discrepancy in Mathlib's `IsBigO` interface. -/
theorem latticeBall_wmono_sub_scaledIntegral_isBigO_atTop
    (N : SourceNormData d) (hd : 0 < d) (u : Fin d → ℝ) (m : ℕ) :
    (fun R : ℝ => (∑ x ∈ N.ballFinset hd R, wmono u m (toReal x))
        - R ^ (d + 2 * m) * (∫ z in normBall N 1, wmono u m z))
      =O[atTop] (fun R : ℝ => R ^ (d + 2 * m - 1)) := by
  obtain ⟨K, _hK, hbound⟩ := N.latticeBall_wmono_sub_scaledIntegral_isBigO hd u m
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [eventually_ge_atTop (max 1 N.cubeConst)] with R hR
  have hR1 : (1 : ℝ) ≤ R := (le_max_left _ _).trans hR
  have hR0 : (0 : ℝ) ≤ R := zero_le_one.trans hR1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hR0 _)]
  exact hbound R hR

/-- **Scaled source-ball directional sums.**  Dividing by `R^(d+2m)` makes
every lattice-ball directional sum converge to its unit-ball integral.  This
statement is deliberately valid even when that integral is zero. -/
theorem tendsto_latticeBall_wmono_div_pow
    (N : SourceNormData d) (hd : 0 < d) (u : Fin d → ℝ) (m : ℕ) :
    Tendsto (fun R : ℝ => (∑ x ∈ N.ballFinset hd R, wmono u m (toReal x)) /
      R ^ (d + 2 * m)) atTop (𝓝 (∫ z in normBall N 1, wmono u m z)) := by
  let S : ℝ → ℝ := fun R => ∑ x ∈ N.ballFinset hd R, wmono u m (toReal x)
  let I : ℝ := ∫ z in normBall N 1, wmono u m z
  let q : ℕ := d + 2 * m
  have hq : 1 ≤ q := by dsimp [q]; omega
  obtain ⟨K, hK, hbound⟩ := N.latticeBall_wmono_sub_scaledIntegral_isBigO hd u m
  have hM : Tendsto (fun R : ℝ => K * (1 / R)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul K
    simpa [one_div] using h
  have hrel : Tendsto (fun R : ℝ => (S R - R ^ q * I) / R ^ q) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hM
    filter_upwards [eventually_ge_atTop (max 1 N.cubeConst)] with R hR
    have hR1 : (1 : ℝ) ≤ R := (le_max_left _ _).trans hR
    have hRpos : (0 : ℝ) < R := one_pos.trans_le hR1
    have hpq : 0 < R ^ q := pow_pos hRpos q
    have hsplit : R ^ (q - 1) / R ^ q = 1 / R := by
      rw [div_eq_div_iff (by positivity) hRpos.ne', ← pow_succ,
        Nat.sub_add_cancel hq]
      ring
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpq]
    change |S R - R ^ q * I| / R ^ q ≤ K * (1 / R)
    calc
      |S R - R ^ q * I| / R ^ q ≤ (K * R ^ (q - 1)) / R ^ q := by
        apply div_le_div_of_nonneg_right _ hpq.le
        exact hbound R hR
      _ = K * (1 / R) := by rw [mul_div_assoc, hsplit]
  rw [← tendsto_sub_nhds_zero_iff]
  apply tendsto_congr' _ |>.mpr hrel
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hRpos : (0 : ℝ) < R := one_pos.trans_le hR
  have hpq : R ^ q ≠ 0 := (pow_pos hRpos q).ne'
  change S R / R ^ q - I = (S R - R ^ q * I) / R ^ q
  field_simp

/-- If the unit-ball integral is nonzero, the lattice sum is asymptotically
equivalent to `R^(d+2m)` times that integral. -/
theorem latticeBall_wmono_isEquivalent
    (N : SourceNormData d) (hd : 0 < d) (u : Fin d → ℝ) (m : ℕ)
    (hI : (∫ z in normBall N 1, wmono u m z) ≠ 0) :
    (fun R : ℝ => ∑ x ∈ N.ballFinset hd R, wmono u m (toReal x)) ~[atTop]
      (fun R : ℝ => R ^ (d + 2 * m) * (∫ z in normBall N 1, wmono u m z)) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  change Tendsto (fun R : ℝ => (∑ x ∈ N.ballFinset hd R, wmono u m (toReal x)) /
    (R ^ (d + 2 * m) * (∫ z in normBall N 1, wmono u m z))) atTop (𝓝 1)
  have h := (N.tendsto_latticeBall_wmono_div_pow hd u m).div_const
    (∫ z in normBall N 1, wmono u m z)
  rw [div_self hI] at h
  simpa only [Pi.div_apply, div_div] using h

end LongRangePercolation.LatticeBallRiemann.SourceNormData

namespace PercLib.CriticalLRP.Orchestration.SourceNormData

open LongRangePercolation.LatticeBallRiemann

variable {d : ℕ}

/-- The ordinary source norm is exactly the norm data used by the unit-cell
Riemann argument.  This is a repackaging of the same `ρ`, not a replacement
norm or a normalization step. -/
noncomputable def toLatticeBallRiemann (S : SourceNormData d) :
    LongRangePercolation.LatticeBallRiemann.SourceNormData d where
  rho := S.ρ
  nonneg := by
    intro x
    by_cases hx : x = 0
    · subst x
      rw [S.ρ_zero]
    · exact (S.ρ_pos x hx).le
  eq_zero := by
    intro x
    constructor
    · intro hx
      by_contra hne
      have hpos := S.ρ_pos x hne
      linarith
    · rintro rfl
      exact S.ρ_zero
  smul := S.ρ_smul
  add_le := S.ρ_add_le
  unitBall_volume := S.unitBall_volume

@[simp] theorem toLatticeBallRiemann_rho (S : SourceNormData d) :
    S.toLatticeBallRiemann.rho = S.ρ := rfl

end PercLib.CriticalLRP.Orchestration.SourceNormData

namespace PercLib.CriticalLRP.I518.SourceModelData

open MeasureTheory Filter
open scoped Asymptotics Topology
open LongRangePercolation.LatticeBallRiemann
open LongRangePercolation.LatticeBallRiemann.SourceNormData
open PercLib.CriticalLRP.Orchestration

/-- The finite Riemann-sum window is the actual source-model ball. -/
@[simp] theorem mem_riemannBallFinset_iff_mem_ball (M : SourceModelData)
    (hd : 0 < M.d) (r : ℝ) (x : M.V) :
    x ∈ M.S.toLatticeBallRiemann.ballFinset hd r ↔ x ∈ M.ball r := by
  rw [LongRangePercolation.LatticeBallRiemann.SourceNormData.mem_ballFinset]
  rfl

/-- The `I518.sourceBallPow` integral is definitionally the unit-ball integral
used in the generic Riemann theorem. -/
theorem sourceBallPow_eq_unitBallIntegral (M : SourceModelData)
    (u : Fin M.d → ℝ) (m : ℕ) :
    sourceBallPow M u m =
      ∫ z in M.S.toLatticeBallRiemann.normBall 1, wmono u m z := rfl

/-- **Actual normalized-source consumer of the lattice Riemann limit.**  No
percolative or moment-finiteness assumption is needed. -/
theorem tendsto_sourceLatticeBallPow_div_pow (M : SourceModelData)
    (u : Fin M.d → ℝ) (m : ℕ) :
    Tendsto (fun r : ℝ =>
      (∑ x ∈ M.S.toLatticeBallRiemann.ballFinset (by have hd := M.hd; omega) r,
          wmono u m (toReal x)) / r ^ (M.d + 2 * m)) atTop
      (𝓝 (sourceBallPow M u m)) := by
  have hd : 0 < M.d := by have hd1 := M.hd; omega
  have h := M.S.toLatticeBallRiemann.tendsto_latticeBall_wmono_div_pow hd u m
  rw [sourceBallPow_eq_unitBallIntegral]
  exact h

/-- The literal ratio-one asymptotic used when replacing the directional
lattice-ball sum by its scaled unit-ball integral. -/
theorem tendsto_sourceLatticeBallPow_ratio_one (M : SourceModelData)
    {u : Fin M.d → ℝ} (hu : u ≠ 0) (m : ℕ) :
    Tendsto (fun r : ℝ =>
      (∑ x ∈ M.S.toLatticeBallRiemann.ballFinset (by have hd := M.hd; omega) r,
          wmono u m (toReal x)) /
        (r ^ (M.d + 2 * m) * sourceBallPow M u m)) atTop (𝓝 1) := by
  have h := (tendsto_sourceLatticeBallPow_div_pow M u m).div_const
    (sourceBallPow M u m)
  rw [div_self (sourceBallPow_pos M hu m).ne'] at h
  simpa only [div_div] using h

/-- **Actual normalized-source asymptotic equivalence.**  For a nonzero
direction, the lattice sum over `B_r` is equivalent to
`r^(d+2m) ∫_B ⟨y,u⟩^(2m) dy`, exactly the replacement used in I.5.18/I.5.29. -/
theorem sourceLatticeBallPow_isEquivalent (M : SourceModelData)
    {u : Fin M.d → ℝ} (hu : u ≠ 0) (m : ℕ) :
    (fun r : ℝ => ∑ x ∈ M.S.toLatticeBallRiemann.ballFinset (by have hd := M.hd; omega) r,
        wmono u m (toReal x)) ~[atTop]
      (fun r : ℝ => r ^ (M.d + 2 * m) * sourceBallPow M u m) := by
  have hd : 0 < M.d := by have hd1 := M.hd; omega
  have hI : (∫ z in M.S.toLatticeBallRiemann.normBall 1, wmono u m z) ≠ 0 := by
    rw [← sourceBallPow_eq_unitBallIntegral]
    exact (sourceBallPow_pos M hu m).ne'
  have h := M.S.toLatticeBallRiemann.latticeBall_wmono_isEquivalent hd u m hI
  rw [sourceBallPow_eq_unitBallIntegral]
  exact h

end PercLib.CriticalLRP.I518.SourceModelData

end
