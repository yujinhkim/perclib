/-
Integration source: `.ultramath/smx9xhkmx/m5/src/I529M5/Riemann.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Remaining source/maths inputs stay explicit at their conditional scope.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I529.Riemann.Bounds

/-! # Arbitrary signed-degree lattice-ball Riemann replacement for I.5.29 -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

@[expose] public section

open MeasureTheory Set Filter Function
open scoped BigOperators ENNReal NNReal Topology Pointwise Asymptotics

namespace PercLib.CriticalLRP.I529

open LongRangePercolation.LatticeBallRiemann
open LongRangePercolation.LatticeBallRiemann.SourceNormData

variable {d : ℕ}

/-- Exact unit-ball scaling for an arbitrary signed multiset of source linear
forms. The degree is the full third-factor degree, including odd and zero. -/
theorem setIntegral_realMonomialEval_normBall (N : SourceNormData d) {R : ℝ}
    (hR : 0 < R) (m : Multiset (Fin d → ℝ)) :
    (∫ y in normBall N R, realMonomialEval m y) =
      R ^ (d + m.card) * (∫ z in normBall N 1, realMonomialEval m z) := by
  have h1 := Measure.setIntegral_comp_smul_of_pos (μ := volume)
    (f := realMonomialEval m) (s := normBall N 1) hR
  rw [N.normBall_smul hR.le, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at h1
  simp only [realMonomialEval_smul] at h1
  rw [MeasureTheory.integral_const_mul, smul_eq_mul] at h1
  have hfin : R ^ d ≠ 0 := pow_ne_zero _ hR.ne'
  have key : (∫ y in normBall N R, realMonomialEval m y) =
      R ^ d * (R ^ m.card * (∫ z in normBall N 1, realMonomialEval m z)) := by
    have h3 : (∫ y in normBall N R, realMonomialEval m y) =
        R ^ d * ((R ^ d)⁻¹ * (∫ y in normBall N R, realMonomialEval m y)) := by
      rw [← mul_assoc, mul_inv_cancel₀ hfin, one_mul]
    rw [h3, ← h1]
  rw [key, ← mul_assoc, ← pow_add]

/-- The unit-cell plus shell discrepancy for an arbitrary signed bridge
product. Unlike the older `wmono` theorem, this permits different linear
forms, odd degree and the empty product. The explicit local exponent is
`m.card - 1`; the final shell has the source dimension exponent `d - 1`. -/
theorem latticeBall_realMonomialEval_discrepancy (N : SourceNormData d)
    (hd : 0 < d) (m : Multiset (Fin d → ℝ)) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ (∀ y : Fin d → ℝ, c * ‖y‖ ≤ N.rho y) ∧
      (∀ u ∈ m, dirWeight u ≤ C) ∧
      ∀ R : ℝ, max (max 1 N.cubeConst) c ≤ R →
        |(∑ x ∈ N.ballFinset hd R, realMonomialEval m (toReal x)) -
            (∫ y in normBall N R, realMonomialEval m y)| ≤
          ((m.card : ℝ) * C ^ m.card * ((R + N.cubeConst) / c) ^ (m.card - 1) / c) *
              N.cubeConst * ((N.latticeBall R).ncard : ℝ) +
            2 * (C * ((R + N.cubeConst) / c)) ^ m.card *
              ((R + N.cubeConst) ^ d - (R - N.cubeConst) ^ d) := by
  classical
  obtain ⟨c, hc, hlow⟩ := N.exists_lower hd
  let C : ℝ := ∑ u ∈ m.toFinset, (dirWeight u + 1)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact Finset.sum_nonneg fun u _ => add_nonneg (dirWeight_nonneg u) zero_le_one
  have huC : ∀ u ∈ m, dirWeight u ≤ C := by
    intro u hu
    have huF : u ∈ m.toFinset := Multiset.mem_toFinset.mpr hu
    have hle : dirWeight u + 1 ≤ C := by
      dsimp [C]
      exact Finset.single_le_sum (f := fun v : Fin d → ℝ => dirWeight v + 1)
        (fun v _ => add_nonneg (dirWeight_nonneg v) zero_le_one) huF
    linarith
  refine ⟨c, C, hc, hC, hlow, huC, ?_⟩
  intro R hR
  have hR1 : (1 : ℝ) ≤ R := (le_max_left _ _).trans
    ((le_max_left _ _).trans hR)
  have hRC : N.cubeConst ≤ R := (le_max_right _ _).trans
    ((le_max_left _ _).trans hR)
  have hRc : c ≤ R := (le_max_right _ _).trans hR
  have hRpos : 0 < R := one_pos.trans_le hR1
  have hCw : 0 ≤ N.cubeConst := N.cubeConst_nonneg
  have hRC0 : 0 ≤ R + N.cubeConst := by linarith
  let B : ℝ := (R + N.cubeConst) / c
  have hB : 1 ≤ B := by
    dsimp [B]
    exact (le_div_iff₀ hc).2 (by nlinarith)
  have hnorm : ∀ y : Fin d → ℝ, N.rho y ≤ R + N.cubeConst → ‖y‖ ≤ B := by
    intro y hy
    apply (le_div_iff₀ hc).2
    nlinarith [hlow y]
  let L : ℝ := (m.card : ℝ) * C ^ m.card * B ^ (m.card - 1) / c
  let M : ℝ := (C * B) ^ m.card
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hL : 0 ≤ L := by
    dsimp [L]
    positivity
  have hM : 0 ≤ M := by
    dsimp [M]
    positivity
  have hlip : ∀ y z : Fin d → ℝ, N.rho y ≤ R + N.cubeConst →
      N.rho z ≤ R + N.cubeConst →
      |realMonomialEval m y - realMonomialEval m z| ≤ L * N.rho (y - z) := by
    intro y z hy hz
    have key := abs_realMonomialEval_sub_le m C B hC hB huC y z (hnorm y hy) (hnorm z hz)
    have hdiff : ‖y - z‖ ≤ (1 / c) * N.rho (y - z) := by
      have h1 := hlow (y - z)
      have h2 : ‖y - z‖ ≤ N.rho (y - z) / c := (le_div_iff₀ hc).2 (by nlinarith)
      calc
        ‖y - z‖ ≤ N.rho (y - z) / c := h2
        _ = (1 / c) * N.rho (y - z) := by ring
    calc
      |realMonomialEval m y - realMonomialEval m z| ≤
          (m.card : ℝ) * C ^ m.card * B ^ (m.card - 1) * ‖y - z‖ := key
      _ ≤ ((m.card : ℝ) * C ^ m.card * B ^ (m.card - 1)) *
          ((1 / c) * N.rho (y - z)) := by
            exact mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = L * N.rho (y - z) := by
            dsimp [L]
            field_simp
  have hbd : ∀ y : Fin d → ℝ, N.rho y ≤ R + N.cubeConst →
      |realMonomialEval m y| ≤ M := by
    intro y hy
    exact abs_realMonomialEval_le m C B hC hB huC y (hnorm y hy)
  have hint : IntegrableOn (realMonomialEval m) (normBall N (R + N.cubeConst)) := by
    refine IntegrableOn.of_bound (f := realMonomialEval m)
      (s := normBall N (R + N.cubeConst)) ?_
      (continuous_realMonomialEval m).aestronglyMeasurable M ?_
    · rw [N.volume_normBall hRC0]
      exact ENNReal.ofReal_lt_top
    · filter_upwards [ae_restrict_mem (measurableSet_normBall N _)] with y hy
      rw [Real.norm_eq_abs]
      exact hbd y hy
  have hcore := N.abs_sum_sub_setIntegral_le hd hL hM hRC hint hlip hbd
  simpa only [L, M, B] using hcore


/-- Power-law form of the arbitrary signed bridge discrepancy. The threshold
keeps the norm lower bound and the positive-dimensional unit-cell conventions
explicit; no even-degree or nonzero-integral assumption is made. -/
theorem latticeBall_realMonomialEval_sub_scaledIntegral_isBigO
    (N : SourceNormData d) (hd : 0 < d) (m : Multiset (Fin d → ℝ)) :
    ∃ K T : ℝ, 0 ≤ K ∧ ∀ R : ℝ, T ≤ R →
      |(∑ x ∈ N.ballFinset hd R, realMonomialEval m (toReal x)) -
          R ^ (d + m.card) * (∫ z in normBall N 1, realMonomialEval m z)| ≤
        K * R ^ (d + m.card - 1) := by
  obtain ⟨c, C, hc, hC, _hlow, _huC, hdisc⟩ :=
    latticeBall_realMonomialEval_discrepancy N hd m
  obtain ⟨Ks, hKs, hshell⟩ := N.pow_shell_le_explicit hd
  let D : ℝ := (1 + N.cubeConst) / c
  let A : ℝ := (m.card : ℝ) * C ^ m.card / c * N.cubeConst
  let K₁ : ℝ := A * D ^ (m.card - 1) * (1 + N.cubeConst) ^ d
  let K₂ : ℝ := 2 * C ^ m.card * D ^ m.card * Ks
  have hCw : 0 ≤ N.cubeConst := N.cubeConst_nonneg
  have honeC : 0 ≤ 1 + N.cubeConst := by linarith
  have hD : 0 ≤ D := div_nonneg honeC hc.le
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hK₁ : 0 ≤ K₁ := by
    dsimp [K₁]
    positivity
  have hK₂ : 0 ≤ K₂ := by
    dsimp [K₂]
    positivity
  refine ⟨K₁ + K₂, max (max 1 N.cubeConst) c, add_nonneg hK₁ hK₂, ?_⟩
  intro R hR
  have hR1 : (1 : ℝ) ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
  have hRpos : 0 < R := one_pos.trans_le hR1
  have hR0 : 0 ≤ R := hRpos.le
  have hRC : N.cubeConst ≤ R := (le_max_right _ _).trans ((le_max_left _ _).trans hR)
  have hRC0 : 0 ≤ R + N.cubeConst := by linarith
  have hBR : R + N.cubeConst ≤ (1 + N.cubeConst) * R := by nlinarith
  have hBD : (R + N.cubeConst) / c ≤ D * R := by
    calc
      (R + N.cubeConst) / c ≤ ((1 + N.cubeConst) * R) / c :=
        div_le_div_of_nonneg_right hBR hc.le
      _ = D * R := by dsimp [D]; ring
  have hDR : 0 ≤ D * R := mul_nonneg hD hR0
  have hcard : ((N.latticeBall R).ncard : ℝ) ≤ (R + N.cubeConst) ^ d :=
    N.ncard_latticeBall_le hd hR0
  have hint := setIntegral_realMonomialEval_normBall N hRpos m
  rw [← hint]
  refine (hdisc R hR).trans ?_
  have hcell :
      ((m.card : ℝ) * C ^ m.card * ((R + N.cubeConst) / c) ^ (m.card - 1) / c) *
          N.cubeConst * ((N.latticeBall R).ncard : ℝ) ≤
        K₁ * R ^ (d + m.card - 1) := by
    by_cases hm : m.card = 0
    · simp [hm, K₁, A]
    · have hk : 1 ≤ m.card := Nat.one_le_iff_ne_zero.mpr hm
      have hstep :
          ((m.card : ℝ) * C ^ m.card * ((R + N.cubeConst) / c) ^ (m.card - 1) / c) *
              N.cubeConst * ((N.latticeBall R).ncard : ℝ) ≤
            A * (D * R) ^ (m.card - 1) * (((1 + N.cubeConst) * R) ^ d) := by
        have hcard' : ((N.latticeBall R).ncard : ℝ) ≤
            ((1 + N.cubeConst) * R) ^ d := hcard.trans
          (pow_le_pow_left₀ hRC0 hBR d)
        have hpow : ((R + N.cubeConst) / c) ^ (m.card - 1) ≤
            (D * R) ^ (m.card - 1) := by
          exact pow_le_pow_left₀ (div_nonneg hRC0 hc.le) hBD _
        have hcoef : 0 ≤ (m.card : ℝ) * C ^ m.card / c * N.cubeConst := by positivity
        calc
          ((m.card : ℝ) * C ^ m.card * ((R + N.cubeConst) / c) ^ (m.card - 1) / c) *
                N.cubeConst * ((N.latticeBall R).ncard : ℝ) =
              A * ((R + N.cubeConst) / c) ^ (m.card - 1) *
                ((N.latticeBall R).ncard : ℝ) := by dsimp [A]; ring
          _ ≤ A * (D * R) ^ (m.card - 1) * (((1 + N.cubeConst) * R) ^ d) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hpow hA) hcard'
              (by positivity) (mul_nonneg hA (pow_nonneg hDR _))
      refine hstep.trans (le_of_eq ?_)
      calc
        A * (D * R) ^ (m.card - 1) * (((1 + N.cubeConst) * R) ^ d) =
            K₁ * (R ^ (m.card - 1) * R ^ d) := by
              dsimp [K₁]
              simp only [mul_pow]
              ring
        _ = K₁ * R ^ (m.card - 1 + d) := by rw [pow_add]
        _ = K₁ * R ^ (d + m.card - 1) := by
              congr 2
              omega
  have hspace :
      2 * (C * ((R + N.cubeConst) / c)) ^ m.card *
          ((R + N.cubeConst) ^ d - (R - N.cubeConst) ^ d) ≤
        K₂ * R ^ (d + m.card - 1) := by
    have hstep :
        2 * (C * ((R + N.cubeConst) / c)) ^ m.card *
            ((R + N.cubeConst) ^ d - (R - N.cubeConst) ^ d) ≤
          2 * (C * (D * R)) ^ m.card * (Ks * R ^ (d - 1)) := by
      have hpow : (C * ((R + N.cubeConst) / c)) ^ m.card ≤
          (C * (D * R)) ^ m.card := by
        apply pow_le_pow_left₀ (mul_nonneg hC (div_nonneg hRC0 hc.le))
        exact mul_le_mul_of_nonneg_left hBD hC
      have hs := hshell R ((le_max_left _ _).trans hR)
      have hs0 : 0 ≤ (R + N.cubeConst) ^ d - (R - N.cubeConst) ^ d := by
        apply sub_nonneg.mpr
        exact pow_le_pow_left₀ (by linarith) (by linarith) d
      have hKsR : 0 ≤ Ks * R ^ (d - 1) := mul_nonneg hKs (pow_nonneg hR0 _)
      calc
        2 * (C * ((R + N.cubeConst) / c)) ^ m.card *
            ((R + N.cubeConst) ^ d - (R - N.cubeConst) ^ d) ≤
            2 * (C * (D * R)) ^ m.card *
              ((R + N.cubeConst) ^ d - (R - N.cubeConst) ^ d) := by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow (by norm_num)) hs0
        _ ≤ 2 * (C * (D * R)) ^ m.card * (Ks * R ^ (d - 1)) := by
                exact mul_le_mul_of_nonneg_left hs (by positivity)
    refine hstep.trans (le_of_eq ?_)
    calc
      2 * (C * (D * R)) ^ m.card * (Ks * R ^ (d - 1)) =
          K₂ * (R ^ m.card * R ^ (d - 1)) := by
            dsimp [K₂]
            simp only [mul_pow]
            ring
      _ = K₂ * R ^ (m.card + (d - 1)) := by rw [pow_add]
      _ = K₂ * R ^ (d + m.card - 1) := by
            congr 2
            omega
  exact (add_le_add hcell hspace).trans_eq (by ring)

/-- Mathlib `IsBigO` packaging of the same power-law estimate. -/
theorem latticeBall_realMonomialEval_sub_scaledIntegral_isBigO_atTop
    (N : SourceNormData d) (hd : 0 < d) (m : Multiset (Fin d → ℝ)) :
    (fun R : ℝ => (∑ x ∈ N.ballFinset hd R, realMonomialEval m (toReal x)) -
        R ^ (d + m.card) * (∫ z in normBall N 1, realMonomialEval m z))
      =O[atTop] (fun R : ℝ => R ^ (d + m.card - 1)) := by
  obtain ⟨K, T, _hK, hbound⟩ :=
    latticeBall_realMonomialEval_sub_scaledIntegral_isBigO N hd m
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (max 1 N.cubeConst)] with R hR hbase
  have hR1 : (1 : ℝ) ≤ R := (le_max_left _ _).trans hbase
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hR0 _)]
  exact hbound R hR

/-- The normalized arbitrary signed bridge lattice sum tends to its unit-ball
integral, including degree zero and a zero limiting integral. -/
theorem tendsto_latticeBall_realMonomialEval_div_pow
    (N : SourceNormData d) (hd : 0 < d) (m : Multiset (Fin d → ℝ)) :
    Tendsto (fun R : ℝ =>
      (∑ x ∈ N.ballFinset hd R, realMonomialEval m (toReal x)) /
        R ^ (d + m.card)) atTop
      (𝓝 (∫ z in normBall N 1, realMonomialEval m z)) := by
  let S : ℝ → ℝ := fun R => ∑ x ∈ N.ballFinset hd R, realMonomialEval m (toReal x)
  let I : ℝ := ∫ z in normBall N 1, realMonomialEval m z
  let q : ℕ := d + m.card
  have hq : 1 ≤ q := by dsimp [q]; omega
  obtain ⟨K, T, _hK, hbound⟩ :=
    latticeBall_realMonomialEval_sub_scaledIntegral_isBigO N hd m
  have hM : Tendsto (fun R : ℝ => K * (1 / R)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul K
    simpa [one_div] using h
  have hrel : Tendsto (fun R : ℝ => (S R - R ^ q * I) / R ^ q) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hM
    filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (max 1 N.cubeConst)] with R hR hbase
    have hR1 : (1 : ℝ) ≤ R := (le_max_left _ _).trans hbase
    have hRpos : 0 < R := one_pos.trans_le hR1
    have hpq : 0 < R ^ q := pow_pos hRpos q
    have hsplit : R ^ (q - 1) / R ^ q = 1 / R := by
      rw [div_eq_div_iff (by positivity) hRpos.ne', ← pow_succ, Nat.sub_add_cancel hq]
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
  have hRpos : 0 < R := one_pos.trans_le hR
  have hpq : R ^ q ≠ 0 := (pow_pos hRpos q).ne'
  change S R / R ^ q - I = (S R - R ^ q * I) / R ^ q
  field_simp

/-- Ratio-one form when the arbitrary signed unit-ball integral is nonzero. -/
theorem latticeBall_realMonomialEval_isEquivalent
    (N : SourceNormData d) (hd : 0 < d) (m : Multiset (Fin d → ℝ))
    (hI : (∫ z in normBall N 1, realMonomialEval m z) ≠ 0) :
    (fun R : ℝ => ∑ x ∈ N.ballFinset hd R, realMonomialEval m (toReal x)) ~[atTop]
      (fun R : ℝ => R ^ (d + m.card) *
        (∫ z in normBall N 1, realMonomialEval m z)) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  change Tendsto (fun R : ℝ =>
    (∑ x ∈ N.ballFinset hd R, realMonomialEval m (toReal x)) /
      (R ^ (d + m.card) * (∫ z in normBall N 1, realMonomialEval m z))) atTop (𝓝 1)
  have h := (tendsto_latticeBall_realMonomialEval_div_pow N hd m).div_const
    (∫ z in normBall N 1, realMonomialEval m z)
  rw [div_self hI] at h
  simpa only [Pi.div_apply, div_div] using h

end PercLib.CriticalLRP.I529

#print axioms PercLib.CriticalLRP.I529.setIntegral_realMonomialEval_normBall
#print axioms PercLib.CriticalLRP.I529.latticeBall_realMonomialEval_discrepancy
#print axioms PercLib.CriticalLRP.I529.latticeBall_realMonomialEval_sub_scaledIntegral_isBigO
#print axioms PercLib.CriticalLRP.I529.tendsto_latticeBall_realMonomialEval_div_pow
#print axioms PercLib.CriticalLRP.I529.latticeBall_realMonomialEval_isEquivalent
