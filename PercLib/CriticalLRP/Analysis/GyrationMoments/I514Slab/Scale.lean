module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I514Slab.Main

/-! # Source-scale form of the angled-slab count -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I514

open PercLib.CriticalLRP Orchestration M2

/-- The explicit angled-slab count with the integer boundary term retained.
The constants and nonzero coordinate are chosen once for the model and direction;
they do not depend on the annulus or on `ε`. -/
lemma ncard_angledSlab_le_source_scale (M : SourceModelData)
    {u : Fin M.d → ℝ} (hu : u ≠ 0) :
    ∃ (j : Fin M.d) (K₁ K₂ : ℝ), u j ≠ 0 ∧ 0 < K₁ ∧ 0 < K₂ ∧
      ∀ (s R ε : ℝ), 1 ≤ R → 0 < ε →
        ((angledSlab M s R ε u).ncard : ℝ) ≤
          K₁ * ε * R ^ M.d + K₂ * R ^ (M.d - 1) := by
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  let v : Fin M.d → ℝ := if 0 < u j then u else -u
  have hvj : 0 < v j := by
    dsimp [v]
    split_ifs with h
    · exact h
    · simpa using neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hj)
  have hvslab (s R ε : ℝ) : angledSlab M s R ε v = angledSlab M s R ε u := by
    dsimp [v]
    split_ifs
    · rfl
    · exact angledSlab_neg M s R ε u
  have hvne : v j ≠ 0 := ne_of_gt hvj
  let c : ℝ := CriticalLRPConv.srcLowerUnit M.S
  have hc : 0 < c := CriticalLRPConv.srcLowerUnit_pos M.S M.hd
  let a : ℝ := v j
  have ha : 0 < a := hvj
  let B : ℝ := 2 / c + 3
  have hB : 0 < B := by positivity
  refine ⟨j, (2 / a) * B ^ (M.d - 1), B ^ (M.d - 1), hj, by positivity,
    pow_pos hB _, ?_⟩
  intro s R ε hR hε
  rw [← hvslab]
  let N : ℤ := ⌈R / c⌉
  have hN0 : 0 ≤ N := Int.ceil_nonneg (div_nonneg (zero_lt_one.trans_le hR).le hc.le)
  obtain ⟨-, hbox⟩ : _ ∧ ∀ x ∈ M.ball R, ∀ i, -N ≤ x i ∧ x i ≤ N := by
    simpa [N, c] using coordinateBox_sourceBall M (zero_lt_one.trans_le hR)
  have hNlt : (N : ℝ) < R / c + 1 := by
    dsimp [N]
    exact Int.ceil_lt_add_one (R / c)
  have hbase_nonneg : 0 ≤ (((2 * N + 1).toNat : ℕ) : ℝ) := Nat.cast_nonneg _
  have hbase : (((2 * N + 1).toNat : ℕ) : ℝ) ≤ B * R := by
    have heq : (((2 * N + 1).toNat : ℕ) : ℝ) = ((2 * N + 1 : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ 2 * N + 1)
    rw [heq, Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_ofNat]
    have hR0 : 0 < R := zero_lt_one.trans_le hR
    have hceil : 0 ≤ R / c := div_nonneg hR0.le hc.le
    dsimp [B]
    field_simp [hc.ne'] at hNlt ⊢
    nlinarith
  have hpow : (((2 * N + 1).toNat : ℕ) : ℝ) ^ (M.d - 1) ≤
      B ^ (M.d - 1) * R ^ (M.d - 1) := by
    have h := pow_le_pow_left₀ hbase_nonneg hbase (M.d - 1)
    rwa [mul_pow] at h
  have hfirst :
      (((2 * N + 1).toNat : ℕ) : ℝ) ^ (M.d - 1) * (2 * ε * R / a) ≤
        (2 / a) * (B ^ (M.d - 1) * R ^ (M.d - 1)) * ε * R := by
    have hfac_nonneg : 0 ≤ 2 * ε * R / a := by positivity
    have hmul := mul_le_mul_of_nonneg_right hpow hfac_nonneg
    apply hmul.trans
    have hdiv : 2 * ε * R / a = (2 / a) * ε * R := by ring
    rw [hdiv]
    ring_nf
    rfl
  have hsplit : (((2 * N + 1).toNat : ℕ) : ℝ) ^ (M.d - 1) *
      (2 * ε * R / a + 1) =
      (((2 * N + 1).toNat : ℕ) : ℝ) ^ (M.d - 1) * (2 * ε * R / a) +
        (((2 * N + 1).toNat : ℕ) : ℝ) ^ (M.d - 1) := by ring
  have hcard : ((angledSlab M s R ε v).ncard : ℝ) ≤
      (((2 * N + 1).toNat : ℕ) : ℝ) ^ (M.d - 1) * (2 * ε * R / a + 1) := by
    simpa [N, a] using ncard_angledSlab_le_of_pos_coordinate M s R ε
      (zero_lt_one.trans_le hR) hε v j hvj N hN0 hbox
  rw [hsplit] at hcard
  have hRd : R ^ (M.d - 1) * R = R ^ M.d := by
    have hd : 1 ≤ M.d := M.hd
    calc
      R ^ (M.d - 1) * R = R ^ (M.d - 1 + 1) := (pow_succ R (M.d - 1)).symm
      _ = R ^ M.d := by rw [Nat.sub_add_cancel hd]
  calc
    ((angledSlab M s R ε v).ncard : ℝ) ≤
        (((2 * N + 1).toNat : ℕ) : ℝ) ^ (M.d - 1) * (2 * ε * R / a) +
          (((2 * N + 1).toNat : ℕ) : ℝ) ^ (M.d - 1) := hcard
    _ ≤ (2 / a) * (B ^ (M.d - 1) * R ^ (M.d - 1)) * ε * R +
          B ^ (M.d - 1) * R ^ (M.d - 1) := add_le_add hfirst hpow
    _ = (2 / a) * B ^ (M.d - 1) * ε * R ^ M.d +
          B ^ (M.d - 1) * R ^ (M.d - 1) := by
      rw [← hRd]
      ring

end PercLib.CriticalLRP.I514
