module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I514Slab.Comparison

/-! # Annular `λ⁻¹ R ≤ ρ ≤ R` scaling of the static slab bounds -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I514

open PercLib.CriticalLRP Orchestration M2

private lemma annular_power_main {d : ℕ} {R L : ℝ} (hR : 0 < R) (hL : 0 < L) :
    R ^ d * (R / L) ^ (-(d : ℝ) + 2) = L ^ ((d : ℝ) - 2) * R ^ (2 : ℕ) := by
  let e : ℝ := (d : ℝ) - 2
  have he : -(d : ℝ) + 2 = -e := by dsimp [e]; ring
  rw [he, Real.div_rpow hR.le hL.le, Real.rpow_neg hL.le,
    div_eq_mul_inv, inv_inv]
  rw [← Real.rpow_natCast, show (d : ℝ) = e + 2 by dsimp [e]; ring,
    Real.rpow_add hR]
  rw [show e + 2 - 2 = e by ring]
  have hcancel : R ^ e * R ^ (-e) = 1 := by
    rw [← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero]
  calc
    R ^ e * R ^ (2 : ℝ) * (R ^ (-e) * L ^ e) =
        (R ^ e * R ^ (-e)) * (R ^ (2 : ℝ) * L ^ e) := by ring
    _ = L ^ e * R ^ (2 : ℕ) := by rw [hcancel, one_mul, Real.rpow_two]; ring

private lemma annular_power_boundary {d : ℕ} (hd : 1 ≤ d) {R L : ℝ}
    (hR : 0 < R) (hL : 0 < L) :
    R ^ (d - 1) * (R / L) ^ (-(d : ℝ) + 2) = L ^ ((d : ℝ) - 2) * R := by
  let e : ℝ := (d : ℝ) - 2
  have he : -(d : ℝ) + 2 = -e := by dsimp [e]; ring
  rw [he, Real.div_rpow hR.le hL.le, Real.rpow_neg hL.le,
    div_eq_mul_inv, inv_inv]
  have hcombine : R ^ ((d - 1 : ℕ) : ℝ) * R ^ (-e) = R := by
    rw [← Real.rpow_add hR, show ((d - 1 : ℕ) : ℝ) + (-e) = 1 by
      have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      dsimp [e]
      rw [Nat.cast_sub hd]
      ring, Real.rpow_one]
  calc
    R ^ (d - 1) * (R ^ (-e) * L ^ e) =
        (R ^ ((d - 1 : ℕ) : ℝ) * R ^ (-e)) * L ^ e := by
      rw [Real.rpow_natCast]
      ring
    _ = L ^ e * R := by rw [hcombine]; ring

/-- The HD(2) slab bound at an annulus with both source scales explicit. -/
lemma angledSlabMass_case2_scaled (M : SourceModelData) (h2 : M.Case2HD)
    {u : Fin M.d → ℝ} (hu : u ≠ 0) :
    ∃ (j : Fin M.d) (D₁ D₂ : ℝ), u j ≠ 0 ∧ 0 < D₁ ∧ 0 < D₂ ∧
      ∀ (r R L ε : ℝ), 1 ≤ R → 1 ≤ L → 0 < ε →
        angledSlabMass M r (R / L) R ε u ≤ ENNReal.ofReal
          (D₁ * ε * L ^ ((M.d : ℝ) - 2) * R ^ (2 : ℕ) +
            D₂ * L ^ ((M.d : ℝ) - 2) * R) := by
  obtain ⟨j, D₁, D₂, hj, hD₁, hD₂, hmass⟩ := angledSlabMass_case2_le M h2 hu
  refine ⟨j, D₁, D₂, hj, hD₁, hD₂, ?_⟩
  intro r R L ε hR hL hε
  have hs : 0 < R / L := div_pos (zero_lt_one.trans_le hR) (zero_lt_one.trans_le hL)
  have hmass := hmass r (R / L) R ε hs hR hε
  apply hmass.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  have hmain := annular_power_main (d := M.d) (zero_lt_one.trans_le hR)
    (zero_lt_one.trans_le hL)
  have hbdry := annular_power_boundary M.hd (zero_lt_one.trans_le hR)
    (zero_lt_one.trans_le hL)
  calc
    D₁ * ε * R ^ M.d * (R / L) ^ (-(M.d : ℝ) + 2) +
        D₂ * R ^ (M.d - 1) * (R / L) ^ (-(M.d : ℝ) + 2) =
      D₁ * ε * (R ^ M.d * (R / L) ^ (-(M.d : ℝ) + 2)) +
        D₂ * (R ^ (M.d - 1) * (R / L) ^ (-(M.d : ℝ) + 2)) := by ring
    _ = D₁ * ε * (L ^ ((M.d : ℝ) - 2) * R ^ (2 : ℕ)) +
        D₂ * (L ^ ((M.d : ℝ) - 2) * R) := by rw [hmain, hbdry]
    _ = D₁ * ε * L ^ ((M.d : ℝ) - 2) * R ^ (2 : ℕ) +
        D₂ * L ^ ((M.d : ℝ) - 2) * R := by ring

/-- The HD(3) slab bound at an annulus with both source scales explicit.  The
condition `1 < R / L` is retained separately from `R,L ≥ 1` to make the log
profile positive throughout the annulus. -/
lemma angledSlabMass_case3_scaled (M : SourceModelData) (h3 : M.Case3HD)
    {u : Fin M.d → ℝ} (hu : u ≠ 0) :
    ∃ (j : Fin M.d) (D₁ D₂ : ℝ), u j ≠ 0 ∧ 0 < D₁ ∧ 0 < D₂ ∧
      ∀ (r R L ε : ℝ), 1 ≤ R → 1 ≤ L → 1 < R / L → 0 < ε →
        angledSlabMass M r (R / L) R ε u ≤ ENNReal.ofReal
          (D₁ * ε * L ^ ((M.d : ℝ) - 2) * R ^ (2 : ℕ) * (Real.log (R / L))⁻¹ +
            D₂ * L ^ ((M.d : ℝ) - 2) * R * (Real.log (R / L))⁻¹) := by
  obtain ⟨j, D₁, D₂, hj, hD₁, hD₂, hmass⟩ := angledSlabMass_case3_le M h3 hu
  refine ⟨j, D₁, D₂, hj, hD₁, hD₂, ?_⟩
  intro r R L ε hR hL hRL hε
  have hmass := hmass r (R / L) R ε hRL hR hε
  apply hmass.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  have hmain := annular_power_main (d := M.d) (zero_lt_one.trans_le hR)
    (zero_lt_one.trans_le hL)
  have hbdry := annular_power_boundary M.hd (zero_lt_one.trans_le hR)
    (zero_lt_one.trans_le hL)
  calc
    D₁ * ε * R ^ M.d * (Real.log (R / L))⁻¹ * (R / L) ^ (-(M.d : ℝ) + 2) +
        D₂ * R ^ (M.d - 1) * (Real.log (R / L))⁻¹ * (R / L) ^ (-(M.d : ℝ) + 2) =
      D₁ * ε * (R ^ M.d * (R / L) ^ (-(M.d : ℝ) + 2)) * (Real.log (R / L))⁻¹ +
        D₂ * (R ^ (M.d - 1) * (R / L) ^ (-(M.d : ℝ) + 2)) *
          (Real.log (R / L))⁻¹ := by ring
    _ = D₁ * ε * (L ^ ((M.d : ℝ) - 2) * R ^ (2 : ℕ)) * (Real.log (R / L))⁻¹ +
        D₂ * (L ^ ((M.d : ℝ) - 2) * R) * (Real.log (R / L))⁻¹ := by
      rw [hmain, hbdry]
    _ = D₁ * ε * L ^ ((M.d : ℝ) - 2) * R ^ (2 : ℕ) * (Real.log (R / L))⁻¹ +
        D₂ * L ^ ((M.d : ℝ) - 2) * R * (Real.log (R / L))⁻¹ := by ring

end PercLib.CriticalLRP.I514
