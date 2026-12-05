module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.I512.NearSharp

/-! # Radius arithmetic for the repaired dimension-seven argument -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

@[expose] public section

namespace PercLib.CriticalLRP.Orchestration.I512

/-- With `1 ≤ T < A`, the radius `R = A^(2/3) T^(1/3) / 4` is small
compared with `A`, while balancing the frozen near term and the far term at
order `T`. -/
theorem large_radius_spec {A T : ℝ} (hT : 1 ≤ T) (hAT : T < A) :
    let R : ℝ := (1 / 4 : ℝ) * A ^ (2 / 3 : ℝ) * T ^ (1 / 3 : ℝ)
    0 < R ∧ 1 / 4 ≤ R ∧ R ≤ A / 4 ∧ 1 ≤ A / R ∧
      A ^ (-3 : ℝ) * (1 + R) ^ (4 : ℝ) ≤ 625 * T ∧
      (1 + A / R) ^ 2 * R ^ (-1 : ℝ) ≤ 256 * T ^ (-1 : ℝ) := by
  have hT0 : 0 < T := by linarith
  have hA : 1 < A := by linarith
  have hA0 : 0 < A := by linarith
  let R : ℝ := (1 / 4 : ℝ) * A ^ (2 / 3 : ℝ) * T ^ (1 / 3 : ℝ)
  have hR : 0 < R := by dsimp [R]; positivity
  have hRpow (e : ℝ) : R ^ e =
      (1 / 4 : ℝ) ^ e * A ^ ((2 / 3 : ℝ) * e) * T ^ ((1 / 3 : ℝ) * e) := by
    dsimp [R]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hA0.le, ← Real.rpow_mul hT0.le]
  have hA23 : 1 ≤ A ^ (2 / 3 : ℝ) := Real.one_le_rpow hA.le (by norm_num)
  have hT13 : 1 ≤ T ^ (1 / 3 : ℝ) := Real.one_le_rpow hT (by norm_num)
  have hRquarter : 1 / 4 ≤ R := by
    have hp : 1 ≤ A ^ (2 / 3 : ℝ) * T ^ (1 / 3 : ℝ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hA23) (sub_nonneg.mpr hT13)]
    dsimp [R]
    nlinarith
  have hT13A13 : T ^ (1 / 3 : ℝ) ≤ A ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow hT0.le hAT.le (by norm_num)
  have hprod : A ^ (2 / 3 : ℝ) * T ^ (1 / 3 : ℝ) ≤ A := by
    calc
      A ^ (2 / 3 : ℝ) * T ^ (1 / 3 : ℝ) ≤
          A ^ (2 / 3 : ℝ) * A ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hT13A13 (Real.rpow_nonneg hA0.le _)
      _ = A := by
        rw [← Real.rpow_add hA0]
        norm_num
  have hRA : R ≤ A / 4 := by
    dsimp [R]
    nlinarith
  have hq : 1 ≤ A / R := by
    apply (le_div_iff₀ hR).2
    nlinarith
  have hRpow4 : R ^ (4 : ℝ) =
      (1 / 4 : ℝ) ^ (4 : ℝ) * A ^ (8 / 3 : ℝ) * T ^ (4 / 3 : ℝ) := by
    rw [hRpow]
    norm_num
  have hAneg3R4 : A ^ (-3 : ℝ) * R ^ (4 : ℝ) ≤
      A ^ (-1 / 3 : ℝ) * T ^ (4 / 3 : ℝ) := by
    rw [hRpow4]
    have hfour : (1 / 4 : ℝ) ^ (4 : ℝ) = 1 / 256 := by
      norm_num [Real.rpow_natCast]
    rw [hfour]
    have hAexp : A ^ (-3 : ℝ) * A ^ (8 / 3 : ℝ) = A ^ (-1 / 3 : ℝ) := by
      rw [← Real.rpow_add hA0]
      congr 1
      ring
    have hfactor : 0 ≤ (1 / 256 : ℝ) * T ^ (4 / 3 : ℝ) := by positivity
    calc
      A ^ (-3 : ℝ) * ((1 / 256 : ℝ) * A ^ (8 / 3 : ℝ) * T ^ (4 / 3 : ℝ)) =
          (1 / 256 : ℝ) * (A ^ (-1 / 3 : ℝ) * T ^ (4 / 3 : ℝ)) := by
        rw [← hAexp]
        ring
      _ ≤ 1 * (A ^ (-1 / 3 : ℝ) * T ^ (4 / 3 : ℝ)) := by
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = A ^ (-1 / 3 : ℝ) * T ^ (4 / 3 : ℝ) := one_mul _
  have hATpow : A ^ (-1 / 3 : ℝ) * T ^ (4 / 3 : ℝ) ≤ T := by
    have hneg : A ^ (-1 / 3 : ℝ) ≤ T ^ (-1 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hT0 hAT.le (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right hneg (Real.rpow_nonneg hT0.le (4 / 3 : ℝ))
    have hsum : T ^ (-1 / 3 : ℝ) * T ^ (4 / 3 : ℝ) = T := by
      rw [← Real.rpow_add hT0]
      norm_num
    exact hmul.trans_eq hsum
  have hnear : A ^ (-3 : ℝ) * (1 + R) ^ (4 : ℝ) ≤ 625 * T := by
    have h1R : 1 + R ≤ 5 * R := by linarith
    have hp := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ 1 + R) h1R
      (by norm_num : (0 : ℝ) ≤ 4)
    have hmul := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hA0.le (-3 : ℝ))
    calc
      A ^ (-3 : ℝ) * (1 + R) ^ (4 : ℝ) ≤
          A ^ (-3 : ℝ) * (5 * R) ^ (4 : ℝ) := hmul
      _ = 625 * (A ^ (-3 : ℝ) * R ^ (4 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hR.le]
        have h5 : (5 : ℝ) ^ (4 : ℝ) = 625 := by norm_num [Real.rpow_natCast]
        rw [h5]
        ring
      _ ≤ 625 * (A ^ (-1 / 3 : ℝ) * T ^ (4 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hAneg3R4 (by norm_num)
      _ ≤ 625 * T := mul_le_mul_of_nonneg_left hATpow (by norm_num)
  have hqR : A / R * R = A := div_mul_cancel₀ A hR.ne'
  have hsq : (1 + A / R) ^ 2 ≤ 4 * (A / R) ^ 2 := by
    have hq0 : 0 ≤ A / R := by positivity
    nlinarith [sq_nonneg (A / R - 1)]
  have hRneg1 : R ^ (-1 : ℝ) = 1 / R := by
    simpa only [one_div] using Real.rpow_neg_one R
  have hRneg3 : R ^ (-3 : ℝ) = 64 * A ^ (-2 : ℝ) * T ^ (-1 : ℝ) := by
    rw [hRpow (-3)]
    have hfactor : (1 / 4 : ℝ) ^ (-3 : ℝ) = 64 := by
      norm_num [Real.rpow_neg, Real.rpow_natCast]
    rw [hfactor]
    congr 2 <;> ring
  have hfarid : (A / R) ^ 2 * R ^ (-1 : ℝ) = 64 * T ^ (-1 : ℝ) := by
    rw [hRneg1]
    have hRrpow3 : R ^ (-3 : ℝ) = (1 / R) * (1 / R) * (1 / R) := by
      norm_num [Real.rpow_neg, Real.rpow_natCast]
      field_simp
    have hid : (A / R) ^ 2 * (1 / R) = A ^ 2 * R ^ (-3 : ℝ) := by
      rw [hRrpow3]
      field_simp
    rw [hid, hRneg3]
    have hAneg2 : A ^ (-2 : ℝ) = 1 / A ^ 2 := by
      norm_num [Real.rpow_neg, Real.rpow_natCast]
    rw [hAneg2]
    field_simp
  have hfar : (1 + A / R) ^ 2 * R ^ (-1 : ℝ) ≤ 256 * T ^ (-1 : ℝ) := by
    have hnonneg : 0 ≤ R ^ (-1 : ℝ) := Real.rpow_nonneg hR.le _
    calc
      (1 + A / R) ^ 2 * R ^ (-1 : ℝ) ≤
          (4 * (A / R) ^ 2) * R ^ (-1 : ℝ) :=
        mul_le_mul_of_nonneg_right hsq hnonneg
      _ = 4 * ((A / R) ^ 2 * R ^ (-1 : ℝ)) := by ring
      _ = 4 * (64 * T ^ (-1 : ℝ)) := by rw [hfarid]
      _ = 256 * T ^ (-1 : ℝ) := by ring
  exact ⟨hR, hRquarter, hRA, hq, hnear, hfar⟩

#print axioms large_radius_spec

end PercLib.CriticalLRP.Orchestration.I512
