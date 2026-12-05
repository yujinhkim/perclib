module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57HydroMixed.Window

/-! # Spatial arms for the corrected four-point diagrams -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators Asymptotics

namespace PercLib.CriticalLRP.I57CaseFour

open PercLib.CriticalLRP Orchestration

/-- Every row of the cutoff two-point kernel has total mass `χ`, not only the
row at the origin. -/
theorem tsum_cutTwoPoint_left_eq_cutMoment (M : SourceModelData) (r : ℝ) (a : M.V) :
    (∑' x : M.V, M.cutTwoPointE r a x) = M.cutMoment 1 r := by
  have htrans : ∀ x : M.V, M.cutTwoPointE r a x = M.cutTwoPointE r 0 (x - a) := by
    intro x
    exact twoPointFunction_eq_origin (KernelPower.cutKernel_shift M r)
      (M.cutKernel_nonneg r) M.betaCrit a x
  calc
    (∑' x : M.V, M.cutTwoPointE r a x) = ∑' x : M.V, M.cutTwoPointE r 0 (x - a) :=
      tsum_congr htrans
    _ = ∑' x : M.V, M.cutTwoPointE r 0 x := by
      simpa using (Equiv.tsum_eq (Equiv.subRight a) (fun x : M.V => M.cutTwoPointE r 0 x))
    _ = M.cutMoment 1 r := by
      rw [M.tsum_cutTwoPointE_eq_cutMassAt, M.cutMassAt_zero_eq_cutMoment]

/-- The shifted directional second moment at an arbitrary centre equals the
actual normalized displacement moment. -/
theorem tsum_shifted_spatialWeight_left_eq_displacementMoment
    (M : SourceModelData) (r : ℝ) (u : Fin M.d → ℝ) (a : M.V) :
    (∑' x : M.V, ENNReal.ofReal (M2.dot (toVec (x - a)) u ^ 2) *
      M.cutTwoPointE r a x) = M2.displacementMoment M 1 r u := by
  have htrans : ∀ x : M.V, M.cutTwoPointE r a x = M.cutTwoPointE r 0 (x - a) := by
    intro x
    exact twoPointFunction_eq_origin (KernelPower.cutKernel_shift M r)
      (M.cutKernel_nonneg r) M.betaCrit a x
  calc
    (∑' x : M.V, ENNReal.ofReal (M2.dot (toVec (x - a)) u ^ 2) *
      M.cutTwoPointE r a x) = ∑' x : M.V, ENNReal.ofReal (M2.dot (toVec (x - a)) u ^ 2) *
        M.cutTwoPointE r 0 (x - a) := by
      apply tsum_congr
      intro x
      rw [htrans]
    _ = ∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
        M.cutTwoPointE r 0 x := by
      simpa using (Equiv.tsum_eq (Equiv.subRight a)
        (fun x : M.V => ENNReal.ofReal (M2.dot (toVec x) u ^ 2) * M.cutTwoPointE r 0 x))
    _ = M2.displacementMoment M 1 r u := by
      rw [M2.displacementMoment_eq_tsum]
      norm_num [M2.cutTwoPointE_eq_production]

/-- The unshifted directional mass at a centre is bounded by twice the sum of
its shifted moment and a scalar multiple of the total mass. -/
theorem tsum_spatialWeight_left_le (M : SourceModelData) (r : ℝ)
    (u : Fin M.d → ℝ) (a : M.V) :
    (∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
      M.cutTwoPointE r a x) ≤
      2 * (M2.displacementMoment M 1 r u +
        ENNReal.ofReal (M2.dot (toVec a) u ^ 2) * M.cutMoment 1 r) := by
  have hpoint (x : M.V) : M2.dot (toVec x) u ^ 2 ≤
      2 * (M2.dot (toVec (x - a)) u ^ 2 + M2.dot (toVec a) u ^ 2) := by
    have hadd : M2.dot (toVec x) u =
        M2.dot (toVec (x - a)) u + M2.dot (toVec a) u := by
      unfold M2.dot toVec
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Pi.sub_apply, Int.cast_sub]
      ring
    rw [hadd]
    nlinarith [sq_nonneg (M2.dot (toVec (x - a)) u - M2.dot (toVec a) u)]
  calc
    (∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
      M.cutTwoPointE r a x) ≤ ∑' x : M.V,
        (2 : ℝ≥0∞) * (ENNReal.ofReal (M2.dot (toVec (x - a)) u ^ 2) *
          M.cutTwoPointE r a x +
        ENNReal.ofReal (M2.dot (toVec a) u ^ 2) * M.cutTwoPointE r a x) := by
      apply ENNReal.tsum_le_tsum
      intro x
      have hreal := hpoint x
      have henn : ENNReal.ofReal (M2.dot (toVec x) u ^ 2) ≤
          (2 : ℝ≥0∞) * (ENNReal.ofReal (M2.dot (toVec (x - a)) u ^ 2) +
            ENNReal.ofReal (M2.dot (toVec a) u ^ 2)) := by
        have h := ENNReal.ofReal_le_ofReal hreal
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at h
        norm_num at h
        exact h
      calc
        _ ≤ ((2 : ℝ≥0∞) * (ENNReal.ofReal (M2.dot (toVec (x - a)) u ^ 2) +
          ENNReal.ofReal (M2.dot (toVec a) u ^ 2))) * M.cutTwoPointE r a x :=
          mul_le_mul_of_nonneg_right henn bot_le
        _ = _ := by ring
    _ = 2 * ((∑' x : M.V, ENNReal.ofReal (M2.dot (toVec (x - a)) u ^ 2) *
          M.cutTwoPointE r a x) +
        (∑' x : M.V, ENNReal.ofReal (M2.dot (toVec a) u ^ 2) *
          M.cutTwoPointE r a x)) := by
      rw [ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    _ = _ := by
      rw [tsum_shifted_spatialWeight_left_eq_displacementMoment,
        ENNReal.tsum_mul_left, tsum_cutTwoPoint_left_eq_cutMoment]

/-- Triple Hölder followed by translation. For centres in the ball, every arm
is bounded by four times `max (F_u, ofReal (C r²) χ)`. -/
theorem spatialArm_le_four_mul_max (M : SourceModelData) (r : ℝ)
    (u : Fin M.d → ℝ) {C : ℝ} (_hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2)
    {a b c : M.V} (ha : a ∈ M.ball r) (hb : b ∈ M.ball r) (hc : c ∈ M.ball r) :
    (∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
      M.cutTwoPointE r a x ^ (1 / 2 : ℝ) *
      M.cutTwoPointE r b x ^ (1 / 4 : ℝ) *
      M.cutTwoPointE r c x ^ (1 / 4 : ℝ)) ≤
      4 * max (M2.displacementMoment M 1 r u)
        (ENNReal.ofReal (C * r ^ 2) * M.cutMoment 1 r) := by
  let D : ℝ≥0∞ := max (M2.displacementMoment M 1 r u)
    (ENNReal.ofReal (C * r ^ 2) * M.cutMoment 1 r)
  have hscalar (a : M.V) (ha : a ∈ M.ball r) :
      ENNReal.ofReal (M2.dot (toVec a) u ^ 2) * M.cutMoment 1 r ≤
        ENNReal.ofReal (C * r ^ 2) * M.cutMoment 1 r := by
    apply mul_le_mul_of_nonneg_right _ bot_le
    apply ENNReal.ofReal_le_ofReal
    have ha2 : M.S.ρ (toVec a) ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ (CriticalLRPConv.src_nonneg M.S _) ha 2
    exact (hCle (toVec a)).trans (mul_le_mul_of_nonneg_left ha2 _hC)
  have hmass (a : M.V) (ha : a ∈ M.ball r) :
      (∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
        M.cutTwoPointE r a x) ≤ 4 * D := by
    calc
      _ ≤ 2 * (M2.displacementMoment M 1 r u +
          ENNReal.ofReal (M2.dot (toVec a) u ^ 2) * M.cutMoment 1 r) :=
        tsum_spatialWeight_left_le M r u a
      _ ≤ 2 * (D + D) := by
        gcongr
        · exact le_max_left _ _
        · exact (hscalar a ha).trans (le_max_right _ _)
      _ = 4 * D := by ring
  calc
    _ ≤ (∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          M.cutTwoPointE r a x) ^ (1 / 2 : ℝ) *
        ((∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          M.cutTwoPointE r b x) ^ (1 / 4 : ℝ) *
        (∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          M.cutTwoPointE r c x) ^ (1 / 4 : ℝ)) :=
      tsum_weighted_rpow_half_quarter_quarter_le _ _ _ _
    _ ≤ (4 * D) ^ (1 / 2 : ℝ) * ((4 * D) ^ (1 / 4 : ℝ) * (4 * D) ^ (1 / 4 : ℝ)) := by
      gcongr
      · exact hmass a ha
      · exact hmass b hb
      · exact hmass c hc
    _ = 4 * D := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      have hD : D ^ (1 / 2 : ℝ) * (D ^ (1 / 4 : ℝ) * D ^ (1 / 4 : ℝ)) = D := by
        calc
          _ = D ^ (1 / 2 + (1 / 4 + 1 / 4) : ℝ) := by
            rw [ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
              ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
          _ = D := by norm_num
      have h4 : (4 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
          ((4 : ℝ≥0∞) ^ (1 / 4 : ℝ) * (4 : ℝ≥0∞) ^ (1 / 4 : ℝ)) = 4 := by
        calc
          _ = (4 : ℝ≥0∞) ^ (1 / 2 + (1 / 4 + 1 / 4) : ℝ) := by
            rw [ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
              ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
          _ = 4 := by norm_num
      calc
        _ = ((4 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
            ((4 : ℝ≥0∞) ^ (1 / 4 : ℝ) * (4 : ℝ≥0∞) ^ (1 / 4 : ℝ))) *
          (D ^ (1 / 2 : ℝ) * (D ^ (1 / 4 : ℝ) * D ^ (1 / 4 : ℝ))) := by ring
        _ = 4 * D := by rw [h4, hD]

end PercLib.CriticalLRP.I57CaseFour
