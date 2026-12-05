module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57HydroMixed.Mixed

/-! # Coincident-tuple diagrams for the marginal second spatial window -/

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
open MeasureTheory PercLib.Probability PercLib.Percolation.Bond
open PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

/-- The three-point Gladkov bound in the form used on coincident four-point
indices.  No distinctness hypothesis is needed. -/
theorem cutLaw_jointConn_three_le_sqrt_eight (M : SourceModelData) (r : ℝ)
    (a b x : M.V) :
    M.cutLaw r (jointConn ({a, b, x} : Set M.V)) ≤
      (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
        M.cutTwoPointE r a b ^ (1 / 2 : ℝ) *
        M.cutTwoPointE r b x ^ (1 / 2 : ℝ) *
        M.cutTwoPointE r x a ^ (1 / 2 : ℝ) := by
  let P : ℝ≥0∞ := law (M.cutProb r) (jointConn ({a, b, x} : Set M.V))
  have hsq : P ^ 2 ≤ 8 * M.cutTwoPointE r a b * M.cutTwoPointE r b x *
      M.cutTwoPointE r x a := by
    simpa only [P, law_cutTwoPointE, mul_assoc] using
      jointConn_triple_sq_le_native (M.cutProb r) a b x
  change P ≤ _
  calc
    P = (P ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    _ ≤ (8 * M.cutTwoPointE r a b * M.cutTwoPointE r b x *
        M.cutTwoPointE r x a) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow hsq (by norm_num)
    _ = _ := by
      simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- The two-arm weighted spatial moment, obtained by identifying the two
quarter-power arms in the already proved three-arm estimate. -/
theorem tsum_weighted_twoArm_le_four_mul_max (M : SourceModelData) (r : ℝ)
    (u : Fin M.d → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2)
    {a b : M.V} (ha : a ∈ M.ball r) (hb : b ∈ M.ball r) :
    (∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
      M.cutTwoPointE r a x ^ (1 / 2 : ℝ) *
        M.cutTwoPointE r b x ^ (1 / 2 : ℝ)) ≤
      4 * max (M2.displacementMoment M 1 r u)
        (ENNReal.ofReal (C * r ^ 2) * M.cutMoment 1 r) := by
  have h := spatialArm_le_four_mul_max M r u hC hCle ha hb hb
  have hpow (x : M.V) : M.cutTwoPointE r b x ^ (1 / 2 : ℝ) =
      M.cutTwoPointE r b x ^ (1 / 4 : ℝ) *
        M.cutTwoPointE r b x ^ (1 / 4 : ℝ) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  simpa only [hpow, mul_assoc] using h

/-- The one-ball square-root two-point diagram is bounded by the square root
of `|B_r| χ_r`. -/
theorem sum_sqrt_cutTwoPoint_origin_le (M : SourceModelData) (r : ℝ) :
    (∑ a ∈ (M.finite_ball r).toFinset, M.cutTwoPointE r 0 a ^ (1 / 2 : ℝ)) ≤
      (((M.finite_ball r).toFinset.card : ℝ≥0∞) * M.cutMoment 1 r) ^
        (1 / 2 : ℝ) := by
  let B : Finset M.V := (M.finite_ball r).toFinset
  have h := Analysis.sum_rpow_half_mul_le (s := B)
    (fun a => (1 : ℝ≥0∞)) (fun a => M.cutTwoPointE r 0 a)
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  calc
    ∑ a ∈ B, M.cutTwoPointE r 0 a ^ (1 / 2 : ℝ) ≤
        (B.card : ℝ≥0∞) ^ (1 / 2 : ℝ) *
          (∑ a ∈ B, M.cutTwoPointE r 0 a) ^ (1 / 2 : ℝ) := h
    _ ≤ (B.card : ℝ≥0∞) ^ (1 / 2 : ℝ) * (M.cutMoment 1 r) ^ (1 / 2 : ℝ) := by
      gcongr
      exact (ENNReal.sum_le_tsum B).trans_eq (by
        rw [M.tsum_cutTwoPointE_eq_cutMassAt, M.cutMassAt_zero_eq_cutMoment])
    _ = _ := (ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)).symm

/-- Every unshifted directional weight in the radius-`r` ball is bounded by
`C r²`, under the standing quadratic comparison with the model norm. -/
theorem sum_ball_spatialWeight_le (M : SourceModelData) (r : ℝ)
    (u : Fin M.d → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2) :
    (∑ a ∈ (M.finite_ball r).toFinset,
      ENNReal.ofReal (M2.dot (toVec a) u ^ 2)) ≤
      ENNReal.ofReal (C * r ^ 2) * (M.finite_ball r).toFinset.card := by
  let B : Finset M.V := (M.finite_ball r).toFinset
  have hpoint {a : M.V} (ha : a ∈ B) :
      ENNReal.ofReal (M2.dot (toVec a) u ^ 2) ≤ ENNReal.ofReal (C * r ^ 2) := by
    apply ENNReal.ofReal_le_ofReal
    have ha' : a ∈ M.ball r := by
      rwa [← (M.finite_ball r).coe_toFinset]
    have ha2 : M.S.ρ (toVec a) ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ (CriticalLRPConv.src_nonneg M.S _) ha' 2
    exact (hCle (toVec a)).trans (mul_le_mul_of_nonneg_left ha2 hC)
  calc
    _ ≤ ∑ _a ∈ B, ENNReal.ofReal (C * r ^ 2) :=
      Finset.sum_le_sum fun _ ha => hpoint ha
    _ = _ := by simp [B, mul_comm]

/-- The coincident diagram with one free ball centre and one globally summed
weighted point.  The only centre hypotheses used by the spatial-arm estimate
are `0,a ∈ B_r`. -/
theorem weighted_coincidentOneBall_le (M : SourceModelData) {r : ℝ} (hr : 0 ≤ r)
    (u : Fin M.d → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2) :
    (∑ a ∈ (M.finite_ball r).toFinset, ∑' x : M.V,
      ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
        M.cutLaw r (jointConn ({0, a, x} : Set M.V))) ≤
      (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
        (4 * max (M2.displacementMoment M 1 r u)
          (ENNReal.ofReal (C * r ^ 2) * M.cutMoment 1 r)) *
        ∑ a ∈ (M.finite_ball r).toFinset, M.cutTwoPointE r 0 a ^ (1 / 2 : ℝ) := by
  let B : Finset M.V := (M.finite_ball r).toFinset
  let D : ℝ≥0∞ := max (M2.displacementMoment M 1 r u)
    (ENNReal.ofReal (C * r ^ 2) * M.cutMoment 1 r)
  have hzero : (0 : M.V) ∈ M.ball r := CaseTwo.zero_mem_ball M hr
  have hper {a : M.V} (ha : a ∈ B) :
      (∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
        M.cutLaw r (jointConn ({0, a, x} : Set M.V))) ≤
        (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * (4 * D) *
          M.cutTwoPointE r 0 a ^ (1 / 2 : ℝ) := by
    have ha' : a ∈ M.ball r := by rwa [← (M.finite_ball r).coe_toFinset]
    calc
      _ ≤ ∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          ((8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * M.cutTwoPointE r 0 a ^ (1 / 2 : ℝ) *
            M.cutTwoPointE r a x ^ (1 / 2 : ℝ) *
              M.cutTwoPointE r x 0 ^ (1 / 2 : ℝ)) := by
        apply ENNReal.tsum_le_tsum
        intro x
        exact mul_le_mul_of_nonneg_left
          (cutLaw_jointConn_three_le_sqrt_eight M r 0 a x) bot_le
      _ = (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * M.cutTwoPointE r 0 a ^ (1 / 2 : ℝ) *
          (∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
            M.cutTwoPointE r a x ^ (1 / 2 : ℝ) *
              M.cutTwoPointE r x 0 ^ (1 / 2 : ℝ)) := by
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro x
        ring
      _ = (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * M.cutTwoPointE r 0 a ^ (1 / 2 : ℝ) *
          (∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
            M.cutTwoPointE r a x ^ (1 / 2 : ℝ) *
              M.cutTwoPointE r 0 x ^ (1 / 2 : ℝ)) := by
        apply congrArg ((8 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
          M.cutTwoPointE r 0 a ^ (1 / 2 : ℝ) * ·)
        apply tsum_congr
        intro x
        rw [M.cutTwoPointE_comm r x 0]
      _ ≤ (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * M.cutTwoPointE r 0 a ^ (1 / 2 : ℝ) *
          (4 * D) := by
        gcongr
        exact tsum_weighted_twoArm_le_four_mul_max M r u hC hCle ha' hzero
      _ = _ := by ring
  calc
    _ ≤ ∑ a ∈ B, (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * (4 * D) *
        M.cutTwoPointE r 0 a ^ (1 / 2 : ℝ) :=
      Finset.sum_le_sum fun _ ha => hper ha
    _ = _ := by rw [Finset.mul_sum]

/-- The two coincident diagrams with the weighted point identified with one
of the two ball centres.  The unweighted ball-weight sum is kept explicit;
it is later absorbed using the quadratic weight bound on the ball. -/
theorem weighted_coincidentTwoBall_le (M : SourceModelData) (r : ℝ)
    (u : Fin M.d → ℝ) :
    (∑ a ∈ (M.finite_ball r).toFinset, ∑ b ∈ (M.finite_ball r).toFinset,
      ENNReal.ofReal (M2.dot (toVec a) u ^ 2) *
        M.cutLaw r (jointConn ({0, a, b} : Set M.V))) ≤
      (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * M.cutMoment 1 r *
        (∑ a ∈ (M.finite_ball r).toFinset,
          ENNReal.ofReal (M2.dot (toVec a) u ^ 2) *
            M.cutTwoPointE r 0 a ^ (1 / 2 : ℝ)) := by
  let B : Finset M.V := (M.finite_ball r).toFinset
  have hrow (a : M.V) :
      (∑ b ∈ B, M.cutTwoPointE r a b ^ (1 / 2 : ℝ) *
        M.cutTwoPointE r b 0 ^ (1 / 2 : ℝ)) ≤ M.cutMoment 1 r := by
    calc
      _ ≤ ∑' b : M.V, M.cutTwoPointE r a b ^ (1 / 2 : ℝ) *
          M.cutTwoPointE r b 0 ^ (1 / 2 : ℝ) := ENNReal.sum_le_tsum B
      _ = ∑' b : M.V, (M.cutTwoPointE r a b * M.cutTwoPointE r b 0) ^
          (1 / 2 : ℝ) := by
        apply tsum_congr
        intro b
        exact (ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)).symm
      _ ≤ (∑' b : M.V, M.cutTwoPointE r a b) ^ (1 / 2 : ℝ) *
          (∑' b : M.V, M.cutTwoPointE r b 0) ^ (1 / 2 : ℝ) :=
        Analysis.tsum_rpow_half_mul_le _ _
      _ = M.cutMoment 1 r := by
        rw [tsum_cutTwoPoint_left_eq_cutMoment]
        have hother : (∑' b : M.V, M.cutTwoPointE r b 0) = M.cutMoment 1 r := by
          calc
            _ = ∑' b : M.V, M.cutTwoPointE r 0 b := by
              apply tsum_congr
              intro b
              exact M.cutTwoPointE_comm r b 0
            _ = _ := by rw [M.tsum_cutTwoPointE_eq_cutMassAt,
              M.cutMassAt_zero_eq_cutMoment]
        rw [hother, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
        norm_num
  calc
    _ ≤ ∑ a ∈ B, ∑ b ∈ B,
        ENNReal.ofReal (M2.dot (toVec a) u ^ 2) *
          ((8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * M.cutTwoPointE r 0 a ^ (1 / 2 : ℝ) *
            M.cutTwoPointE r a b ^ (1 / 2 : ℝ) *
              M.cutTwoPointE r b 0 ^ (1 / 2 : ℝ)) := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      exact mul_le_mul_of_nonneg_left
        (cutLaw_jointConn_three_le_sqrt_eight M r 0 a b) bot_le
    _ = ∑ a ∈ B, (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal (M2.dot (toVec a) u ^ 2) *
          M.cutTwoPointE r 0 a ^ (1 / 2 : ℝ)) *
        ∑ b ∈ B, M.cutTwoPointE r a b ^ (1 / 2 : ℝ) *
          M.cutTwoPointE r b 0 ^ (1 / 2 : ℝ) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      ring
    _ ≤ ∑ a ∈ B, (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * M.cutMoment 1 r *
        (ENNReal.ofReal (M2.dot (toVec a) u ^ 2) *
          M.cutTwoPointE r 0 a ^ (1 / 2 : ℝ)) := by
      apply Finset.sum_le_sum
      intro a ha
      have h := mul_le_mul_of_nonneg_left (a :=
        (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal (M2.dot (toVec a) u ^ 2) *
            M.cutTwoPointE r 0 a ^ (1 / 2 : ℝ))) (hrow a) bot_le
      calc
        _ ≤ (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
            (ENNReal.ofReal (M2.dot (toVec a) u ^ 2) *
              M.cutTwoPointE r 0 a ^ (1 / 2 : ℝ)) * M.cutMoment 1 r := h
        _ = _ := by ring
    _ = _ := by rw [Finset.mul_sum]

/-- Cauchy--Schwarz for the weighted square-root two-point sum.  The first
factor is the unweighted directional mass in the ball, not `F`; retaining that
distinction is essential. -/
theorem sum_weighted_sqrt_cutTwoPoint_origin_le (M : SourceModelData) (r : ℝ)
    (u : Fin M.d → ℝ) :
    (∑ a ∈ (M.finite_ball r).toFinset,
      ENNReal.ofReal (M2.dot (toVec a) u ^ 2) *
        M.cutTwoPointE r 0 a ^ (1 / 2 : ℝ)) ≤
      ((∑ a ∈ (M.finite_ball r).toFinset,
        ENNReal.ofReal (M2.dot (toVec a) u ^ 2)) *
        M2.displacementMoment M 1 r u) ^ (1 / 2 : ℝ) := by
  let B : Finset M.V := (M.finite_ball r).toFinset
  let w : M.V → ℝ≥0∞ := fun a => ENNReal.ofReal (M2.dot (toVec a) u ^ 2)
  have hpoint (a : M.V) :
      (w a * (w a * M.cutTwoPointE r 0 a)) ^ (1 / 2 : ℝ) =
        w a * M.cutTwoPointE r 0 a ^ (1 / 2 : ℝ) := by
    have hw : w a ^ (1 / 2 : ℝ) * w a ^ (1 / 2 : ℝ) = w a := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    calc
      _ = (w a ^ (1 / 2 : ℝ) * w a ^ (1 / 2 : ℝ)) *
          M.cutTwoPointE r 0 a ^ (1 / 2 : ℝ) := by
        simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        ring
      _ = _ := by rw [hw]
  have hF : (∑' a : M.V, w a * M.cutTwoPointE r 0 a) =
      M2.displacementMoment M 1 r u := by
    have h := tsum_shifted_spatialWeight_left_eq_displacementMoment M r u 0
    simpa [w] using h
  calc
    _ = ∑ a ∈ B, (w a * (w a * M.cutTwoPointE r 0 a)) ^ (1 / 2 : ℝ) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact hpoint a |>.symm
    _ ≤ (∑ a ∈ B, w a) ^ (1 / 2 : ℝ) *
        (∑ a ∈ B, w a * M.cutTwoPointE r 0 a) ^ (1 / 2 : ℝ) :=
      Analysis.sum_rpow_half_mul_le B w
        (fun a => w a * M.cutTwoPointE r 0 a)
    _ ≤ (∑ a ∈ B, w a) ^ (1 / 2 : ℝ) *
        (M2.displacementMoment M 1 r u) ^ (1 / 2 : ℝ) := by
      gcongr
      exact (ENNReal.sum_le_tsum B).trans_eq hF
    _ = _ := (ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)).symm

/-- The one-ball coincident diagram with its residual square-root sum bounded
by the usual `sqrt (|B_r| χ_r)` factor. -/
theorem weighted_coincidentOneBall_le_sqrt_card_chi (M : SourceModelData)
    {r : ℝ} (hr : 0 ≤ r) (u : Fin M.d → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2) :
    (∑ a ∈ (M.finite_ball r).toFinset, ∑' x : M.V,
      ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
        M.cutLaw r (jointConn ({0, a, x} : Set M.V))) ≤
      4 * (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
        max (M2.displacementMoment M 1 r u)
          (ENNReal.ofReal (C * r ^ 2) * M.cutMoment 1 r) *
        (((M.finite_ball r).toFinset.card : ℝ≥0∞) * M.cutMoment 1 r) ^
          (1 / 2 : ℝ) := by
  have h := (weighted_coincidentOneBall_le M hr u hC hCle).trans
    (mul_le_mul_of_nonneg_left (sum_sqrt_cutTwoPoint_origin_le M r) bot_le)
  calc
    _ ≤ (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
        (4 * max (M2.displacementMoment M 1 r u)
          (ENNReal.ofReal (C * r ^ 2) * M.cutMoment 1 r)) *
        (((M.finite_ball r).toFinset.card : ℝ≥0∞) * M.cutMoment 1 r) ^
          (1 / 2 : ℝ) := h
    _ = _ := by ring

/-- The two-ball coincident diagram in the form used for normalization. -/
theorem weighted_coincidentTwoBall_le_sqrt_weight_F (M : SourceModelData)
    (r : ℝ) (u : Fin M.d → ℝ) :
    (∑ a ∈ (M.finite_ball r).toFinset, ∑ b ∈ (M.finite_ball r).toFinset,
      ENNReal.ofReal (M2.dot (toVec a) u ^ 2) *
        M.cutLaw r (jointConn ({0, a, b} : Set M.V))) ≤
      (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * M.cutMoment 1 r *
        ((∑ a ∈ (M.finite_ball r).toFinset,
          ENNReal.ofReal (M2.dot (toVec a) u ^ 2)) *
          M2.displacementMoment M 1 r u) ^ (1 / 2 : ℝ) := by
  exact (weighted_coincidentTwoBall_le M r u).trans
    (mul_le_mul_of_nonneg_left (sum_weighted_sqrt_cutTwoPoint_origin_le M r u) bot_le)

/-- The common residual factor for every coincident tuple is little-`o` of
`r^(4α)`.  Only the normalized first-moment limit and `d = 3α` are needed. -/
theorem tendsto_sqrt_card_chi_div_fourAlpha (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (hd : (M.d : ℝ) = 3 * M.α) :
    Tendsto (fun r : ℝ => Real.sqrt (((M.ball r).ncard : ℝ) *
      (M.cutMoment 1 r).toReal) / r ^ (4 * M.α)) atTop (𝓝 0) := by
  let κ : ℝ := M.α / (M.betaCrit : ℝ)
  let q : ℝ → ℝ := fun r => (((M.ball r).ncard : ℝ) / r ^ (M.d : ℝ)) *
    ((M.cutMoment 1 r).toReal / (κ * r ^ M.α))
  have hκ : 0 < κ := div_pos M.hα (M.betaCrit_pos_of_firstMoment_asymptotic hP)
  have hne : ∀ᶠ r : ℝ in atTop, (fun r : ℝ => r ^ M.d) r ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact pow_ne_zero _ hr.ne'
  have hB0 : Tendsto (fun r : ℝ => ((M.ball r).ncard : ℝ) / r ^ M.d) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hne).mp M.ball_count
  have hB : Tendsto (fun r : ℝ => ((M.ball r).ncard : ℝ) / r ^ (M.d : ℝ))
      atTop (𝓝 1) := by simpa only [Real.rpow_natCast] using hB0
  have hχ : Tendsto (fun r : ℝ =>
      (M.cutMoment 1 r).toReal / (κ * r ^ M.α)) atTop (𝓝 1) := by
    simpa only [κ, ← M.cutMassAt_zero_eq_cutMoment] using hP
  have hq : Tendsto q atTop (𝓝 1) := by simpa only [q, one_mul] using hB.mul hχ
  have hsqrt0 := Real.continuous_sqrt.continuousAt.tendsto.comp hq
  rw [Real.sqrt_one] at hsqrt0
  have hsqrt : Tendsto (fun r => Real.sqrt (q r)) atTop (𝓝 1) :=
    hsqrt0.congr' (Eventually.of_forall fun _ => rfl)
  have hpow : Tendsto (fun r : ℝ => r ^ (-(2 * M.α))) atTop (𝓝 0) :=
    TriangleAverage.tendsto_rpow_neg_atTop_zero (by linarith [M.hα])
  have hlim : Tendsto (fun r : ℝ => Real.sqrt κ * Real.sqrt (q r) *
      r ^ (-(2 * M.α))) atTop (𝓝 0) := by
    simpa using (hsqrt.const_mul (Real.sqrt κ)).mul hpow
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hrpow : r ^ (4 * M.α) = r ^ (M.d : ℝ) * r ^ M.α := by
    rw [← Real.rpow_add hr]
    congr 1
    rw [hd]
    ring
  have hq0 : 0 ≤ q r := by
    dsimp [q]
    positivity
  have hscale : ((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal =
      (κ * q r) * r ^ (4 * M.α) := by
    dsimp [q]
    rw [hrpow]
    field_simp [hκ.ne', (Real.rpow_pos_of_pos hr _).ne',
      (pow_pos hr M.d).ne']
  rw [hscale, Real.sqrt_mul (mul_nonneg hκ.le hq0),
    Real.sqrt_mul hκ.le]
  have hsqrtpow : Real.sqrt (r ^ (4 * M.α)) = r ^ (2 * M.α) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le]
    congr 1
    ring
  rw [hsqrtpow]
  have hdiv : r ^ (-(2 * M.α)) = r ^ (2 * M.α) / r ^ (4 * M.α) := by
    rw [← Real.rpow_sub hr]
    congr 1
    ring
  rw [hdiv]
  ring

/-- The normalized one-ball coincident contribution vanishes.  The denominator
is the literal second-window denominator, including the maximum. -/
theorem tendsto_weighted_coincidentOneBall_toReal_div_fourAlpha_max
    (M : SourceModelData) (u : Fin M.d → ℝ)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (hd : (M.d : ℝ) = 3 * M.α) {C : ℝ} (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2) :
    Tendsto (fun r : ℝ =>
      (∑ a ∈ (M.finite_ball r).toFinset, ∑' x : M.V,
        ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          M.cutLaw r (jointConn ({0, a, x} : Set M.V))).toReal /
        (r ^ (4 * M.α) * max (M2.displacementMoment M 1 r u).toReal
          (r ^ 2 * (M.cutMoment 1 r).toReal))) atTop (𝓝 0) := by
  let K : ℝ := max 1 C
  let D : ℝ → ℝ := fun r => max (M2.displacementMoment M 1 r u).toReal
    (r ^ 2 * (M.cutMoment 1 r).toReal)
  have hbase := (tendsto_sqrt_card_chi_div_fourAlpha M hP hd).const_mul
    (4 * Real.sqrt 8 * K)
  have hbase' : Tendsto (fun r : ℝ => (4 * Real.sqrt 8 * K) *
      (Real.sqrt (((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal) /
        r ^ (4 * M.α))) atTop (𝓝 0) := by simpa using hbase
  apply squeeze_zero' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    positivity) ?_ hbase'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have h1 : M.cutMoment 1 r ≠ ⊤ := M.cutMoment_one_ne_top_of_asymptotic hP r
  have hF : M2.displacementMoment M 1 r u ≠ ⊤ :=
    M.displacementMoment_one_ne_top_of_asymptotic hP r hr.le u
  have hbound := weighted_coincidentOneBall_le_sqrt_card_chi M hr.le u hC hCle
  have hscale : (ENNReal.ofReal (C * r ^ 2) * M.cutMoment 1 r) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1
  have hmax : max (M2.displacementMoment M 1 r u)
      (ENNReal.ofReal (C * r ^ 2) * M.cutMoment 1 r) ≠ ⊤ := by
    simp [hF, hscale]
  have htop : (4 * (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
      max (M2.displacementMoment M 1 r u)
        (ENNReal.ofReal (C * r ^ 2) * M.cutMoment 1 r) *
      (((M.finite_ball r).toFinset.card : ℝ≥0∞) * M.cutMoment 1 r) ^
        (1 / 2 : ℝ)) ≠ ⊤ := by
    apply ENNReal.mul_ne_top
    · apply ENNReal.mul_ne_top
      · exact ENNReal.mul_ne_top (by norm_num)
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by norm_num))
      · exact hmax
    · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.mul_ne_top (by simp) h1)
  have hreal := ENNReal.toReal_mono htop hbound
  have hmaxreal : (max (M2.displacementMoment M 1 r u)
      (ENNReal.ofReal (C * r ^ 2) * M.cutMoment 1 r)).toReal =
      max (M2.displacementMoment M 1 r u).toReal
        (C * r ^ 2 * (M.cutMoment 1 r).toReal) := by
    rw [ENNReal.toReal_max hF hscale, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg hC (sq_nonneg r))]
  have hcard : ((M.finite_ball r).toFinset.card : ℝ) = ((M.ball r).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_eq_toFinset_card (M.ball r)
      (BallAverage.ball_finite M r)).symm
  simp only [ENNReal.toReal_mul, hmaxreal, ← ENNReal.toReal_rpow,
    ← Real.sqrt_eq_rpow, ENNReal.toReal_ofNat] at hreal
  simp only [ENNReal.toReal_natCast] at hreal
  rw [hcard] at hreal
  have hDmax : max (M2.displacementMoment M 1 r u).toReal
      (C * r ^ 2 * (M.cutMoment 1 r).toReal) ≤ K * D r := by
    apply max_le
    · have hle : D r ≤ K * D r := by
        have hD0 : 0 ≤ D r := ENNReal.toReal_nonneg.trans (le_max_left _ _)
        have hK1 : 1 ≤ K := le_max_left _ _
        nlinarith
      exact (le_max_left _ _).trans hle
    · calc
        C * r ^ 2 * (M.cutMoment 1 r).toReal ≤
            K * (r ^ 2 * (M.cutMoment 1 r).toReal) := by
          have hs : 0 ≤ r ^ 2 * (M.cutMoment 1 r).toReal := by positivity
          nlinarith [le_max_right (1 : ℝ) C]
        _ ≤ K * D r := mul_le_mul_of_nonneg_left (le_max_right _ _)
          (le_trans zero_le_one (le_max_left 1 C))
  have hDpos : 0 < D r := by
    have hχ : 0 < (M.cutMoment 1 r).toReal :=
      lt_of_lt_of_le one_pos (M.one_le_cutMoment_one_toReal r h1)
    exact lt_of_lt_of_le (mul_pos (sq_pos_of_pos hr) hχ) (le_max_right _ _)
  have hupper : (4 * Real.sqrt 8 *
      max (M2.displacementMoment M 1 r u).toReal
        (C * r ^ 2 * (M.cutMoment 1 r).toReal) *
      Real.sqrt (((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal)) ≤
      (4 * Real.sqrt 8 * K) * D r *
        Real.sqrt (((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal) := by
    have hs : 0 ≤ Real.sqrt (((M.ball r).ncard : ℝ) *
      (M.cutMoment 1 r).toReal) := Real.sqrt_nonneg _
    have hfactor : 0 ≤ 4 * Real.sqrt 8 := by positivity
    calc
      _ ≤ (4 * Real.sqrt 8) * (K * D r) *
          Real.sqrt (((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hDmax hfactor) hs
      _ = _ := by ring
  have hreal' := hreal.trans hupper
  have hden : 0 < r ^ (4 * M.α) * D r := mul_pos (Real.rpow_pos_of_pos hr _) hDpos
  dsimp only [D, K] at hreal' ⊢
  calc
    _ ≤ ((4 * Real.sqrt 8 * max 1 C) * D r *
        Real.sqrt (((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal)) /
        (r ^ (4 * M.α) * max (M2.displacementMoment M 1 r u).toReal
          (r ^ 2 * (M.cutMoment 1 r).toReal)) :=
      div_le_div_of_nonneg_right hreal' hden.le
    _ = (4 * Real.sqrt 8 * max 1 C) *
        (Real.sqrt (((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal) /
          r ^ (4 * M.α)) := by
      change ((4 * Real.sqrt 8 * max 1 C) * D r *
        Real.sqrt (((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal)) /
          (r ^ (4 * M.α) * D r) = _
      field_simp [(Real.rpow_pos_of_pos hr _).ne', hDpos.ne']

/-- The normalized two-ball coincident contribution also vanishes.  The
unweighted directional ball mass is bounded by `C r² |B_r|`, and the remaining
maximum cancellation uses only `r²χ ≤ D` and `F ≤ D`. -/
theorem tendsto_weighted_coincidentTwoBall_toReal_div_fourAlpha_max
    (M : SourceModelData) (u : Fin M.d → ℝ)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (hd : (M.d : ℝ) = 3 * M.α) {C : ℝ} (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2) :
    Tendsto (fun r : ℝ =>
      (∑ a ∈ (M.finite_ball r).toFinset, ∑ b ∈ (M.finite_ball r).toFinset,
        ENNReal.ofReal (M2.dot (toVec a) u ^ 2) *
          M.cutLaw r (jointConn ({0, a, b} : Set M.V))).toReal /
        (r ^ (4 * M.α) * max (M2.displacementMoment M 1 r u).toReal
          (r ^ 2 * (M.cutMoment 1 r).toReal))) atTop (𝓝 0) := by
  let K : ℝ := max 1 C
  let D : ℝ → ℝ := fun r => max (M2.displacementMoment M 1 r u).toReal
    (r ^ 2 * (M.cutMoment 1 r).toReal)
  have hbase := (tendsto_sqrt_card_chi_div_fourAlpha M hP hd).const_mul
    (Real.sqrt 8 * Real.sqrt K)
  have hbase' : Tendsto (fun r : ℝ => (Real.sqrt 8 * Real.sqrt K) *
      (Real.sqrt (((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal) /
        r ^ (4 * M.α))) atTop (𝓝 0) := by simpa using hbase
  apply squeeze_zero' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    positivity) ?_ hbase'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  let W : ℝ≥0∞ := ∑ a ∈ (M.finite_ball r).toFinset,
    ENNReal.ofReal (M2.dot (toVec a) u ^ 2)
  have h1 : M.cutMoment 1 r ≠ ⊤ := M.cutMoment_one_ne_top_of_asymptotic hP r
  have hF : M2.displacementMoment M 1 r u ≠ ⊤ :=
    M.displacementMoment_one_ne_top_of_asymptotic hP r hr.le u
  have hbound := weighted_coincidentTwoBall_le_sqrt_weight_F M r u
  change _ ≤ (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * M.cutMoment 1 r * (W *
    M2.displacementMoment M 1 r u) ^ (1 / 2 : ℝ) at hbound
  have hWtop : W ≠ ⊤ := by
    dsimp [W]
    exact ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top)
  have htop : ((8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * M.cutMoment 1 r * (W *
      M2.displacementMoment M 1 r u) ^ (1 / 2 : ℝ)) ≠ ⊤ := by
    apply ENNReal.mul_ne_top
    · exact ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by norm_num)) h1
    · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.mul_ne_top hWtop hF)
  have hreal := ENNReal.toReal_mono htop hbound
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow,
    ENNReal.toReal_ofNat] at hreal
  have hcard : ((M.finite_ball r).toFinset.card : ℝ) = ((M.ball r).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_eq_toFinset_card (M.ball r)
      (BallAverage.ball_finite M r)).symm
  have hWreal : W.toReal ≤ C * r ^ 2 * ((M.ball r).ncard : ℝ) := by
    have hW := sum_ball_spatialWeight_le M r u hC hCle
    change W ≤ _ at hW
    have hWtop' : (ENNReal.ofReal (C * r ^ 2) *
        (M.finite_ball r).toFinset.card) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
    have h := ENNReal.toReal_mono hWtop' hW
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (mul_nonneg hC (sq_nonneg r)), hcard] using h
  have hDpos : 0 < D r := by
    have hχ : 0 < (M.cutMoment 1 r).toReal :=
      lt_of_lt_of_le one_pos (M.one_le_cutMoment_one_toReal r h1)
    exact lt_of_lt_of_le (mul_pos (sq_pos_of_pos hr) hχ) (le_max_right _ _)
  have hK0 : 0 ≤ K := le_trans zero_le_one (le_max_left 1 C)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hWr : W.toReal ≤ K * r ^ 2 * ((M.ball r).ncard : ℝ) := by
    calc
      _ ≤ C * r ^ 2 * ((M.ball r).ncard : ℝ) := hWreal
      _ ≤ _ := by
        have hcn : 0 ≤ r ^ 2 * ((M.ball r).ncard : ℝ) := by positivity
        nlinarith [le_max_right (1 : ℝ) C]
  have hprod : W.toReal * (M2.displacementMoment M 1 r u).toReal ≤
      (K * r ^ 2 * ((M.ball r).ncard : ℝ)) * D r := by
    exact mul_le_mul hWr (le_max_left _ _) ENNReal.toReal_nonneg (by positivity)
  have hreal' : _ := hreal.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt hprod) (by positivity))
  have hscale : r ^ 2 * (M.cutMoment 1 r).toReal ≤ D r := le_max_right _ _
  have hχ : 0 < (M.cutMoment 1 r).toReal :=
    lt_of_lt_of_le one_pos (M.one_le_cutMoment_one_toReal r h1)
  have hkey : (M.cutMoment 1 r).toReal * r * Real.sqrt (D r) ≤
      D r * Real.sqrt ((M.cutMoment 1 r).toReal) := by
    have hs : r * Real.sqrt ((M.cutMoment 1 r).toReal) ≤ Real.sqrt (D r) := by
      calc
        r * Real.sqrt ((M.cutMoment 1 r).toReal) =
            Real.sqrt (r ^ 2 * (M.cutMoment 1 r).toReal) := by
          rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
        _ ≤ _ := Real.sqrt_le_sqrt hscale
    have h := mul_le_mul_of_nonneg_left (a :=
      Real.sqrt ((M.cutMoment 1 r).toReal) * Real.sqrt (D r)) hs
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    calc
      (M.cutMoment 1 r).toReal * r * Real.sqrt (D r) =
          (Real.sqrt ((M.cutMoment 1 r).toReal) *
            Real.sqrt ((M.cutMoment 1 r).toReal)) * (r * Real.sqrt (D r)) := by
        rw [Real.mul_self_sqrt hχ.le]
        ring
      _ = (Real.sqrt ((M.cutMoment 1 r).toReal) * Real.sqrt (D r)) *
          (r * Real.sqrt ((M.cutMoment 1 r).toReal)) := by ring
      _ ≤ (Real.sqrt ((M.cutMoment 1 r).toReal) * Real.sqrt (D r)) *
          Real.sqrt (D r) := h
      _ = Real.sqrt ((M.cutMoment 1 r).toReal) *
          (Real.sqrt (D r) * Real.sqrt (D r)) := by ring
      _ = Real.sqrt ((M.cutMoment 1 r).toReal) * D r := by
        rw [Real.mul_self_sqrt hDpos.le]
      _ = D r * Real.sqrt ((M.cutMoment 1 r).toReal) := by ring
  have halgebraic : Real.sqrt 8 * (M.cutMoment 1 r).toReal *
      Real.sqrt ((K * r ^ 2 * ((M.ball r).ncard : ℝ)) * D r) ≤
      (Real.sqrt 8 * Real.sqrt K) * D r *
        Real.sqrt (((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal) := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ K * r ^ 2 * ((M.ball r).ncard : ℝ)),
      Real.sqrt_mul (by positivity : 0 ≤ K * r ^ 2), Real.sqrt_mul hK0,
      Real.sqrt_sq hr.le,
      Real.sqrt_mul (by positivity : 0 ≤ ((M.ball r).ncard : ℝ))]
    calc
      _ = (Real.sqrt 8 * Real.sqrt K) *
          ((M.cutMoment 1 r).toReal * r * Real.sqrt (D r)) *
            Real.sqrt ((M.ball r).ncard : ℝ) := by ring
      _ ≤ (Real.sqrt 8 * Real.sqrt K) *
          (D r * Real.sqrt ((M.cutMoment 1 r).toReal)) *
            Real.sqrt ((M.ball r).ncard : ℝ) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hkey (by positivity)) (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hfinal := hreal'.trans halgebraic
  have hden : 0 < r ^ (4 * M.α) * D r := mul_pos (Real.rpow_pos_of_pos hr _) hDpos
  dsimp only [D, K] at hfinal ⊢
  calc
    _ ≤ ((Real.sqrt 8 * Real.sqrt (max 1 C)) * D r *
        Real.sqrt (((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal)) /
        (r ^ (4 * M.α) * max (M2.displacementMoment M 1 r u).toReal
          (r ^ 2 * (M.cutMoment 1 r).toReal)) :=
      div_le_div_of_nonneg_right hfinal hden.le
    _ = (Real.sqrt 8 * Real.sqrt (max 1 C)) *
        (Real.sqrt (((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal) /
          r ^ (4 * M.α)) := by
      change ((Real.sqrt 8 * Real.sqrt (max 1 C)) * D r *
        Real.sqrt (((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal)) /
          (r ^ (4 * M.α) * D r) = _
      field_simp [(Real.rpow_pos_of_pos hr _).ne', hDpos.ne']

/-- On non-distinct indices, the weighted four-point term is covered by the
six possible equality families.  No relation between the percolation events
is used here beyond simplification of finite sets after an identification. -/
theorem weighted_jointConn_four_diagonal_cover (M : SourceModelData) (r : ℝ)
    (u : Fin M.d → ℝ) (y z x : M.V) :
    (if ((0 : M.V) ≠ y ∧ (0 : M.V) ≠ z ∧ (0 : M.V) ≠ x ∧
        y ≠ z ∧ y ≠ x ∧ z ≠ x) then 0 else
      ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
        M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V))) ≤
      (if y = z then ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
        M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0) +
      (if y = 0 then ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
        M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0) +
      (if z = 0 then ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
        M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0) +
      (if x = y then ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
        M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0) +
      (if x = z then ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
        M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0) +
      if x = 0 then ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
        M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0 := by
  classical
  by_cases hyz : y = z <;>
    by_cases hy0 : y = 0 <;>
      by_cases hz0 : z = 0 <;>
        by_cases hxy : x = y <;>
          by_cases hxz : x = z <;>
            by_cases hx0 : x = 0 <;>
              simp_all [eq_comm]

set_option maxHeartbeats 1000000 in
-- Six equality reindexings and the final six-way sum need extra elaboration time.
/-- The complete non-distinct part of the weighted four-point sum is bounded
by three copies of the one-ball diagram and two copies of the two-ball
diagram.  Repeated equality families are deliberately overcounted. -/
theorem weighted_diagonal_le_three_oneBall_add_two_twoBall
    (M : SourceModelData) {r : ℝ} (hr : 0 ≤ r) (u : Fin M.d → ℝ) :
    (∑ y ∈ (M.finite_ball r).toFinset, ∑ z ∈ (M.finite_ball r).toFinset,
      ∑' x : M.V,
        if ((0 : M.V) ≠ y ∧ (0 : M.V) ≠ z ∧ (0 : M.V) ≠ x ∧
          y ≠ z ∧ y ≠ x ∧ z ≠ x) then 0 else
        ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V))) ≤
      3 * (∑ a ∈ (M.finite_ball r).toFinset, ∑' x : M.V,
        ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          M.cutLaw r (jointConn ({0, a, x} : Set M.V))) +
      2 * (∑ a ∈ (M.finite_ball r).toFinset, ∑ b ∈ (M.finite_ball r).toFinset,
        ENNReal.ofReal (M2.dot (toVec a) u ^ 2) *
          M.cutLaw r (jointConn ({0, a, b} : Set M.V))) := by
  classical
  let B : Finset M.V := (M.finite_ball r).toFinset
  let A : ℝ≥0∞ := ∑ a ∈ B, ∑' x : M.V,
    ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
      M.cutLaw r (jointConn ({0, a, x} : Set M.V))
  let C : ℝ≥0∞ := ∑ a ∈ B, ∑ b ∈ B,
    ENNReal.ofReal (M2.dot (toVec a) u ^ 2) *
      M.cutLaw r (jointConn ({0, a, b} : Set M.V))
  have hzero : (0 : M.V) ∈ B := by
    have h := CaseTwo.zero_mem_ball M hr
    simpa [B] using h
  have hyz :
      (∑ y ∈ B, ∑ z ∈ B, ∑' x : M.V, if y = z then
        ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0) = A := by
    dsimp [A]
    apply Finset.sum_congr rfl
    intro y hy
    rw [Finset.sum_eq_single y]
    · simp only [ite_true]
      apply tsum_congr
      intro x
      congr 2
      ext v
      simp
    · intro z hz hzy
      simp [Ne.symm hzy]
    · intro hy'
      exact (hy' hy).elim
  have hy0 :
      (∑ y ∈ B, ∑ z ∈ B, ∑' x : M.V, if y = 0 then
        ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0) = A := by
    rw [Finset.sum_eq_single 0]
    · dsimp [A]
      apply Finset.sum_congr rfl
      intro z hz
      simp only [ite_true]
      apply tsum_congr
      intro x
      congr 2
      ext v
      simp
    · intro y hy hy0
      simp [hy0]
    · intro h0
      exact (h0 hzero).elim
  have hz0 :
      (∑ y ∈ B, ∑ z ∈ B, ∑' x : M.V, if z = 0 then
        ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0) = A := by
    dsimp [A]
    apply Finset.sum_congr rfl
    intro y hy
    rw [Finset.sum_eq_single 0]
    · simp only [ite_true]
      apply tsum_congr
      intro x
      have hset : (↑({0, y, 0, x} : Finset M.V) : Set M.V) =
          ({0, y, x} : Set M.V) := by
        ext v
        simp [or_comm, or_assoc]
      rw [hset]
    · intro z hz hz0
      simp [hz0]
    · intro h0
      exact (h0 hzero).elim
  have hxy :
      (∑ y ∈ B, ∑ z ∈ B, ∑' x : M.V, if x = y then
        ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0) = C := by
    dsimp [C]
    apply Finset.sum_congr rfl
    intro y hy
    apply Finset.sum_congr rfl
    intro z hz
    rw [tsum_eq_single y]
    · simp only [ite_true]
      have hset : (↑({0, y, z, y} : Finset M.V) : Set M.V) =
          ({0, y, z} : Set M.V) := by
        ext v
        simp [or_comm]
      rw [hset]
    · intro x hxy
      simp [hxy]
  have hxz :
      (∑ y ∈ B, ∑ z ∈ B, ∑' x : M.V, if x = z then
        ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0) = C := by
    calc
      _ = ∑ y ∈ B, ∑ z ∈ B, ENNReal.ofReal (M2.dot (toVec z) u ^ 2) *
          M.cutLaw r (jointConn ({0, y, z} : Set M.V)) := by
        apply Finset.sum_congr rfl
        intro y hy
        apply Finset.sum_congr rfl
        intro z hz
        rw [tsum_eq_single z]
        · simp only [ite_true]
          congr 2
          ext v
          simp
        · intro x hxz
          simp [hxz]
      _ = ∑ z ∈ B, ∑ y ∈ B, ENNReal.ofReal (M2.dot (toVec z) u ^ 2) *
          M.cutLaw r (jointConn ({0, y, z} : Set M.V)) := Finset.sum_comm
      _ = C := by
        dsimp [C]
        apply Finset.sum_congr rfl
        intro z hz
        apply Finset.sum_congr rfl
        intro y hy
        have hset : ({0, y, z} : Set M.V) = ({0, z, y} : Set M.V) := by
          ext v
          simp [or_comm]
        rw [hset]
  have hx0 :
      (∑ y ∈ B, ∑ z ∈ B, ∑' x : M.V, if x = 0 then
        ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    apply Finset.sum_eq_zero
    intro z hz
    apply ENNReal.tsum_eq_zero.mpr
    intro x
    by_cases hx : x = 0
    · subst x
      simp [M2.dot, toVec]
    · simp [hx]
  change (∑ y ∈ B, ∑ z ∈ B, ∑' x : M.V,
    if ((0 : M.V) ≠ y ∧ (0 : M.V) ≠ z ∧ (0 : M.V) ≠ x ∧
      y ≠ z ∧ y ≠ x ∧ z ≠ x) then 0 else
    ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
      M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V))) ≤
    3 * A + 2 * C
  calc
    _ ≤ ∑ y ∈ B, ∑ z ∈ B, ∑' x : M.V,
        ((if y = z then ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0) +
        (if y = 0 then ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0) +
        (if z = 0 then ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0) +
        (if x = y then ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0) +
        (if x = z then ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0) +
        if x = 0 then ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0) := by
      apply Finset.sum_le_sum
      intro y hy
      apply Finset.sum_le_sum
      intro z hz
      exact ENNReal.tsum_le_tsum (weighted_jointConn_four_diagonal_cover M r u y z)
    _ = (∑ y ∈ B, ∑ z ∈ B, ∑' x : M.V, if y = z then
        ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0) +
      (∑ y ∈ B, ∑ z ∈ B, ∑' x : M.V, if y = 0 then
        ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0) +
      (∑ y ∈ B, ∑ z ∈ B, ∑' x : M.V, if z = 0 then
        ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0) +
      (∑ y ∈ B, ∑ z ∈ B, ∑' x : M.V, if x = y then
        ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0) +
      (∑ y ∈ B, ∑ z ∈ B, ∑' x : M.V, if x = z then
        ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0) +
      (∑ y ∈ B, ∑ z ∈ B, ∑' x : M.V, if x = 0 then
        ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0) := by
      simp only [ENNReal.tsum_add, Finset.sum_add_distrib]
    _ = 3 * A + 2 * C := by rw [hyz, hy0, hz0, hxy, hxz, hx0]; ring

/-- Every coincident tuple in the original second-window expansion has been
accounted for: its normalized real contribution tends to zero. -/
theorem tendsto_weighted_diagonal_toReal_div_fourAlpha_max
    (M : SourceModelData) (u : Fin M.d → ℝ)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (hd : (M.d : ℝ) = 3 * M.α) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C₀ * M.S.ρ v ^ 2) :
    Tendsto (fun r : ℝ =>
      (∑ y ∈ (M.finite_ball r).toFinset, ∑ z ∈ (M.finite_ball r).toFinset,
        ∑' x : M.V,
          if ((0 : M.V) ≠ y ∧ (0 : M.V) ≠ z ∧ (0 : M.V) ≠ x ∧
            y ≠ z ∧ y ≠ x ∧ z ≠ x) then 0 else
          ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
            M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V))).toReal /
        (r ^ (4 * M.α) * max (M2.displacementMoment M 1 r u).toReal
          (r ^ 2 * (M.cutMoment 1 r).toReal))) atTop (𝓝 0) := by
  let A : ℝ → ℝ≥0∞ := fun r => ∑ a ∈ (M.finite_ball r).toFinset, ∑' x : M.V,
    ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
      M.cutLaw r (jointConn ({0, a, x} : Set M.V))
  let C : ℝ → ℝ≥0∞ := fun r => ∑ a ∈ (M.finite_ball r).toFinset,
    ∑ b ∈ (M.finite_ball r).toFinset, ENNReal.ofReal (M2.dot (toVec a) u ^ 2) *
      M.cutLaw r (jointConn ({0, a, b} : Set M.V))
  let D : ℝ → ℝ := fun r => max (M2.displacementMoment M 1 r u).toReal
    (r ^ 2 * (M.cutMoment 1 r).toReal)
  have hA := tendsto_weighted_coincidentOneBall_toReal_div_fourAlpha_max
    M u hP hd hC₀ hCle
  have hC := tendsto_weighted_coincidentTwoBall_toReal_div_fourAlpha_max
    M u hP hd hC₀ hCle
  change Tendsto (fun r => (A r).toReal / (r ^ (4 * M.α) * D r)) atTop (𝓝 0) at hA
  change Tendsto (fun r => (C r).toReal / (r ^ (4 * M.α) * D r)) atTop (𝓝 0) at hC
  have hsum : Tendsto (fun r => 3 * ((A r).toReal / (r ^ (4 * M.α) * D r)) +
      2 * ((C r).toReal / (r ^ (4 * M.α) * D r))) atTop (𝓝 0) := by
    simpa using (hA.const_mul 3).add (hC.const_mul 2)
  apply squeeze_zero' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    positivity) ?_ hsum
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have h1 : M.cutMoment 1 r ≠ ⊤ := M.cutMoment_one_ne_top_of_asymptotic hP r
  have hF : M2.displacementMoment M 1 r u ≠ ⊤ :=
    M.displacementMoment_one_ne_top_of_asymptotic hP r hr.le u
  have hAbound := weighted_coincidentOneBall_le_sqrt_card_chi M hr.le u hC₀ hCle
  change A r ≤ _ at hAbound
  have hscale : (ENNReal.ofReal (C₀ * r ^ 2) * M.cutMoment 1 r) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1
  have hmax : max (M2.displacementMoment M 1 r u)
      (ENNReal.ofReal (C₀ * r ^ 2) * M.cutMoment 1 r) ≠ ⊤ := by simp [hF, hscale]
  have hAtop : (4 * (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
      max (M2.displacementMoment M 1 r u)
        (ENNReal.ofReal (C₀ * r ^ 2) * M.cutMoment 1 r) *
      (((M.finite_ball r).toFinset.card : ℝ≥0∞) * M.cutMoment 1 r) ^
        (1 / 2 : ℝ)) ≠ ⊤ := by
    apply ENNReal.mul_ne_top
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by norm_num))) hmax
    · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.mul_ne_top (by simp) h1)
  have hAfin : A r ≠ ⊤ := ne_top_of_le_ne_top hAtop hAbound
  let W : ℝ≥0∞ := ∑ a ∈ (M.finite_ball r).toFinset,
    ENNReal.ofReal (M2.dot (toVec a) u ^ 2)
  have hWtop : W ≠ ⊤ := by
    dsimp [W]
    exact ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top)
  have hCbound := weighted_coincidentTwoBall_le_sqrt_weight_F M r u
  change C r ≤ _ at hCbound
  have hCtop : ((8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * M.cutMoment 1 r * (W *
      M2.displacementMoment M 1 r u) ^ (1 / 2 : ℝ)) ≠ ⊤ := by
    apply ENNReal.mul_ne_top
    · exact ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by norm_num)) h1
    · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.mul_ne_top hWtop hF)
  have hCfin : C r ≠ ⊤ := ne_top_of_le_ne_top hCtop hCbound
  have hsumtop : 3 * A r + 2 * C r ≠ ⊤ := by
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) hAfin,
      ENNReal.mul_ne_top (by norm_num) hCfin⟩
  have hbound := weighted_diagonal_le_three_oneBall_add_two_twoBall M hr.le u
  change _ ≤ 3 * A r + 2 * C r at hbound
  have hcompare := ENNReal.toReal_mono hsumtop hbound
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) hAfin)
    (ENNReal.mul_ne_top (by norm_num) hCfin)] at hcompare
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hcompare
  have hχ : 0 < (M.cutMoment 1 r).toReal :=
    lt_of_lt_of_le one_pos (M.one_le_cutMoment_one_toReal r h1)
  have hDpos : 0 < D r :=
    lt_of_lt_of_le (mul_pos (sq_pos_of_pos hr) hχ) (le_max_right _ _)
  have hden : 0 < r ^ (4 * M.α) * D r := mul_pos (Real.rpow_pos_of_pos hr _) hDpos
  change _ ≤ 3 * (A r).toReal + 2 * (C r).toReal at hcompare
  exact (div_le_div_of_nonneg_right hcompare hden.le).trans_eq (by ring)

/-- Exact decomposition of the original second-window integral into distinct
and non-distinct rooted indices. -/
theorem windowedSpatialSecond_eq_distinct_add_diagonal (M : SourceModelData)
    (r : ℝ) (u : Fin M.d → ℝ) :
    (∫⁻ ω, clusterVolIn ω (0 : M.V) (M.ball r) ^ 2 *
        spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
      ∂(M.cutLaw r)) =
    (∑ y ∈ (M.finite_ball r).toFinset, ∑ z ∈ (M.finite_ball r).toFinset,
      ∑' x : M.V,
        if ((0 : M.V) ≠ y ∧ (0 : M.V) ≠ z ∧ (0 : M.V) ≠ x ∧
          y ≠ z ∧ y ≠ x ∧ z ≠ x) then
          ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
            M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0) +
    (∑ y ∈ (M.finite_ball r).toFinset, ∑ z ∈ (M.finite_ball r).toFinset,
      ∑' x : M.V,
        if ((0 : M.V) ≠ y ∧ (0 : M.V) ≠ z ∧ (0 : M.V) ≠ x ∧
          y ≠ z ∧ y ≠ x ∧ z ≠ x) then 0 else
          ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
            M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V))) := by
  rw [windowedSpatialSecond_eq_weighted_fourPointSum]
  simp only [← Finset.sum_add_distrib, ← ENNReal.tsum_add]
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro z hz
  apply tsum_congr
  intro x
  by_cases h : ((0 : M.V) ≠ y ∧ (0 : M.V) ≠ z ∧ (0 : M.V) ≠ x ∧
    y ≠ z ∧ y ≠ x ∧ z ≠ x) <;> simp [h]

/-- The remaining exact second-window obligation is only the distinct-index
sum.  Once that sum is controlled, this theorem supplies the literal second
window while the diagonal packet discharges all coincidences. -/
theorem secondWindow_tendsto_zero_of_distinct
    (M : SourceModelData) (u : Fin M.d → ℝ)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (hd : (M.d : ℝ) = 3 * M.α) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C₀ * M.S.ρ v ^ 2)
    (hDistinct : Tendsto (fun r : ℝ =>
      (∑ y ∈ (M.finite_ball r).toFinset, ∑ z ∈ (M.finite_ball r).toFinset,
        ∑' x : M.V,
          if ((0 : M.V) ≠ y ∧ (0 : M.V) ≠ z ∧ (0 : M.V) ≠ x ∧
            y ≠ z ∧ y ≠ x ∧ z ≠ x) then
            ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
              M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0).toReal /
        (r ^ (4 * M.α) * max (M2.displacementMoment M 1 r u).toReal
          (r ^ 2 * (M.cutMoment 1 r).toReal))) atTop (𝓝 0)) :
    Tendsto (fun r : ℝ =>
      (∫⁻ ω, clusterVolIn ω (0 : M.V) (M.ball r) ^ 2 *
          spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
        ∂(M.cutLaw r)).toReal /
        (r ^ (4 * M.α) * max (M2.displacementMoment M 1 r u).toReal
          (r ^ 2 * (M.cutMoment 1 r).toReal))) atTop (𝓝 0) := by
  let Off : ℝ → ℝ≥0∞ := fun r =>
    ∑ y ∈ (M.finite_ball r).toFinset, ∑ z ∈ (M.finite_ball r).toFinset,
      ∑' x : M.V,
        if ((0 : M.V) ≠ y ∧ (0 : M.V) ≠ z ∧ (0 : M.V) ≠ x ∧
          y ≠ z ∧ y ≠ x ∧ z ≠ x) then
          ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
            M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) else 0
  let Diag : ℝ → ℝ≥0∞ := fun r =>
    ∑ y ∈ (M.finite_ball r).toFinset, ∑ z ∈ (M.finite_ball r).toFinset,
      ∑' x : M.V,
        if ((0 : M.V) ≠ y ∧ (0 : M.V) ≠ z ∧ (0 : M.V) ≠ x ∧
          y ≠ z ∧ y ≠ x ∧ z ≠ x) then 0 else
          ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
            M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V))
  let D : ℝ → ℝ := fun r => max (M2.displacementMoment M 1 r u).toReal
    (r ^ 2 * (M.cutMoment 1 r).toReal)
  have hDiag := tendsto_weighted_diagonal_toReal_div_fourAlpha_max M u hP hd hC₀ hCle
  change Tendsto (fun r => (Off r).toReal / (r ^ (4 * M.α) * D r)) atTop (𝓝 0) at hDistinct
  change Tendsto (fun r => (Diag r).toReal / (r ^ (4 * M.α) * D r)) atTop (𝓝 0) at hDiag
  have hsum := hDistinct.add hDiag
  have hsum' : Tendsto (fun r => (Off r).toReal / (r ^ (4 * M.α) * D r) +
      (Diag r).toReal / (r ^ (4 * M.α) * D r)) atTop (𝓝 0) := by simpa using hsum
  apply hsum'.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have h1 : M.cutMoment 1 r ≠ ⊤ := M.cutMoment_one_ne_top_of_asymptotic hP r
  have hF : M2.displacementMoment M 1 r u ≠ ⊤ :=
    M.displacementMoment_one_ne_top_of_asymptotic hP r hr.le u
  have hAfin : (27 : ℝ≥0∞) * M.cutMoment 1 r ^ 4 *
      M2.displacementMoment M 1 r u ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
      (ENNReal.pow_ne_top (h1))) hF
  have hBfin : (∫⁻ ω, clusterVolIn ω (0 : M.V) (M.ball r) ^ 2 *
      spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
      ∂(M.cutLaw r)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hAfin
    calc
      _ ≤ ∫⁻ ω, clusterVol ω (0 : M.V) ^ 2 *
          spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
          ∂(M.cutLaw r) := by
        apply lintegral_mono
        intro ω
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ zero_le
            (Percolation.clusterVolIn_le_clusterVol ω (0 : M.V) (M.ball r)) 2) bot_le
      _ ≤ _ := I57Case1Mixed.Orchestration.SourceModelData.clusterVol_sq_mul_spatialMomentENN_le
        M r u
  have hdecomp := windowedSpatialSecond_eq_distinct_add_diagonal M r u
  change _ = Off r + Diag r at hdecomp
  have hOffle : Off r ≤ (∫⁻ ω, clusterVolIn ω (0 : M.V) (M.ball r) ^ 2 *
      spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω ∂(M.cutLaw r)) := by
    rw [hdecomp]
    exact le_add_of_nonneg_right bot_le
  have hDiagle : Diag r ≤ (∫⁻ ω, clusterVolIn ω (0 : M.V) (M.ball r) ^ 2 *
      spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω ∂(M.cutLaw r)) := by
    rw [hdecomp]
    exact le_add_of_nonneg_left bot_le
  have hOfffin : Off r ≠ ⊤ := ne_top_of_le_ne_top hBfin hOffle
  have hDiagfin : Diag r ≠ ⊤ := ne_top_of_le_ne_top hBfin hDiagle
  rw [hdecomp, ENNReal.toReal_add hOfffin hDiagfin]
  dsimp only [D]
  ring

end PercLib.CriticalLRP.I57CaseFour
