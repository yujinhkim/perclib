module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I513.FirstFiveArm.Basic
public import PercLib.CriticalLRP.Analysis.Cutoff.Defect.Triangle
public import PercLib.CriticalLRP.Analysis.GyrationMoments.Radius
public import PercLib.CriticalLRP.Analysis.OpenTriangle.Case23
public import PercLib.CriticalLRP.Analysis.Cutoff.CutoffDefect.Limit

/-!
# The second squared-displacement five-arm diagram of Lemma I.5.13

The weighted diagrams use the actual infinite-volume loop-safe cutoff law.  The
exported order is the source order `x,z,a,b,y`; the alternative order used for
computation is related by nonnegative Tonelli only.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal BigOperators Topology

namespace PercLib.CriticalLRP.Orchestration.I513

open PercLib.CriticalLRP Orchestration CriticalLRPConv
open I512

attribute [local instance] Classical.propDecidable

/-- A five-arm diagram in the literal source order, with a real nonnegative
weight on the pair `(x,a)`. -/
noncomputable def weightedFiveArm (M : SourceModelData) (r : ℝ)
    (w : M.V → M.V → ℝ) : ℝ≥0∞ :=
  ∑' x, ∑' z, ∑' a, ∑' b, ∑' y,
    if y ∈ M.ball r then
      ENNReal.ofReal (w x a) * M.cutTwoPointE r 0 a * M.cutTwoPointE r a x *
        M.cutTwoPointE r a b * M.cutTwoPointE r b y * M.cutTwoPointE r b z
    else 0

/-- The second analytic error in I.5.13, weighted by `‖x‖₂²`. -/
noncomputable def secondFiveArm (M : SourceModelData) (r : ℝ) : ℝ≥0∞ :=
  weightedFiveArm M r (fun x _ => sqEuclid x)

/-- The branch obtained by replacing the weight by `‖a‖₂²`. -/
noncomputable def secondOriginFiveArm (M : SourceModelData) (r : ℝ) : ℝ≥0∞ :=
  weightedFiveArm M r (fun _ a => sqEuclid a)

/-- The branch obtained by replacing the weight by `‖x-a‖₂²`. -/
noncomputable def secondShiftFiveArm (M : SourceModelData) (r : ℝ) : ℝ≥0∞ :=
  weightedFiveArm M r (fun x a => sqEuclid (x - a))

/-- Tonelli permits the free arms and the three-leg core to be evaluated in the
same computational order as for the first five-arm diagram. -/
theorem weightedFiveArm_eq_computational (M : SourceModelData) (r : ℝ)
    (w : M.V → M.V → ℝ) :
    weightedFiveArm M r w = ∑' y, ∑' a, ∑' b, ∑' x, ∑' z,
      if y ∈ M.ball r then
        ENNReal.ofReal (w x a) * M.cutTwoPointE r 0 a * M.cutTwoPointE r a x *
          M.cutTwoPointE r a b * M.cutTwoPointE r b y * M.cutTwoPointE r b z
      else 0 := by
  let f : M.V → M.V → M.V → M.V → M.V → ℝ≥0∞ := fun y a b x z =>
    if y ∈ M.ball r then
      ENNReal.ofReal (w x a) * M.cutTwoPointE r 0 a * M.cutTwoPointE r a x *
        M.cutTwoPointE r a b * M.cutTwoPointE r b y * M.cutTwoPointE r b z
    else 0
  change (∑' x, ∑' z, ∑' a, ∑' b, ∑' y, f y a b x z) =
    ∑' y, ∑' a, ∑' b, ∑' x, ∑' z, f y a b x z
  calc
    (∑' x, ∑' z, ∑' a, ∑' b, ∑' y, f y a b x z) =
        ∑' x, ∑' z, ∑' a, ∑' y, ∑' b, f y a b x z := by
      apply tsum_congr; intro x
      apply tsum_congr; intro z
      apply tsum_congr; intro a
      exact ENNReal.tsum_comm
    _ = ∑' x, ∑' z, ∑' y, ∑' a, ∑' b, f y a b x z := by
      apply tsum_congr; intro x
      apply tsum_congr; intro z
      exact ENNReal.tsum_comm
    _ = ∑' x, ∑' y, ∑' z, ∑' a, ∑' b, f y a b x z := by
      apply tsum_congr; intro x
      exact ENNReal.tsum_comm
    _ = ∑' y, ∑' x, ∑' z, ∑' a, ∑' b, f y a b x z := ENNReal.tsum_comm
    _ = ∑' y, ∑' x, ∑' a, ∑' z, ∑' b, f y a b x z := by
      apply tsum_congr; intro y
      apply tsum_congr; intro x
      exact ENNReal.tsum_comm
    _ = ∑' y, ∑' a, ∑' x, ∑' z, ∑' b, f y a b x z := by
      apply tsum_congr; intro y
      exact ENNReal.tsum_comm
    _ = ∑' y, ∑' a, ∑' x, ∑' b, ∑' z, f y a b x z := by
      apply tsum_congr; intro y
      apply tsum_congr; intro a
      apply tsum_congr; intro x
      exact ENNReal.tsum_comm
    _ = ∑' y, ∑' a, ∑' b, ∑' x, ∑' z, f y a b x z := by
      apply tsum_congr; intro y
      apply tsum_congr; intro a
      exact ENNReal.tsum_comm

/-- Evaluation of two independent cutoff rows. -/
theorem tsum_two_free_rows (M : SourceModelData) (r : ℝ) (a b : M.V)
    (F : ℝ≥0∞) :
    (∑' x, ∑' z, F * M.cutTwoPointE r a x * M.cutTwoPointE r b z) =
      (M.cutMoment 1 r) ^ 2 * F := by
  calc
    (∑' x, ∑' z, F * M.cutTwoPointE r a x * M.cutTwoPointE r b z) =
        ∑' x, (F * M.cutTwoPointE r a x) * M.cutMoment 1 r := by
      apply tsum_congr; intro x
      rw [ENNReal.tsum_mul_left, cutTwoPoint_row]
    _ = (F * M.cutMoment 1 r) * M.cutMoment 1 r := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, cutTwoPoint_row]
    _ = (M.cutMoment 1 r) ^ 2 * F := by rw [pow_two]; ring

/-- The `a`-weighted branch is two free rows times the source-ball sum of the
ordinary I.5.12 triangle. -/
theorem secondOriginFiveArm_eq_moment_sq_mul_triangleSum
    (M : SourceModelData) (r : ℝ) :
    secondOriginFiveArm M r = (M.cutMoment 1 r) ^ 2 *
      ∑' y, if y ∈ M.ball r then weightedTriangleX M r y else 0 := by
  rw [secondOriginFiveArm, weightedFiveArm_eq_computational]
  unfold weightedTriangleX
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr; intro y
  by_cases hy : y ∈ M.ball r
  · simp only [hy, ite_true]
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr; intro a
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr; intro b
    calc
      (∑' x, ∑' z, ENNReal.ofReal (sqEuclid a) * M.cutTwoPointE r 0 a *
          M.cutTwoPointE r a x * M.cutTwoPointE r a b * M.cutTwoPointE r b y *
            M.cutTwoPointE r b z) =
          ∑' x, ∑' z,
            (ENNReal.ofReal (sqEuclid a) * M.cutTwoPointE r 0 a *
              M.cutTwoPointE r a b * M.cutTwoPointE r b y) *
                M.cutTwoPointE r a x * M.cutTwoPointE r b z := by
        apply tsum_congr; intro x
        apply tsum_congr; intro z
        ring
      _ = _ := tsum_two_free_rows M r a b
        (ENNReal.ofReal (sqEuclid a) * M.cutTwoPointE r 0 a *
          M.cutTwoPointE r a b * M.cutTwoPointE r b y)
  · simp [hy]

/-- The squared-length split isolates exactly the two analytic branches used in
the source proof. -/
theorem secondFiveArm_le_origin_add_shift (M : SourceModelData) (r : ℝ) :
    secondFiveArm M r ≤ 3 * (secondOriginFiveArm M r + secondShiftFiveArm M r) := by
  unfold secondFiveArm secondOriginFiveArm secondShiftFiveArm weightedFiveArm
  rw [mul_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum; intro x
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum; intro z
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum; intro a
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum; intro b
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum; intro y
  rw [← mul_add]
  by_cases hy : y ∈ M.ball r
  · simp only [hy, ite_true]
    have hw := ofReal_sqEuclid_le_three_terms x a x
    have hzero : sqEuclid (x - x) = 0 := by simp [sqEuclid]
    rw [hzero] at hw
    simp only [ENNReal.ofReal_zero, add_zero] at hw
    have hm := mul_le_mul_left hw
      (M.cutTwoPointE r 0 a * M.cutTwoPointE r a x * M.cutTwoPointE r a b *
        M.cutTwoPointE r b y * M.cutTwoPointE r b z)
    calc
      ENNReal.ofReal (sqEuclid x) * M.cutTwoPointE r 0 a * M.cutTwoPointE r a x *
          M.cutTwoPointE r a b * M.cutTwoPointE r b y * M.cutTwoPointE r b z =
          ENNReal.ofReal (sqEuclid x) *
            (M.cutTwoPointE r 0 a * M.cutTwoPointE r a x * M.cutTwoPointE r a b *
              M.cutTwoPointE r b y * M.cutTwoPointE r b z) := by ring
      _ ≤ (3 * (ENNReal.ofReal (sqEuclid a) + ENNReal.ofReal (sqEuclid (x - a)))) *
            (M.cutTwoPointE r 0 a * M.cutTwoPointE r a x * M.cutTwoPointE r a b *
              M.cutTwoPointE r b y * M.cutTwoPointE r b z) := hm
      _ = 3 * (ENNReal.ofReal (sqEuclid a) * M.cutTwoPointE r 0 a *
            M.cutTwoPointE r a x * M.cutTwoPointE r a b * M.cutTwoPointE r b y *
              M.cutTwoPointE r b z +
          ENNReal.ofReal (sqEuclid (x - a)) * M.cutTwoPointE r 0 a *
            M.cutTwoPointE r a x * M.cutTwoPointE r a b * M.cutTwoPointE r b y *
              M.cutTwoPointE r b z) := by ring
  · simp [hy]

/-- The literal squared Euclidean weight agrees with the radial moment weight. -/
theorem sqEuclid_eq_dot_self {d : ℕ} (x : Fin d → ℤ) :
    sqEuclid x = PercLib.CriticalLRP.Orchestration.M2.dot (toVec x) (toVec x) := by
  simp [sqEuclid, PercLib.CriticalLRP.Orchestration.M2.dot, toVec, pow_two]


/-- The radial second moment in the `sqEuclid` notation used for the diagrams. -/
theorem gyrationMoment_eq_sqEuclid_tsum (M : SourceModelData) (r : ℝ) :
    M2.gyrationMoment M r =
      ∑' x, ENNReal.ofReal (sqEuclid x) * M.cutTwoPointE r 0 x := by
  rw [M2.gyrationMoment_eq_tsum]
  apply tsum_congr; intro x
  rw [← sqEuclid_eq_dot_self]
  rfl

/-- Exact factorization of the shifted branch.  The substitution is `u = x-a`;
translation invariance turns `τ_r(a,x)` into `τ_r(0,u)`, after which the
spatial moment, the cutoff open triangle, and the remaining free row separate. -/
theorem secondShiftFiveArm_eq_gyration_mul_moment_mul_cutTriangleSum
    (M : SourceModelData) (r : ℝ) :
    secondShiftFiveArm M r = M2.gyrationMoment M r *
      (M.cutMoment 1 r * ∑' y,
        if y ∈ M.ball r then E1Sign.cutTriangleNabla M r y else 0) := by
  rw [secondShiftFiveArm, weightedFiveArm_eq_computational]
  let f : M.V → M.V → M.V → M.V → M.V → ℝ≥0∞ := fun y a b u z =>
    if y ∈ M.ball r then
      ENNReal.ofReal (sqEuclid u) * M.cutTwoPointE r 0 a * M.cutTwoPointE r 0 u *
        M.cutTwoPointE r a b * M.cutTwoPointE r b y * M.cutTwoPointE r b z
    else 0
  calc
    (∑' y, ∑' a, ∑' b, ∑' x, ∑' z,
        if y ∈ M.ball r then
          ENNReal.ofReal (sqEuclid (x - a)) * M.cutTwoPointE r 0 a *
            M.cutTwoPointE r a x * M.cutTwoPointE r a b * M.cutTwoPointE r b y *
              M.cutTwoPointE r b z else 0) =
        ∑' y, ∑' a, ∑' b, ∑' u, ∑' z, f y a b u z := by
      apply tsum_congr; intro y
      apply tsum_congr; intro a
      apply tsum_congr; intro b
      rw [← Equiv.tsum_eq (Equiv.addRight a) (fun x => ∑' z,
        if y ∈ M.ball r then
          ENNReal.ofReal (sqEuclid (x - a)) * M.cutTwoPointE r 0 a *
            M.cutTwoPointE r a x * M.cutTwoPointE r a b * M.cutTwoPointE r b y *
              M.cutTwoPointE r b z else 0)]
      apply tsum_congr; intro u
      apply tsum_congr; intro z
      by_cases hy : y ∈ M.ball r
      · simp only [hy, ite_true, f]
        change ENNReal.ofReal (sqEuclid (u + a - a)) * M.cutTwoPointE r 0 a *
            M.cutTwoPointE r a (u + a) * M.cutTwoPointE r a b * M.cutTwoPointE r b y *
              M.cutTwoPointE r b z = _
        rw [cutoffTwoPointE_eq_sub M r a (u + a)]
        simp only [add_sub_cancel_right]
      · simp [hy, f]
    _ = ∑' y, ∑' a, ∑' u, ∑' b, ∑' z, f y a b u z := by
      apply tsum_congr; intro y
      apply tsum_congr; intro a
      exact ENNReal.tsum_comm
    _ = ∑' y, ∑' u, ∑' a, ∑' b, ∑' z, f y a b u z := by
      apply tsum_congr; intro y
      exact ENNReal.tsum_comm
    _ = ∑' u, ∑' y, ∑' a, ∑' b, ∑' z, f y a b u z := ENNReal.tsum_comm
    _ = ∑' u, ∑' y, ∑' a, ∑' b,
        if y ∈ M.ball r then
          (ENNReal.ofReal (sqEuclid u) * M.cutTwoPointE r 0 u) *
            M.cutTwoPointE r 0 a * M.cutTwoPointE r a b * M.cutTwoPointE r b y *
              M.cutMoment 1 r
        else 0 := by
      apply tsum_congr; intro u
      apply tsum_congr; intro y
      apply tsum_congr; intro a
      apply tsum_congr; intro b
      by_cases hy : y ∈ M.ball r
      · simp only [hy, ite_true, f]
        calc
          (∑' z, ENNReal.ofReal (sqEuclid u) * M.cutTwoPointE r 0 a *
              M.cutTwoPointE r 0 u * M.cutTwoPointE r a b * M.cutTwoPointE r b y *
                M.cutTwoPointE r b z) =
              ∑' z, (ENNReal.ofReal (sqEuclid u) * M.cutTwoPointE r 0 u *
                M.cutTwoPointE r 0 a * M.cutTwoPointE r a b * M.cutTwoPointE r b y) *
                  M.cutTwoPointE r b z := by
            apply tsum_congr; intro z
            ring
          _ = _ := by rw [ENNReal.tsum_mul_left, cutTwoPoint_row]
      · simp [hy, f]
    _ = M2.gyrationMoment M r *
        (M.cutMoment 1 r * ∑' y,
          if y ∈ M.ball r then E1Sign.cutTriangleNabla M r y else 0) := by
      rw [gyrationMoment_eq_sqEuclid_tsum, ← ENNReal.tsum_mul_right]
      apply tsum_congr; intro u
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      apply tsum_congr; intro y
      by_cases hy : y ∈ M.ball r
      · simp only [hy, ite_true]
        unfold E1Sign.cutTriangleNabla
        simp_rw [E1Sign.cutTau_eq_cutTwoPointE]
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        apply tsum_congr; intro a
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        apply tsum_congr; intro b
        ring
      · simp [hy]


/-- The cutoff triangle sum is dominated by the uncut source-ball sum. -/
theorem secondShiftFiveArm_le_gyration_mul_moment_mul_uncutBall
    (M : SourceModelData) (r : ℝ) :
    secondShiftFiveArm M r ≤ M2.gyrationMoment M r *
      (M.cutMoment 1 r * BallAverage.ballSum M (BallAverage.openTriangleNabla M) r) := by
  rw [secondShiftFiveArm_eq_gyration_mul_moment_mul_cutTriangleSum]
  gcongr
  rw [BallAverage.ballSum]
  apply ENNReal.tsum_le_tsum; intro y
  by_cases hy : y ∈ M.ball r
  · simp only [hy, ite_true, Set.indicator_of_mem]
    exact E1Sign.cutTriangleNabla_le_openTriangleNabla M r y
  · simp [hy]

/-- I.5.12 bounds the source-ball sum needed by the `a`-weighted branch. -/
theorem triangleSum_le_of_weightedTriangles
    (M : SourceModelData) {K : ℝ}
    (hw : ∀ r : ℝ, 2 ≤ r → ∀ z : M.V, z ∈ M.ball r →
      (weightedTriangleX M r z ≤ ENNReal.ofReal (K * regimeEnvelope M r)) ∧ 
      (shiftedWeightedTriangleX M r z ≤ ENNReal.ofReal (K * regimeEnvelope M r)))
    {r : ℝ} (hr : 2 ≤ r) :
    (∑' y, if y ∈ M.ball r then weightedTriangleX M r y else 0) ≤
      (M.ball r).ncard * ENNReal.ofReal (K * regimeEnvelope M r) := by
  calc
    (∑' y, if y ∈ M.ball r then weightedTriangleX M r y else 0) ≤
        ∑' y, if y ∈ M.ball r then ENNReal.ofReal (K * regimeEnvelope M r) else 0 := by
      apply ENNReal.tsum_le_tsum; intro y
      by_cases hy : y ∈ M.ball r
      · simpa only [hy, ite_true] using (hw r hr y hy).1
      · simp [hy]
    _ = _ := tsum_ball_const M r _

/-- The pure polynomial contribution to the second five-arm estimate. -/
theorem exists_secondOriginFiveArm_error_bound
    (M : SourceModelData) (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
      secondOriginFiveArm M r ≤ ENNReal.ofReal
        (C * (r ^ ((M.d : ℝ) + 3 * M.α) * (Real.log r) ^ (-2 : ℝ))) := by
  have hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) := by
    simpa only [SourceModelData.cutMassReal] using
      tendsto_cutMassReal_ratio_of_HD23 M hreg hsub htop
  obtain ⟨K, hK, hw⟩ := I512.lemma_I_5_12_of_asymptotic M hreg hP
  obtain ⟨A, hA, hmoment⟩ := I512.exists_cutMoment_one_le_ofReal_of_asymptotic M hP
  obtain ⟨B, hB, hball⟩ := M2I215.exists_ball_ncard_le M
  let C : ℝ := K * A ^ 2 * B
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1),
    eventually_regimeEnvelope_le_mul_log_neg_two M hreg] with r hr hE
  have hr2 : 2 ≤ r := by linarith [Real.exp_one_gt_two]
  have hr0 : 0 < r := by linarith
  have hcore := triangleSum_le_of_weightedTriangles M
    (fun s hs z hz => by simpa only [regimeEnvelope] using hw s hs z hz) hr2
  have hm := hmoment r hr2
  have hb : ((M.ball r).ncard : ℝ) ≤ B * r ^ (M.d : ℝ) := by
    have h := hball r (by linarith)
    simpa only [Real.rpow_natCast] using h
  have hE0 := regimeEnvelope_nonneg M hr2
  have hαpow0 : 0 ≤ r ^ M.α := Real.rpow_nonneg hr0.le M.α
  have hDpow0 : 0 ≤ r ^ (M.d : ℝ) := Real.rpow_nonneg hr0.le (M.d : ℝ)
  have hinner : ((M.ball r).ncard : ℝ) * (K * regimeEnvelope M r) ≤
      (B * r ^ (M.d : ℝ)) * (K * (r ^ M.α * (Real.log r) ^ (-2 : ℝ))) := by
    calc
      ((M.ball r).ncard : ℝ) * (K * regimeEnvelope M r) ≤
          (B * r ^ (M.d : ℝ)) * (K * regimeEnvelope M r) :=
        mul_le_mul_of_nonneg_right hb (mul_nonneg hK.le hE0)
      _ ≤ (B * r ^ (M.d : ℝ)) * (K * (r ^ M.α * (Real.log r) ^ (-2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hK.le)
          (mul_nonneg hB.le hDpow0)
  have hpow : r ^ ((M.d : ℝ) + 3 * M.α) = r ^ (M.d : ℝ) * (r ^ M.α) ^ 3 := by
    calc
      r ^ ((M.d : ℝ) + 3 * M.α) = r ^ (M.d : ℝ) * r ^ (3 * M.α) :=
        Real.rpow_add hr0 _ _
      _ = r ^ (M.d : ℝ) * (r ^ M.α) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
        congr 2
        ring
  calc
    secondOriginFiveArm M r = (M.cutMoment 1 r) ^ 2 *
        ∑' y, if y ∈ M.ball r then weightedTriangleX M r y else 0 :=
      secondOriginFiveArm_eq_moment_sq_mul_triangleSum M r
    _ ≤ (ENNReal.ofReal (A * r ^ M.α)) ^ 2 *
        ((M.ball r).ncard * ENNReal.ofReal (K * regimeEnvelope M r)) :=
      mul_le_mul' (pow_le_pow_left' hm 2) hcore
    _ = ENNReal.ofReal ((A * r ^ M.α) ^ 2 *
        (((M.ball r).ncard : ℝ) * (K * regimeEnvelope M r))) := by
      rw [ENNReal.ofReal_mul (sq_nonneg _),
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_pow (mul_nonneg hA.le hαpow0),
        ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((A * r ^ M.α) ^ 2 *
        ((B * r ^ (M.d : ℝ)) * (K * (r ^ M.α * (Real.log r) ^ (-2 : ℝ))))) := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left hinner (sq_nonneg _)
    _ = ENNReal.ofReal
        (C * (r ^ ((M.d : ℝ) + 3 * M.α) * (Real.log r) ^ (-2 : ℝ))) := by
      congr 1
      dsimp [C]
      rw [hpow]
      ring


/-- Finite-sum representation of the uncut triangle ball sum, using the literal
uncut open-triangle diagram. -/
theorem ballSum_openTriangle_eq_finset (M : SourceModelData) (r : ℝ) :
    BallAverage.ballSum M (BallAverage.openTriangleNabla M) r =
      ∑ y ∈ (M.finite_ball r).toFinset,
        TriTail.openTriangle M.kernel M.kernel_nonneg M.betaCrit 0 y := by
  rw [BallAverage.ballSum]
  have hzero : ∀ y ∉ (M.finite_ball r).toFinset,
      (M.ball r).indicator (BallAverage.openTriangleNabla M) y = 0 := by
    intro y hy
    exact Set.indicator_of_notMem (fun hc => hy ((M.finite_ball r).mem_toFinset.mpr hc)) _
  rw [tsum_eq_sum hzero]
  apply Finset.sum_congr rfl
  intro y hy
  have hmem : y ∈ M.ball r := (M.finite_ball r).mem_toFinset.mp hy
  simp only [Set.indicator_of_mem hmem]
  exact CutoffDefect.openTriangleNabla_eq_openTriangle M y

/-- A source-ball point has lattice sup norm at most `r / srcLowerUnit`. -/
theorem norm_le_radius_div_srcLowerUnit (M : SourceModelData) {r : ℝ} {y : M.V}
    (hy : y ∈ M.ball r) : ‖y‖ ≤ r / CriticalLRPConv.srcLowerUnit M.S := by
  have hc : 0 < CriticalLRPConv.srcLowerUnit M.S :=
    CriticalLRPConv.srcLowerUnit_pos M.S M.hd
  have hlow := CriticalLRPConv.srcLowerUnit_mul_linfNorm_le M.S M.hd y
  rw [← coe_norm_eq_linfNorm] at hlow
  have hle : CriticalLRPConv.srcLowerUnit M.S * ‖y‖ ≤ r := hlow.trans hy
  exact (le_div_iff₀ hc).2 (by simpa only [mul_comm] using hle)

/-- Quantitative Case-2 ball sum for the uncut open triangle. -/
theorem exists_openTriangle_ballSum_case2 (M : SourceModelData) (h2 : M.Case2HD) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 2 ≤ r →
      BallAverage.ballSum M (BallAverage.openTriangleNabla M) r ≤
        ENNReal.ofReal (C * r ^ (6 : ℝ)) := by
  obtain ⟨C, hC, hHD⟩ := M.exists_one_le_twoPoint_bound_of_case2HD h2
  have hd6 : 6 < M.d := h2.1
  let c : ℝ := CriticalLRPConv.srcLowerUnit M.S
  let C' : ℝ := C * c ^ (-((M.d : ℝ) - 2))
  have hc : 0 < c := CriticalLRPConv.srcLowerUnit_pos M.S M.hd
  have hc1 : c ≤ 1 := CriticalLRPConv.srcLowerUnit_le_one M.S
  have hC' : 1 ≤ C' := by
    have hpow := M.one_le_srcLowerUnit_rpow (show 2 < M.d by omega)
    dsimp [C', c]
    nlinarith
  have hHDsup : ∀ z : M.V, z ≠ 0 →
      twoPointFunction M.kernel M.kernel_nonneg M.betaCrit 0 z ≤
        ENNReal.ofReal (C' * ‖z‖ ^ (-(M.d : ℝ) + 2)) := by
    intro z hz
    exact M.HD_to_supNorm h2.1 hC hHD z hz
  let K : ℝ := HD.case2Const M.d C'
  have hK : 0 ≤ K := HD.case2Const_nonneg h2.1 hC'
  have hpoint : ∀ y : M.V,
      TriTail.openTriangle M.kernel M.kernel_nonneg M.betaCrit 0 y ≤
        ENNReal.ofReal (K * CriticalLRPConv.Wt ((M.d : ℝ) - 6) 0 ‖y‖) := by
    intro y
    exact HD.openTriangle_le_ofReal_wt M.kernel_shift h2.1 hC' hHDsup y
  have hB : 0 ≤ CriticalLRPConv.ballShellConst M.d 6 0 :=
    CriticalLRPConv.ballShellConst_nonneg (by norm_num)
      (by exact_mod_cast hd6.le) (by norm_num)
  let D : ℝ := K * CriticalLRPConv.ballShellConst M.d 6 0 * (1 + 1 / c) ^ (6 : ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D + 1, by positivity, fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  let R : ℝ := r / c
  have hR : 0 ≤ R := div_nonneg hr0.le hc.le
  have hrad : ∀ y ∈ (M.finite_ball r).toFinset, ‖y‖ ≤ R := by
    intro y hy
    exact norm_le_radius_div_srcLowerUnit M ((M.finite_ball r).mem_toFinset.mp hy)
  have hshell0 := CriticalLRPConv.ball_shell_bound_latticeInt M.d
    (a := (6 : ℝ)) (c := (0 : ℝ)) (S := R) (by norm_num)
    (by exact_mod_cast hd6) (by norm_num) hR hrad
  have hshell : (∑ y ∈ (M.finite_ball r).toFinset,
      CriticalLRPConv.Wt ((M.d : ℝ) - 6) 0 ‖y‖) ≤
      CriticalLRPConv.ballShellConst M.d 6 0 * (1 + R) ^ (6 : ℝ) := by
    simpa only [CriticalLRPConv.ballShellConst, neg_zero, Real.rpow_zero, mul_one] using hshell0
  have hbase : 1 + R ≤ (1 + 1 / c) * r := by
    have hR' : R = (1 / c) * r := by dsimp [R]; ring
    rw [hR']
    calc
      1 + (1 / c) * r ≤ r + (1 / c) * r := by linarith
      _ = (1 + 1 / c) * r := by ring
  have hpowR : (1 + R) ^ (6 : ℝ) ≤ (1 + 1 / c) ^ (6 : ℝ) * r ^ (6 : ℝ) := by
    rw [← Real.mul_rpow (by positivity : (0 : ℝ) ≤ 1 + 1 / c) hr0.le]
    exact Real.rpow_le_rpow (by positivity) hbase (by norm_num)
  have hreal : (∑ y ∈ (M.finite_ball r).toFinset, K *
      CriticalLRPConv.Wt ((M.d : ℝ) - 6) 0 ‖y‖) ≤ (D + 1) * r ^ (6 : ℝ) := by
    calc
      (∑ y ∈ (M.finite_ball r).toFinset, K * CriticalLRPConv.Wt ((M.d : ℝ) - 6) 0 ‖y‖) =
          K * ∑ y ∈ (M.finite_ball r).toFinset,
            CriticalLRPConv.Wt ((M.d : ℝ) - 6) 0 ‖y‖ := by rw [Finset.mul_sum]
      _ ≤ K * (CriticalLRPConv.ballShellConst M.d 6 0 * (1 + R) ^ (6 : ℝ)) :=
        mul_le_mul_of_nonneg_left hshell hK
      _ ≤ K * (CriticalLRPConv.ballShellConst M.d 6 0 *
          ((1 + 1 / c) ^ (6 : ℝ) * r ^ (6 : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hK
        exact mul_le_mul_of_nonneg_left hpowR hB
      _ = D * r ^ (6 : ℝ) := by dsimp [D]; ring
      _ ≤ (D + 1) * r ^ (6 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hr0.le _)
  calc
    BallAverage.ballSum M (BallAverage.openTriangleNabla M) r =
        ∑ y ∈ (M.finite_ball r).toFinset,
          TriTail.openTriangle M.kernel M.kernel_nonneg M.betaCrit 0 y :=
      ballSum_openTriangle_eq_finset M r
    _ ≤ ∑ y ∈ (M.finite_ball r).toFinset,
        ENNReal.ofReal (K * CriticalLRPConv.Wt ((M.d : ℝ) - 6) 0 ‖y‖) :=
      Finset.sum_le_sum fun y _ => hpoint y
    _ = ENNReal.ofReal (∑ y ∈ (M.finite_ball r).toFinset,
        K * CriticalLRPConv.Wt ((M.d : ℝ) - 6) 0 ‖y‖) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro y _
      exact mul_nonneg hK (CriticalLRPConv.Wt_nonneg (norm_nonneg y))
    _ ≤ ENNReal.ofReal ((D + 1) * r ^ (6 : ℝ)) := ENNReal.ofReal_le_ofReal hreal


/-- Dimension-specialised form of the Case-3 open-triangle estimate. -/
theorem openTriangle_le_ofReal_wt_case3_of_eq_six {d : ℕ} (hd : d = 6)
    {J : Sym2 (Fin d → ℤ) → ℝ} {hJ : ∀ e : Sym2 (Fin d → ℤ), 0 ≤ J e} {β : ℝ≥0}
    (hJinv : ∀ (a : Fin d → ℤ) (e : Sym2 (Fin d → ℤ)),
      J (Sym2.map (fun x => x + a) e) = J e)
    {C : ℝ} (hC : 0 ≤ C)
    (hHD : ∀ z : Fin d → ℤ, 2 ≤ ‖z‖ →
      twoPointFunction J hJ β 0 z ≤
        ENNReal.ofReal (C * ‖z‖ ^ (-(d : ℝ) + 2) * (Real.log ‖z‖)⁻¹))
    (x : Fin d → ℤ) :
    TriTail.openTriangle J hJ β 0 x ≤
      ENNReal.ofReal (HD.Case3.case3Conv3ConstShell C * CriticalLRPConv.Wt 0 2 ‖x‖) := by
  subst d
  exact HD.openTriangle_le_ofReal_wt_case3Shell hJinv hC hHD x

/-- The elementary weight conversion used by the Case-3 ball-shell sum. -/
theorem Wt_zero_two_eq_one_add_mul_Wt_one_two {t : ℝ} (ht : 0 ≤ t) :
    CriticalLRPConv.Wt 0 2 t =
      (1 + t) * CriticalLRPConv.Wt 1 2 t := by
  have hp : 0 < 1 + t := by linarith
  have hcancel : (1 + t) ^ (1 : ℝ) * (1 + t) ^ (-1 : ℝ) = 1 := by
    rw [← Real.rpow_add hp]
    simp
  calc
    CriticalLRPConv.Wt 0 2 t = CriticalLRPConv.LamR t ^ (-2 : ℝ) := by
      simp [CriticalLRPConv.Wt]
    _ = ((1 + t) ^ (1 : ℝ) * (1 + t) ^ (-1 : ℝ)) *
        CriticalLRPConv.LamR t ^ (-2 : ℝ) := by rw [hcancel, one_mul]
    _ = (1 + t) * CriticalLRPConv.Wt 1 2 t := by
      simp only [CriticalLRPConv.Wt, Real.rpow_one]
      ring

/-- Quantitative Case-3 ball sum for the uncut open triangle. -/
theorem exists_openTriangle_ballSum_case3 (M : SourceModelData) (h3 : M.Case3HD) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 2 ≤ r →
      BallAverage.ballSum M (BallAverage.openTriangleNabla M) r ≤
        ENNReal.ofReal (C * (r ^ (6 : ℝ) * (Real.log r) ^ (-2 : ℝ))) := by
  rcases h3 with ⟨hd6, _hα2, C, hC, hHD⟩
  have hd2 : 2 < M.d := by omega
  have hHDsup : ∀ z : M.V, 2 ≤ ‖z‖ →
      twoPointFunction M.kernel M.kernel_nonneg M.betaCrit 0 z ≤
        ENNReal.ofReal (case3SrcConst M.d C M.S * ‖z‖ ^ (-(M.d : ℝ) + 2) *
          (Real.log ‖z‖)⁻¹) := fun z hz => HD3_to_supNorm hd2 hC hHD hz
  let K : ℝ := HD.Case3.case3Conv3ConstShell (case3SrcConst M.d C M.S)
  have hK : 0 ≤ K := HD.Case3.case3Conv3ConstShell_nonneg
    (case3SrcConst_pos M.d C M.S).le
  have hpoint : ∀ y : M.V,
      TriTail.openTriangle M.kernel M.kernel_nonneg M.betaCrit 0 y ≤
        ENNReal.ofReal (K * CriticalLRPConv.Wt 0 2 ‖y‖) := by
    intro y
    exact openTriangle_le_ofReal_wt_case3_of_eq_six hd6 M.kernel_shift
      (case3SrcConst_pos M.d C M.S).le hHDsup y
  let c : ℝ := CriticalLRPConv.srcLowerUnit M.S
  have hc : 0 < c := CriticalLRPConv.srcLowerUnit_pos M.S M.hd
  have hc1 : c ≤ 1 := CriticalLRPConv.srcLowerUnit_le_one M.S
  have hB : 0 ≤ CriticalLRPConv.ballShellConst 6 5 2 :=
    CriticalLRPConv.ballShellConst_nonneg (by norm_num) (by norm_num) (by norm_num)
  let D : ℝ := K * CriticalLRPConv.ballShellConst 6 5 2 * (1 + 1 / c) ^ (6 : ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D + 1, by positivity, fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  let R : ℝ := r / c
  have hR : 0 ≤ R := div_nonneg hr0.le hc.le
  have hrad : ∀ y ∈ (M.finite_ball r).toFinset, ‖y‖ ≤ R := by
    intro y hy
    exact norm_le_radius_div_srcLowerUnit M ((M.finite_ball r).mem_toFinset.mp hy)
  have hweight : ∀ y ∈ (M.finite_ball r).toFinset,
      CriticalLRPConv.Wt 0 2 ‖y‖ ≤ (1 + R) * CriticalLRPConv.Wt 1 2 ‖y‖ := by
    intro y hy
    rw [Wt_zero_two_eq_one_add_mul_Wt_one_two (norm_nonneg y)]
    exact mul_le_mul_of_nonneg_right (by linarith [hrad y hy])
      (CriticalLRPConv.Wt_nonneg (norm_nonneg y))
  have hshell0 := CriticalLRPConv.ball_shell_bound_latticeInt M.d
    (a := (5 : ℝ)) (c := (2 : ℝ)) (S := R) (by norm_num)
    (by exact_mod_cast (show 5 < M.d by omega)) (by norm_num) hR hrad
  have hshell : (∑ y ∈ (M.finite_ball r).toFinset,
      CriticalLRPConv.Wt 1 2 ‖y‖) ≤
      CriticalLRPConv.ballShellConst 6 5 2 * ((1 + R) ^ (5 : ℝ) *
        CriticalLRPConv.LamR R ^ (-2 : ℝ)) := by
    simpa only [CriticalLRPConv.ballShellConst, hd6, Nat.cast_ofNat,
      show (6 : ℝ) - 5 = 1 by norm_num] using hshell0
  have hsum : (∑ y ∈ (M.finite_ball r).toFinset, CriticalLRPConv.Wt 0 2 ‖y‖) ≤
      CriticalLRPConv.ballShellConst 6 5 2 * ((1 + R) ^ (6 : ℝ) *
        CriticalLRPConv.LamR R ^ (-2 : ℝ)) := by
    calc
      (∑ y ∈ (M.finite_ball r).toFinset, CriticalLRPConv.Wt 0 2 ‖y‖) ≤
          ∑ y ∈ (M.finite_ball r).toFinset,
            (1 + R) * CriticalLRPConv.Wt 1 2 ‖y‖ := Finset.sum_le_sum hweight
      _ = (1 + R) * ∑ y ∈ (M.finite_ball r).toFinset,
          CriticalLRPConv.Wt 1 2 ‖y‖ := by rw [Finset.mul_sum]
      _ ≤ (1 + R) * (CriticalLRPConv.ballShellConst 6 5 2 *
          ((1 + R) ^ (5 : ℝ) * CriticalLRPConv.LamR R ^ (-2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hshell (by positivity)
      _ = CriticalLRPConv.ballShellConst 6 5 2 * ((1 + R) ^ (6 : ℝ) *
          CriticalLRPConv.LamR R ^ (-2 : ℝ)) := by
        rw [show (6 : ℝ) = 1 + 5 by norm_num, Real.rpow_add (by positivity),
          Real.rpow_one]
        ring
  have hcinv : 1 ≤ 1 / c := (one_le_div₀ hc).2 hc1
  have hbase : 1 + R ≤ (1 + 1 / c) * r := by
    have hR' : R = (1 / c) * r := by dsimp [R]; ring
    rw [hR']
    calc
      1 + (1 / c) * r ≤ r + (1 / c) * r := by linarith
      _ = (1 + 1 / c) * r := by ring
  have hpowR : (1 + R) ^ (6 : ℝ) ≤ (1 + 1 / c) ^ (6 : ℝ) * r ^ (6 : ℝ) := by
    rw [← Real.mul_rpow (by positivity : (0 : ℝ) ≤ 1 + 1 / c) hr0.le]
    exact Real.rpow_le_rpow (by positivity) hbase (by norm_num)
  have hrR : r ≤ R := by
    apply (le_div_iff₀ hc).2
    calc
      r * c ≤ r * 1 := mul_le_mul_of_nonneg_left hc1 hr0.le
      _ = r := mul_one r
  have hlog : Real.log r ≤ CriticalLRPConv.LamR R := by
    unfold CriticalLRPConv.LamR
    exact Real.log_le_log hr0 (by linarith)
  have hlogpow : CriticalLRPConv.LamR R ^ (-2 : ℝ) ≤ (Real.log r) ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (Real.log_pos (by linarith)) hlog (by norm_num)
  have hscaled : (∑ y ∈ (M.finite_ball r).toFinset,
      CriticalLRPConv.Wt 0 2 ‖y‖) ≤
      CriticalLRPConv.ballShellConst 6 5 2 *
        (((1 + 1 / c) ^ (6 : ℝ) * r ^ (6 : ℝ)) * (Real.log r) ^ (-2 : ℝ)) := by
    calc
      (∑ y ∈ (M.finite_ball r).toFinset, CriticalLRPConv.Wt 0 2 ‖y‖) ≤
          CriticalLRPConv.ballShellConst 6 5 2 * ((1 + R) ^ (6 : ℝ) *
            CriticalLRPConv.LamR R ^ (-2 : ℝ)) := hsum
      _ ≤ CriticalLRPConv.ballShellConst 6 5 2 *
          (((1 + 1 / c) ^ (6 : ℝ) * r ^ (6 : ℝ)) * (Real.log r) ^ (-2 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hB
        exact mul_le_mul hpowR hlogpow
          (Real.rpow_nonneg (CriticalLRPConv.LamR_nonneg hR) _)
          (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hr0.le _))
  have hreal : (∑ y ∈ (M.finite_ball r).toFinset, K * CriticalLRPConv.Wt 0 2 ‖y‖) ≤
      (D + 1) * (r ^ (6 : ℝ) * (Real.log r) ^ (-2 : ℝ)) := by
    calc
      (∑ y ∈ (M.finite_ball r).toFinset, K * CriticalLRPConv.Wt 0 2 ‖y‖) =
          K * ∑ y ∈ (M.finite_ball r).toFinset, CriticalLRPConv.Wt 0 2 ‖y‖ := by
        rw [Finset.mul_sum]
      _ ≤ K * (CriticalLRPConv.ballShellConst 6 5 2 *
          (((1 + 1 / c) ^ (6 : ℝ) * r ^ (6 : ℝ)) * (Real.log r) ^ (-2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hscaled hK
      _ = D * (r ^ (6 : ℝ) * (Real.log r) ^ (-2 : ℝ)) := by dsimp [D]; ring
      _ ≤ (D + 1) * (r ^ (6 : ℝ) * (Real.log r) ^ (-2 : ℝ)) := by
        apply mul_le_mul_of_nonneg_right (by linarith)
        exact mul_nonneg (Real.rpow_nonneg hr0.le _)
          (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  calc
    BallAverage.ballSum M (BallAverage.openTriangleNabla M) r =
        ∑ y ∈ (M.finite_ball r).toFinset,
          TriTail.openTriangle M.kernel M.kernel_nonneg M.betaCrit 0 y :=
      ballSum_openTriangle_eq_finset M r
    _ ≤ ∑ y ∈ (M.finite_ball r).toFinset,
        ENNReal.ofReal (K * CriticalLRPConv.Wt 0 2 ‖y‖) :=
      Finset.sum_le_sum fun y _ => hpoint y
    _ = ENNReal.ofReal (∑ y ∈ (M.finite_ball r).toFinset,
        K * CriticalLRPConv.Wt 0 2 ‖y‖) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro y _
      exact mul_nonneg hK (CriticalLRPConv.Wt_nonneg (norm_nonneg y))
    _ ≤ ENNReal.ofReal ((D + 1) * (r ^ (6 : ℝ) * (Real.log r) ^ (-2 : ℝ))) :=
      ENNReal.ofReal_le_ofReal hreal

end PercLib.CriticalLRP.Orchestration.I513
