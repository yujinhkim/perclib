module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.I512.Main
public import PercLib.CriticalLRP.Tightness.I215

/-!
# The first squared-displacement five-arm error of Lemma I.5.13

The definitions below use the actual infinite-volume, loop-safe cutoff law of an
arbitrary normalized `SourceModelData`. No finite-window law or replacement
kernel is used.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal BigOperators Topology

namespace PercLib.CriticalLRP.Orchestration.I513

open PercLib.CriticalLRP Orchestration CriticalLRPConv
open I512

attribute [local instance] Classical.propDecidable

/-- The source's first five-arm error, with the free arms ordered last only to
make Tonelli evaluation explicit. Since every summand is nonnegative, this is
the same iterated sum as the unordered fivefold sum on p. 66. -/
noncomputable def firstFiveArm (M : SourceModelData) (r : ℝ) : ℝ≥0∞ :=
  ∑' y, ∑' a, ∑' b, ∑' x, ∑' z,
    if y ∈ M.ball r then
      ENNReal.ofReal (sqEuclid y) * M.cutTwoPointE r 0 a * M.cutTwoPointE r a x *
        M.cutTwoPointE r a b * M.cutTwoPointE r b y * M.cutTwoPointE r b z
    else 0

/-- The three-leg core left after summing the two free arms. -/
noncomputable def firstThreeLegCore (M : SourceModelData) (r : ℝ) : ℝ≥0∞ :=
  ∑' y, ∑' a, ∑' b,
    if y ∈ M.ball r then
      ENNReal.ofReal (sqEuclid y) * M.cutTwoPointE r 0 a * M.cutTwoPointE r a b *
        M.cutTwoPointE r b y
    else 0

/-- The piecewise envelope supplied by Lemma I.5.12. -/
noncomputable def regimeEnvelope (M : SourceModelData) (r : ℝ) : ℝ :=
  if 8 < M.d then 1 else if M.d = 8 then Real.log r else
    if M.d = 7 then r ^ (M.α / 2) else r ^ M.α * (Real.log r) ^ (-2 : ℝ)

/-- Every cutoff row sum is the origin's first moment. -/
theorem cutTwoPoint_row (M : SourceModelData) (r : ℝ) (x : M.V) :
    (∑' y, M.cutTwoPointE r x y) = M.cutMoment 1 r := by
  rw [M.tsum_cutTwoPointE_eq_cutMassAt, M.cutMassAt_eq_zero,
    M.cutMassAt_zero_eq_cutMoment]

/-- Exact evaluation of the two free arms in the first error. -/
theorem firstFiveArm_eq_moment_sq_mul_core (M : SourceModelData) (r : ℝ) :
    firstFiveArm M r = (M.cutMoment 1 r) ^ 2 * firstThreeLegCore M r := by
  unfold firstFiveArm firstThreeLegCore
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro y
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro a
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro b
  by_cases hy : y ∈ M.ball r
  · simp only [hy, ite_true]
    calc
      (∑' x, ∑' z, ENNReal.ofReal (sqEuclid y) * M.cutTwoPointE r 0 a *
          M.cutTwoPointE r a x * M.cutTwoPointE r a b * M.cutTwoPointE r b y *
            M.cutTwoPointE r b z) =
          ∑' x, ((ENNReal.ofReal (sqEuclid y) * M.cutTwoPointE r 0 a *
            M.cutTwoPointE r a b * M.cutTwoPointE r b y) * M.cutTwoPointE r a x) *
              M.cutMoment 1 r := by
            apply tsum_congr
            intro x
            calc
              (∑' z, ENNReal.ofReal (sqEuclid y) * M.cutTwoPointE r 0 a *
                  M.cutTwoPointE r a x * M.cutTwoPointE r a b *
                    M.cutTwoPointE r b y * M.cutTwoPointE r b z) =
                  ∑' z, ((ENNReal.ofReal (sqEuclid y) * M.cutTwoPointE r 0 a *
                    M.cutTwoPointE r a b * M.cutTwoPointE r b y) *
                      M.cutTwoPointE r a x) * M.cutTwoPointE r b z := by
                    apply tsum_congr
                    intro z
                    ring
              _ = _ := by rw [ENNReal.tsum_mul_left, cutTwoPoint_row]
      _ = (ENNReal.ofReal (sqEuclid y) * M.cutTwoPointE r 0 a *
          M.cutTwoPointE r a b * M.cutTwoPointE r b y) *
            (M.cutMoment 1 r * M.cutMoment 1 r) := by
            rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, cutTwoPoint_row]
            ring
      _ = (M.cutMoment 1 r * M.cutMoment 1 r) *
          (ENNReal.ofReal (sqEuclid y) * M.cutTwoPointE r 0 a *
            M.cutTwoPointE r a b * M.cutTwoPointE r b y) := by ring
      _ = (M.cutMoment 1 r) ^ 2 *
          (ENNReal.ofReal (sqEuclid y) * M.cutTwoPointE r 0 a *
            M.cutTwoPointE r a b * M.cutTwoPointE r b y) := by rw [pow_two]
  · simp [hy]

/-- The definition is the literal source-order fivefold sum, by Tonelli. -/
theorem firstFiveArm_eq_source_order (M : SourceModelData) (r : ℝ) :
    firstFiveArm M r = ∑' x, ∑' z, ∑' a, ∑' b, ∑' y,
      if y ∈ M.ball r then
        ENNReal.ofReal (sqEuclid y) * M.cutTwoPointE r 0 a * M.cutTwoPointE r a x *
          M.cutTwoPointE r a b * M.cutTwoPointE r b y * M.cutTwoPointE r b z
      else 0 := by
  let f : M.V → M.V → M.V → M.V → M.V → ℝ≥0∞ := fun y a b x z =>
    if y ∈ M.ball r then
      ENNReal.ofReal (sqEuclid y) * M.cutTwoPointE r 0 a * M.cutTwoPointE r a x *
        M.cutTwoPointE r a b * M.cutTwoPointE r b y * M.cutTwoPointE r b z
    else 0
  change (∑' y, ∑' a, ∑' b, ∑' x, ∑' z, f y a b x z) =
    ∑' x, ∑' z, ∑' a, ∑' b, ∑' y, f y a b x z
  symm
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

/-- Squared Euclidean length is nonnegative. -/
theorem sqEuclid_nonneg {d : ℕ} (x : Fin d → ℤ) : 0 ≤ sqEuclid x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The squared-length three-term inequality used in the paper. -/
theorem sqEuclid_le_three_terms {d : ℕ} (y a b : Fin d → ℤ) :
    sqEuclid y ≤ 3 * (sqEuclid a + sqEuclid (b - a) + sqEuclid (y - b)) := by
  have hcoord : ∀ i : Fin d,
      ((y i : ℝ) ^ 2) ≤ 3 * ((a i : ℝ) ^ 2 + (((b - a) i : ℝ) ^ 2) +
        (((y - b) i : ℝ) ^ 2)) := by
    intro i
    simp only [Pi.sub_apply, Int.cast_sub]
    nlinarith [sq_nonneg ((a i : ℝ) - ((b i : ℝ) - (a i : ℝ))),
      sq_nonneg ((a i : ℝ) - ((y i : ℝ) - (b i : ℝ))),
      sq_nonneg (((b i : ℝ) - (a i : ℝ)) - ((y i : ℝ) - (b i : ℝ)))]
  unfold sqEuclid
  calc
    (∑ i, (y i : ℝ) ^ 2) ≤
        ∑ i, 3 * ((a i : ℝ) ^ 2 + ((b - a) i : ℝ) ^ 2 + ((y - b) i : ℝ) ^ 2) :=
      Finset.sum_le_sum fun i _ => hcoord i
    _ = 3 * ((∑ i, (a i : ℝ) ^ 2) + (∑ i, ((b - a) i : ℝ) ^ 2) +
        (∑ i, ((y - b) i : ℝ) ^ 2)) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- The endpoint-weight three-leg sum is an ordinary weighted triangle after
reversing the chain. -/
theorem endpointCore_eq_weightedTriangle (M : SourceModelData) (r : ℝ) (y : M.V) :
    (∑' a, ∑' b, ENNReal.ofReal (sqEuclid (y - b)) * M.cutTwoPointE r 0 a *
      M.cutTwoPointE r a b * M.cutTwoPointE r b y) = weightedTriangleX M r (-y) := by
  let e : M.V × M.V ≃ M.V × M.V :=
    { toFun := fun p => (p.2 - y, p.1 - y)
      invFun := fun p => (p.2 + y, p.1 + y)
      left_inv := by
        rintro ⟨a, b⟩
        apply Prod.ext <;> dsimp <;> abel
      right_inv := by
        rintro ⟨u, v⟩
        apply Prod.ext <;> dsimp <;> abel }
  let f : M.V × M.V → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (sqEuclid p.1) * M.cutTwoPointE r 0 p.1 *
      M.cutTwoPointE r p.1 p.2 * M.cutTwoPointE r p.2 (-y)
  let g : M.V × M.V → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (sqEuclid (y - p.2)) * M.cutTwoPointE r 0 p.1 *
      M.cutTwoPointE r p.1 p.2 * M.cutTwoPointE r p.2 y
  change (∑' a, ∑' b, g (a, b)) = ∑' u, ∑' v, f (u, v)
  calc
    (∑' a, ∑' b, g (a, b)) = ∑' p : M.V × M.V, g p := ENNReal.tsum_prod'.symm
    _ = ∑' p : M.V × M.V, f (e p) := by
      apply tsum_congr
      rintro ⟨a, b⟩
      have hsq : sqEuclid (y - b) = sqEuclid (b - y) := by
        unfold sqEuclid
        apply Finset.sum_congr rfl
        intro i _
        simp only [Pi.sub_apply, Int.cast_sub]
        ring
      have h₁ : M.cutTwoPointE r 0 (b - y) = M.cutTwoPointE r b y := by
        calc
          M.cutTwoPointE r 0 (b - y) = M.cutTwoPointE r y b :=
            (cutoffTwoPointE_eq_sub M r y b).symm
          _ = M.cutTwoPointE r b y := M.cutTwoPointE_comm r y b
      have h₂ : M.cutTwoPointE r (b - y) (a - y) = M.cutTwoPointE r a b := by
        calc
          M.cutTwoPointE r (b - y) (a - y) = M.cutTwoPointE r 0 (a - b) := by
            rw [cutoffTwoPointE_eq_sub M r (b - y) (a - y)]
            have harg : a - y - (b - y) = a - b := by abel
            rw [harg]
          _ = M.cutTwoPointE r b a := (cutoffTwoPointE_eq_sub M r b a).symm
          _ = M.cutTwoPointE r a b := M.cutTwoPointE_comm r b a
      have h₃ : M.cutTwoPointE r (a - y) (-y) = M.cutTwoPointE r 0 a := by
        calc
          M.cutTwoPointE r (a - y) (-y) = M.cutTwoPointE r 0 (-a) := by
            rw [cutoffTwoPointE_eq_sub M r (a - y) (-y)]
            have harg : -y - (a - y) = -a := by abel
            rw [harg]
          _ = M.cutTwoPointE r a 0 := by
            simpa using (cutoffTwoPointE_eq_sub M r a 0).symm
          _ = M.cutTwoPointE r 0 a := M.cutTwoPointE_comm r a 0
      change g (a, b) = f (b - y, a - y)
      dsimp only [f, g]
      rw [hsq, h₁, h₂, h₃]
      ring
    _ = ∑' p : M.V × M.V, f p := Equiv.tsum_eq e f
    _ = ∑' u, ∑' v, f (u, v) := ENNReal.tsum_prod'

/-- Negation preserves membership in a normalized source ball. -/
theorem neg_mem_ball (M : SourceModelData) {r : ℝ} {y : M.V} (hy : y ∈ M.ball r) :
    -y ∈ M.ball r := by
  change M.S.ρ (toVec (-y)) ≤ r
  have hv : toVec (-y) = -toVec y := by
    simpa using toVec_sub_eq_neg y 0
  rw [hv, M.S.ρ_neg]
  exact hy

/-- The `ofReal` form of the three-term squared-length bound. -/
theorem ofReal_sqEuclid_le_three_terms {d : ℕ} (y a b : Fin d → ℤ) :
    ENNReal.ofReal (sqEuclid y) ≤ 3 *
      (ENNReal.ofReal (sqEuclid a) + ENNReal.ofReal (sqEuclid (b - a)) +
        ENNReal.ofReal (sqEuclid (y - b))) := by
  calc
    ENNReal.ofReal (sqEuclid y) ≤
        ENNReal.ofReal (3 * (sqEuclid a + sqEuclid (b - a) + sqEuclid (y - b))) :=
      ENNReal.ofReal_le_ofReal (sqEuclid_le_three_terms y a b)
    _ = 3 * (ENNReal.ofReal (sqEuclid a) + ENNReal.ofReal (sqEuclid (b - a)) +
        ENNReal.ofReal (sqEuclid (y - b))) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
        ENNReal.ofReal_add (add_nonneg (sqEuclid_nonneg a) (sqEuclid_nonneg (b - a)))
          (sqEuclid_nonneg (y - b)),
        ENNReal.ofReal_add (sqEuclid_nonneg a) (sqEuclid_nonneg (b - a))]
      norm_num

/-- The exact three-leg core is bounded by the two I.5.12 triangles and the
reversed endpoint triangle. -/
theorem firstThreeLegCore_le_triangle_sum (M : SourceModelData) (r : ℝ) :
    firstThreeLegCore M r ≤ 3 * ∑' y,
      if y ∈ M.ball r then
        weightedTriangleX M r y + shiftedWeightedTriangleX M r y +
          weightedTriangleX M r (-y)
      else 0 := by
  unfold firstThreeLegCore
  calc
    (∑' y, ∑' a, ∑' b, if y ∈ M.ball r then
        ENNReal.ofReal (sqEuclid y) * M.cutTwoPointE r 0 a * M.cutTwoPointE r a b *
          M.cutTwoPointE r b y else 0) ≤
        ∑' y, 3 * (if y ∈ M.ball r then
          weightedTriangleX M r y + shiftedWeightedTriangleX M r y +
            weightedTriangleX M r (-y) else 0) := by
      apply ENNReal.tsum_le_tsum
      intro y
      by_cases hy : y ∈ M.ball r
      · simp only [hy, ite_true]
        rw [← endpointCore_eq_weightedTriangle]
        unfold weightedTriangleX shiftedWeightedTriangleX
        calc
          (∑' a, ∑' b, ENNReal.ofReal (sqEuclid y) * M.cutTwoPointE r 0 a *
              M.cutTwoPointE r a b * M.cutTwoPointE r b y) ≤
              ∑' a, ∑' b, 3 *
                (ENNReal.ofReal (sqEuclid a) * M.cutTwoPointE r 0 a *
                    M.cutTwoPointE r a b * M.cutTwoPointE r b y +
                  ENNReal.ofReal (sqEuclid (b - a)) * M.cutTwoPointE r 0 a *
                    M.cutTwoPointE r a b * M.cutTwoPointE r b y +
                  ENNReal.ofReal (sqEuclid (y - b)) * M.cutTwoPointE r 0 a *
                    M.cutTwoPointE r a b * M.cutTwoPointE r b y) := by
            apply ENNReal.tsum_le_tsum
            intro a
            apply ENNReal.tsum_le_tsum
            intro b
            have hw := mul_le_mul_left (ofReal_sqEuclid_le_three_terms y a b)
              (M.cutTwoPointE r 0 a * M.cutTwoPointE r a b * M.cutTwoPointE r b y)
            calc
              ENNReal.ofReal (sqEuclid y) * M.cutTwoPointE r 0 a *
                  M.cutTwoPointE r a b * M.cutTwoPointE r b y =
                  ENNReal.ofReal (sqEuclid y) *
                    (M.cutTwoPointE r 0 a * M.cutTwoPointE r a b *
                      M.cutTwoPointE r b y) := by ring
              _ ≤ (3 * (ENNReal.ofReal (sqEuclid a) +
                    ENNReal.ofReal (sqEuclid (b - a)) +
                    ENNReal.ofReal (sqEuclid (y - b)))) *
                    (M.cutTwoPointE r 0 a * M.cutTwoPointE r a b *
                      M.cutTwoPointE r b y) := hw
              _ = _ := by ring
          _ = 3 * ((∑' a, ∑' b, ENNReal.ofReal (sqEuclid a) *
                M.cutTwoPointE r 0 a * M.cutTwoPointE r a b * M.cutTwoPointE r b y) +
              (∑' a, ∑' b, ENNReal.ofReal (sqEuclid (b - a)) *
                M.cutTwoPointE r 0 a * M.cutTwoPointE r a b * M.cutTwoPointE r b y) +
              (∑' a, ∑' b, ENNReal.ofReal (sqEuclid (y - b)) *
                M.cutTwoPointE r 0 a * M.cutTwoPointE r a b * M.cutTwoPointE r b y)) := by
            simp_rw [ENNReal.tsum_mul_left]
            simp_rw [ENNReal.tsum_add]
      · simp [hy]
    _ = 3 * ∑' y, if y ∈ M.ball r then
        weightedTriangleX M r y + shiftedWeightedTriangleX M r y +
          weightedTriangleX M r (-y) else 0 := by
      rw [← ENNReal.tsum_mul_left]

/-- A constant summed over a finite source ball. -/
theorem tsum_ball_const (M : SourceModelData) (r : ℝ) (A : ℝ≥0∞) :
    (∑' y, if y ∈ M.ball r then A else 0) = (M.ball r).ncard * A := by
  classical
  have hzero : ∀ y ∉ (M.finite_ball r).toFinset,
      (if y ∈ M.ball r then A else 0) = 0 := by
    intro y hy
    simp only [Set.Finite.mem_toFinset] at hy
    simp [hy]
  rw [tsum_eq_sum hzero]
  calc
    (∑ y ∈ (M.finite_ball r).toFinset, if y ∈ M.ball r then A else 0) =
        ∑ _y ∈ (M.finite_ball r).toFinset, A := by
      apply Finset.sum_congr rfl
      intro y hy
      have hy' : y ∈ M.ball r := (M.finite_ball r).mem_toFinset.mp hy
      simp [hy']
    _ = (M.finite_ball r).toFinset.card • A := Finset.sum_const A
    _ = (M.ball r).ncard * A := by
      rw [Set.ncard_eq_toFinset_card (M.ball r) (M.finite_ball r), nsmul_eq_mul]

/-- I.5.12 turns the three-leg estimate into a source-ball cardinality bound. -/
theorem firstThreeLegCore_le_of_weightedTriangles
    (M : SourceModelData) {K : ℝ} (_hK : 0 < K)
    (hw : ∀ r : ℝ, 2 ≤ r → ∀ z : M.V, z ∈ M.ball r →
      (weightedTriangleX M r z ≤ ENNReal.ofReal (K * regimeEnvelope M r)) ∧
      (shiftedWeightedTriangleX M r z ≤ ENNReal.ofReal (K * regimeEnvelope M r)))
    {r : ℝ} (hr : 2 ≤ r) :
    firstThreeLegCore M r ≤ 9 * ((M.ball r).ncard *
      ENNReal.ofReal (K * regimeEnvelope M r)) := by
  calc
    firstThreeLegCore M r ≤ 3 * ∑' y,
        if y ∈ M.ball r then
          weightedTriangleX M r y + shiftedWeightedTriangleX M r y +
            weightedTriangleX M r (-y) else 0 := firstThreeLegCore_le_triangle_sum M r
    _ ≤ 3 * ∑' y, if y ∈ M.ball r then
        3 * ENNReal.ofReal (K * regimeEnvelope M r) else 0 := by
      apply mul_le_mul_right
      apply ENNReal.tsum_le_tsum
      intro y
      by_cases hy : y ∈ M.ball r
      · simp only [hy, ite_true]
        have h₁ := (hw r hr y hy).1
        have h₂ := (hw r hr y hy).2
        have h₃ := (hw r hr (-y) (neg_mem_ball M hy)).1
        calc
          weightedTriangleX M r y + shiftedWeightedTriangleX M r y +
              weightedTriangleX M r (-y) ≤
              ENNReal.ofReal (K * regimeEnvelope M r) * 3 := by
            exact add_le_add (add_le_add h₁ h₂) h₃ |>.trans_eq (by ring)
          _ = 3 * ENNReal.ofReal (K * regimeEnvelope M r) := by ring
      · simp [hy]
    _ = 3 * ((M.ball r).ncard * (3 * ENNReal.ofReal (K * regimeEnvelope M r))) := by
      rw [tsum_ball_const]
    _ = 9 * ((M.ball r).ncard * ENNReal.ofReal (K * regimeEnvelope M r)) := by ring

/-- The regime envelope is nonnegative on the printed radius range. -/
theorem regimeEnvelope_nonneg (M : SourceModelData) {r : ℝ} (hr : 2 ≤ r) :
    0 ≤ regimeEnvelope M r := by
  have hlog : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  unfold regimeEnvelope
  split_ifs <;> positivity

/-- Multiply an inverse-square logarithmic estimate out to avoid sign-sensitive
field inequalities. -/
theorem le_mul_log_neg_two_of_mul_log_sq_le {A B L : ℝ}
    (hL : 0 < L) (h : A * L ^ 2 ≤ B) : A ≤ B * L ^ (-2 : ℝ) := by
  rw [Real.rpow_neg hL.le, Real.rpow_two, ← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hL 2)).2 (by simpa [mul_comm] using h)

/-- The actual inverse-square logarithmic envelope needed by the first display
in the proof of Lemma I.5.13. -/
theorem eventually_regimeEnvelope_le_mul_log_neg_two
    (M : SourceModelData) (hreg : M.Case2HD ∨ M.Case3HD) :
    ∀ᶠ r : ℝ in atTop, regimeEnvelope M r ≤
      r ^ M.α * (Real.log r) ^ (-2 : ℝ) := by
  have hα2 : 0 < M.α / 2 := by linarith [M.hα]
  have hL2 := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hα2).eventuallyLE
  have hL3 := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) M.hα).eventuallyLE
  filter_upwards [hL2, hL3, eventually_ge_atTop (Real.exp 1)] with r h2 h3 hr
  have hr2 : 2 ≤ r := by linarith [Real.exp_one_gt_two]
  have hr0 : 0 < r := by linarith
  have hlog : 1 ≤ Real.log r := by
    have h := Real.log_le_log (Real.exp_pos 1) hr
    simpa using h
  have hlog0 : 0 < Real.log r := by linarith
  have h2' : (Real.log r) ^ 2 ≤ r ^ (M.α / 2) := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _), Real.rpow_two] at h2
    exact h2
  have h3' : (Real.log r) ^ 3 ≤ r ^ M.α := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _)] at h3
    have hpow3 : (Real.log r) ^ (3 : ℕ) = (Real.log r) ^ (3 : ℝ) := by
      rw [← Real.rpow_natCast]
      norm_num
    rw [hpow3]
    exact h3
  have h2α : (Real.log r) ^ 2 ≤ r ^ M.α := by
    have hhalf : r ^ (M.α / 2) ≤ r ^ M.α :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [M.hα])
    exact h2'.trans hhalf
  rcases hreg with h2case | h3case
  · have hd6 : 6 < M.d := h2case.1
    have hd : M.d = 7 ∨ M.d = 8 ∨ 8 < M.d := by omega
    rcases hd with hd7 | hd8 | hdgt
    · have hmul : r ^ (M.α / 2) * (Real.log r) ^ 2 ≤ r ^ M.α := by
        calc
          r ^ (M.α / 2) * (Real.log r) ^ 2 ≤
              r ^ (M.α / 2) * r ^ (M.α / 2) :=
            mul_le_mul_of_nonneg_left h2' (Real.rpow_nonneg hr0.le _)
          _ = r ^ M.α := by
            rw [← Real.rpow_add hr0]
            congr 1
            ring
      simpa only [regimeEnvelope, hd7, Nat.reduceLT, Nat.reduceEqDiff,
        ite_false, ite_true, show ¬8 < M.d by omega] using
          le_mul_log_neg_two_of_mul_log_sq_le hlog0 hmul
    · have hmul : Real.log r * (Real.log r) ^ 2 ≤ r ^ M.α := by
        simpa only [show Real.log r * (Real.log r) ^ 2 = (Real.log r) ^ 3 by ring] using h3'
      simpa only [regimeEnvelope, hd8, Nat.reduceLT, Nat.reduceEqDiff,
        ite_false, ite_true, show ¬8 < M.d by omega] using
          le_mul_log_neg_two_of_mul_log_sq_le hlog0 hmul
    · have hmul : (1 : ℝ) * (Real.log r) ^ 2 ≤ r ^ M.α := by simpa using h2α
      simpa only [regimeEnvelope, hdgt, ite_true] using
        le_mul_log_neg_two_of_mul_log_sq_le hlog0 hmul
  · simp only [regimeEnvelope, h3case.1, Nat.reduceLT, Nat.reduceEqDiff, ite_false,
      le_refl]

/-- **First five-arm error of Lemma I.5.13.**  The same named sharpness and
uncut critical-divergence inputs as the completed I.5.12 suffice for the source
calibration.  This theorem bounds the analytic diagram itself; it does not
assert the full spatial derivative identity. -/
theorem exists_firstFiveArm_error_bound
    (M : SourceModelData) (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
      firstFiveArm M r ≤ ENNReal.ofReal
        (C * (r ^ ((M.d : ℝ) + 3 * M.α) * (Real.log r) ^ (-2 : ℝ))) := by
  have hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) := by
    simpa only [SourceModelData.cutMassReal] using
      tendsto_cutMassReal_ratio_of_HD23 M hreg hsub htop
  obtain ⟨K, hK, hw⟩ := I512.lemma_I_5_12_of_asymptotic M hreg hP
  obtain ⟨A, hA, hmoment⟩ := I512.exists_cutMoment_one_le_ofReal_of_asymptotic M hP
  obtain ⟨B, hB, hball⟩ := M2I215.exists_ball_ncard_le M
  let C : ℝ := 9 * K * A ^ 2 * B
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1),
    eventually_regimeEnvelope_le_mul_log_neg_two M hreg] with r hr hE
  have hr2 : 2 ≤ r := by linarith [Real.exp_one_gt_two]
  have hr0 : 0 < r := by linarith
  have hcore := firstThreeLegCore_le_of_weightedTriangles M hK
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
    firstFiveArm M r = (M.cutMoment 1 r) ^ 2 * firstThreeLegCore M r :=
      firstFiveArm_eq_moment_sq_mul_core M r
    _ ≤ (ENNReal.ofReal (A * r ^ M.α)) ^ 2 *
        (9 * ((M.ball r).ncard * ENNReal.ofReal (K * regimeEnvelope M r))) :=
      mul_le_mul' (pow_le_pow_left' hm 2) hcore
    _ = ENNReal.ofReal ((A * r ^ M.α) ^ 2 *
        (9 * (((M.ball r).ncard : ℝ) * (K * regimeEnvelope M r)))) := by
      rw [ENNReal.ofReal_mul (sq_nonneg _),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9),
        ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_pow (mul_nonneg hA.le hαpow0)]
      norm_num
    _ ≤ ENNReal.ofReal ((A * r ^ M.α) ^ 2 *
        (9 * ((B * r ^ (M.d : ℝ)) * (K * (r ^ M.α * (Real.log r) ^ (-2 : ℝ)))))) := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hinner (by norm_num : (0 : ℝ) ≤ 9)) (sq_nonneg _)
    _ = ENNReal.ofReal
      (C * (r ^ ((M.d : ℝ) + 3 * M.α) * (Real.log r) ^ (-2 : ℝ))) := by
      congr 1
      dsimp [C]
      rw [hpow]
      ring

/-- The same calibrated estimate with the paper's exact written sum order. -/
theorem exists_firstFiveArm_sourceOrder_error_bound
    (M : SourceModelData) (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
      (∑' x, ∑' z, ∑' a, ∑' b, ∑' y,
        if y ∈ M.ball r then
          ENNReal.ofReal (sqEuclid y) * M.cutTwoPointE r 0 a * M.cutTwoPointE r a x *
            M.cutTwoPointE r a b * M.cutTwoPointE r b y * M.cutTwoPointE r b z
        else 0) ≤ ENNReal.ofReal
        (C * (r ^ ((M.d : ℝ) + 3 * M.α) * (Real.log r) ^ (-2 : ℝ))) := by
  simpa only [← firstFiveArm_eq_source_order] using
    exists_firstFiveArm_error_bound M hreg hsub htop

end PercLib.CriticalLRP.Orchestration.I513
