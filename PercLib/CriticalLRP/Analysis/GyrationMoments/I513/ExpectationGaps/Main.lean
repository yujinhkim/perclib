/-
# Proof of the first two genuine I.5.13 expectation-gap estimates

The two-sided separated-product comparison is combined with the completed
source-event Lemma I.4.12.  No all-connected four-point majorant or signed
infinite subtraction is used.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I513.ExpectationGaps.Basic

/-! Proofs of the weighted `apartSet` gap and its first two specializations. -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

noncomputable section

open MeasureTheory Measure Finset Filter
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.Orchestration.I513.ExpectationGaps

open PercLib.CriticalLRP Orchestration CriticalLRPConv
open PercLib.CriticalLRP.I58FluxTransport
open PercLib.CriticalLRP.I58Covariance
open PercLib.CriticalLRP.I58Factoring
open PercLib.CriticalLRP.I58Factoring.SourceModelData

attribute [local instance] Classical.propDecidable

namespace SourceModelData

variable (M : SourceModelData)

/-- Lemma I.4.12 at the actual normalized loop-safe cutoff law, with the
fourth leg rewritten to the source's `τ(b,y)` orientation. -/
theorem cutLaw_twoCluster_gap_apart (r : ℝ) (x y z : M.V) :
    M.cutTwoPointE r 0 x * M.cutTwoPointE r y z ≤
      M.cutLaw r (pairDisjSet (0 : M.V) x y z) + fiveArmCore M r x y z := by
  have h := I411.twoCluster_gap_apart (M.cutProb r)
    (fun e => bernoulliEdgeProb_lt_one (M.cutKernel_nonneg r) M.betaCrit e)
    (0 : M.V) x y z
  rw [← pairDisjSet_eq_canonicalApartSet] at h
  change M.cutTwoPointE r 0 x * M.cutTwoPointE r y z ≤
    M.cutLaw r (pairDisjSet (0 : M.V) x y z) + fiveArmCore M r x y z
  exact h

/-- Weighted Lemma I.4.12 for the product-of-means expansion. -/
theorem independentWeighted_le_separatedWeighted_add_fiveArmWeighted
    (r : ℝ) (q : M.V → ℝ) (y : M.V) :
    independentWeighted M r q ≤
      separatedWeighted M r q y + fiveArmWeighted M r q y := by
  rw [independentWeighted_eq_tsum M r q y, separatedWeighted_eq_tsum]
  calc
    (∑' x, ∑' z, (M.cutTwoPointE r 0 x * M.cutTwoPointE r y z) *
        ENNReal.ofReal (q x)) ≤ ∑' x, ∑' z,
        (M.cutLaw r (pairDisjSet (0 : M.V) x y z) * ENNReal.ofReal (q x) +
          fiveArmCore M r x y z * ENNReal.ofReal (q x)) := by
      refine ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum fun z => ?_
      have h := mul_le_mul_of_nonneg_right (cutLaw_twoCluster_gap_apart M r x y z)
        (show 0 ≤ ENNReal.ofReal (q x) from zero_le)
      rwa [add_mul] at h
    _ = (∑' x, ∑' z, M.cutLaw r (pairDisjSet (0 : M.V) x y z) *
          ENNReal.ofReal (q x)) + fiveArmWeighted M r q y := by
      simp only [ENNReal.tsum_add, fiveArmWeighted]

/-- Exact first source comparison with the five-arm diagram, before any
analytic estimate of that diagram. -/
theorem firstLeading_le_firstSeparated_add_firstFiveArmGap
    (r : ℝ) (u : Fin M.d → ℝ) :
    firstLeading M r u ≤ firstSeparated M r u + firstFiveArmGap M r u := by
  rw [firstLeading, firstSeparated, firstFiveArmGap]
  calc
    M.cutMoment 1 r ^ 2 * ∑' y, ballWeight M.S.ρ r y * qWeight u y =
        ∑' y, M.cutMoment 1 r ^ 2 * (ballWeight M.S.ρ r y * qWeight u y) :=
      ENNReal.tsum_mul_left.symm
    _ = ∑' y, ballWeight M.S.ρ r y * qWeight u y *
        independentWeighted M r (fun _ => 1) := by
      simp_rw [independentWeighted_const_one]
      exact tsum_congr fun y => by ring
    _ ≤ ∑' y, (ballWeight M.S.ρ r y * qWeight u y *
          separatedWeighted M r (fun _ => 1) y +
        ballWeight M.S.ρ r y * qWeight u y *
          fiveArmWeighted M r (fun _ => 1) y) := by
      refine ENNReal.tsum_le_tsum fun y => ?_
      have h := mul_le_mul_of_nonneg_left
        (independentWeighted_le_separatedWeighted_add_fiveArmWeighted M r (fun _ => 1) y)
        (show 0 ≤ ballWeight M.S.ρ r y * qWeight u y from zero_le)
      rwa [mul_add] at h
    _ = (∑' y, ballWeight M.S.ρ r y * qWeight u y *
          separatedWeighted M r (fun _ => 1) y) +
        ∑' y, ballWeight M.S.ρ r y * qWeight u y *
          fiveArmWeighted M r (fun _ => 1) y := ENNReal.tsum_add

/-- Exact second source comparison with the five-arm diagram, including the
literal `|B_r|` factor in the independent term. -/
theorem secondLeading_le_secondSeparated_add_secondFiveArmGap
    (r : ℝ) (u : Fin M.d → ℝ) :
    secondLeading M r u ≤ secondSeparated M r u + secondFiveArmGap M r u := by
  rw [secondLeading, secondSeparated, secondFiveArmGap]
  calc
    ((M.ball r).ncard : ℝ≥0∞) * independentWeighted M r (fun x => dotR u x ^ 2) =
        ∑' y, ballWeight M.S.ρ r y * independentWeighted M r (fun x => dotR u x ^ 2) :=
      (tsum_ballWeight_mul_const M r _).symm
    _ ≤ ∑' y, (ballWeight M.S.ρ r y * separatedWeighted M r (fun x => dotR u x ^ 2) y +
        ballWeight M.S.ρ r y * fiveArmWeighted M r (fun x => dotR u x ^ 2) y) := by
      refine ENNReal.tsum_le_tsum fun y => ?_
      have h := mul_le_mul_of_nonneg_left
        (independentWeighted_le_separatedWeighted_add_fiveArmWeighted M r
          (fun x => dotR u x ^ 2) y)
        (show 0 ≤ ballWeight M.S.ρ r y from zero_le)
      rwa [mul_add] at h
    _ = (∑' y, ballWeight M.S.ρ r y * separatedWeighted M r (fun x => dotR u x ^ 2) y) +
        ∑' y, ballWeight M.S.ρ r y * fiveArmWeighted M r (fun x => dotR u x ^ 2) y :=
      ENNReal.tsum_add

/-- Symmetry puts the generic core in the literal source orientation. -/
theorem fiveArmCore_source_order (r : ℝ) (x y z : M.V) :
    fiveArmCore M r x y z = ∑' a, ∑' b,
      M.cutTwoPointE r 0 a * M.cutTwoPointE r a x * M.cutTwoPointE r a b *
        M.cutTwoPointE r b y * M.cutTwoPointE r b z := by
  unfold fiveArmCore
  exact tsum_congr fun a => tsum_congr fun b => by rw [M.cutTwoPointE_comm r y b]

/-- The first gap is the literal source fivefold sum: `x,z,a,b` range over the
lattice and the final sum is restricted to `y ∈ B_r` by `ballWeight`. -/
theorem firstFiveArmGap_eq_source_order (r : ℝ) (u : Fin M.d → ℝ) :
    firstFiveArmGap M r u = ∑' x, ∑' z, ∑' a, ∑' b, ∑' y,
      ballWeight M.S.ρ r y * qWeight u y *
        (M.cutTwoPointE r 0 a * M.cutTwoPointE r a x * M.cutTwoPointE r a b *
          M.cutTwoPointE r b y * M.cutTwoPointE r b z) := by
  let f : M.V → M.V → M.V → M.V → M.V → ℝ≥0∞ := fun y a b x z =>
    ballWeight M.S.ρ r y * qWeight u y *
      (M.cutTwoPointE r 0 a * M.cutTwoPointE r a x * M.cutTwoPointE r a b *
        M.cutTwoPointE r b y * M.cutTwoPointE r b z)
  change firstFiveArmGap M r u = ∑' x, ∑' z, ∑' a, ∑' b, ∑' y, f y a b x z
  have hstart : firstFiveArmGap M r u = ∑' y, ∑' x, ∑' z, ∑' a, ∑' b, f y a b x z := by
    rw [firstFiveArmGap]
    apply tsum_congr
    intro y
    simp only [fiveArmWeighted, fiveArmCore, ENNReal.ofReal_one, mul_one, f]
    simp_rw [M.cutTwoPointE_comm r y]
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro x
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro z
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro a
    rw [← ENNReal.tsum_mul_left]
  rw [hstart]
  calc
    (∑' y, ∑' x, ∑' z, ∑' a, ∑' b, f y a b x z) =
        ∑' x, ∑' y, ∑' z, ∑' a, ∑' b, f y a b x z := ENNReal.tsum_comm
    _ = ∑' x, ∑' z, ∑' y, ∑' a, ∑' b, f y a b x z := by
      exact tsum_congr fun x => ENNReal.tsum_comm
    _ = ∑' x, ∑' z, ∑' a, ∑' y, ∑' b, f y a b x z := by
      exact tsum_congr fun x => tsum_congr fun z => ENNReal.tsum_comm
    _ = ∑' x, ∑' z, ∑' a, ∑' b, ∑' y, f y a b x z := by
      exact tsum_congr fun x => tsum_congr fun z => tsum_congr fun a => ENNReal.tsum_comm

/-- The second gap is also the literal source fivefold sum, with weight
`⟨x,u⟩²` and the `y` sum restricted to `B_r`. -/
theorem secondFiveArmGap_eq_source_order (r : ℝ) (u : Fin M.d → ℝ) :
    secondFiveArmGap M r u = ∑' x, ∑' z, ∑' a, ∑' b, ∑' y,
      ballWeight M.S.ρ r y *
        ((M.cutTwoPointE r 0 a * M.cutTwoPointE r a x * M.cutTwoPointE r a b *
          M.cutTwoPointE r b y * M.cutTwoPointE r b z) * qWeight u x) := by
  let f : M.V → M.V → M.V → M.V → M.V → ℝ≥0∞ := fun y a b x z =>
    ballWeight M.S.ρ r y *
      ((M.cutTwoPointE r 0 a * M.cutTwoPointE r a x * M.cutTwoPointE r a b *
        M.cutTwoPointE r b y * M.cutTwoPointE r b z) * qWeight u x)
  change secondFiveArmGap M r u = ∑' x, ∑' z, ∑' a, ∑' b, ∑' y, f y a b x z
  have hstart : secondFiveArmGap M r u = ∑' y, ∑' x, ∑' z, ∑' a, ∑' b, f y a b x z := by
    rw [secondFiveArmGap]
    apply tsum_congr
    intro y
    simp only [fiveArmWeighted, fiveArmCore, qWeight, f]
    simp_rw [M.cutTwoPointE_comm r y]
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro x
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro z
    rw [mul_left_comm]
    rw [← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro a
    rw [← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro b
    ring
  rw [hstart]
  calc
    (∑' y, ∑' x, ∑' z, ∑' a, ∑' b, f y a b x z) =
        ∑' x, ∑' y, ∑' z, ∑' a, ∑' b, f y a b x z := ENNReal.tsum_comm
    _ = ∑' x, ∑' z, ∑' y, ∑' a, ∑' b, f y a b x z := by
      exact tsum_congr fun x => ENNReal.tsum_comm
    _ = ∑' x, ∑' z, ∑' a, ∑' y, ∑' b, f y a b x z := by
      exact tsum_congr fun x => tsum_congr fun z => ENNReal.tsum_comm
    _ = ∑' x, ∑' z, ∑' a, ∑' b, ∑' y, f y a b x z := by
      exact tsum_congr fun x => tsum_congr fun z => tsum_congr fun a => ENNReal.tsum_comm

/-- The first I.5.13 expectation comparison as one literal source-order
`ℝ≥0∞` inequality. -/
theorem firstLeading_le_firstSeparated_add_sourceFiveArm (r : ℝ) (u : Fin M.d → ℝ) :
    firstLeading M r u ≤ firstSeparated M r u + ∑' x, ∑' z, ∑' a, ∑' b, ∑' y,
      ballWeight M.S.ρ r y * qWeight u y *
        (M.cutTwoPointE r 0 a * M.cutTwoPointE r a x * M.cutTwoPointE r a b *
          M.cutTwoPointE r b y * M.cutTwoPointE r b z) := by
  rw [← firstFiveArmGap_eq_source_order]
  exact firstLeading_le_firstSeparated_add_firstFiveArmGap M r u

/-- The second I.5.13 expectation comparison as one literal source-order
`ℝ≥0∞` inequality, with the weight on `x`. -/
theorem secondLeading_le_secondSeparated_add_sourceFiveArm (r : ℝ) (u : Fin M.d → ℝ) :
    secondLeading M r u ≤ secondSeparated M r u + ∑' x, ∑' z, ∑' a, ∑' b, ∑' y,
      ballWeight M.S.ρ r y *
        ((M.cutTwoPointE r 0 a * M.cutTwoPointE r a x * M.cutTwoPointE r a b *
          M.cutTwoPointE r b y * M.cutTwoPointE r b z) * qWeight u x) := by
  rw [← secondFiveArmGap_eq_source_order]
  exact secondLeading_le_secondSeparated_add_secondFiveArmGap M r u

/-- Cauchy--Schwarz for the directional weight and the literal Euclidean
weight used by the completed analytic first-five-arm estimate. -/
theorem dotR_sq_le_uNormSq_mul_sqEuclid (u : Fin M.d → ℝ) (x : M.V) :
    dotR u x ^ 2 ≤ I58.uNormSq u * I512.sqEuclid x := by
  simpa only [I58.q, I58.dot, I58.uNormSq, I58.siteNormSq, dotR, I512.sqEuclid] using
    I58.q_le_uNormSq_mul_siteNormSq u x

/-- `ℝ≥0∞` form of the directional-versus-Euclidean weight comparison. -/
theorem qWeight_le_uNormSq_mul_sqEuclid (u : Fin M.d → ℝ) (x : M.V) :
    qWeight u x ≤ ENNReal.ofReal (I58.uNormSq u) * ENNReal.ofReal (I512.sqEuclid x) := by
  rw [qWeight, ← ENNReal.ofReal_mul (I58.uNormSq_nonneg u)]
  exact ENNReal.ofReal_le_ofReal (dotR_sq_le_uNormSq_mul_sqEuclid M u x)

/-- The directional first gap is bounded by the existing Euclidean first
five-arm diagram, with constant `‖u‖₂²` and the exact source-ball restriction. -/
theorem firstFiveArmGap_le_uNormSq_mul_firstFiveArm (r : ℝ) (u : Fin M.d → ℝ) :
    firstFiveArmGap M r u ≤
      ENNReal.ofReal (I58.uNormSq u) * I513.firstFiveArm M r := by
  rw [firstFiveArmGap_eq_source_order, I513.firstFiveArm_eq_source_order]
  calc
    (∑' x, ∑' z, ∑' a, ∑' b, ∑' y, ballWeight M.S.ρ r y * qWeight u y *
        (M.cutTwoPointE r 0 a * M.cutTwoPointE r a x * M.cutTwoPointE r a b *
          M.cutTwoPointE r b y * M.cutTwoPointE r b z)) ≤
        ∑' x, ∑' z, ∑' a, ∑' b, ∑' y, ENNReal.ofReal (I58.uNormSq u) *
          (if y ∈ M.ball r then
            ENNReal.ofReal (I512.sqEuclid y) * M.cutTwoPointE r 0 a *
              M.cutTwoPointE r a x * M.cutTwoPointE r a b *
                M.cutTwoPointE r b y * M.cutTwoPointE r b z
          else 0) := by
      refine ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum fun z =>
        ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum fun b =>
          ENNReal.tsum_le_tsum fun y => ?_
      have hvec : (fun i => (y i : ℝ)) = toVec y := rfl
      by_cases hy : y ∈ M.ball r
      · have hρ : M.S.ρ (toVec y) ≤ r := hy
        simp only [ballWeight, hvec, hρ, ↓reduceIte, hy, one_mul]
        calc
          qWeight u y * (M.cutTwoPointE r 0 a * M.cutTwoPointE r a x *
              M.cutTwoPointE r a b * M.cutTwoPointE r b y * M.cutTwoPointE r b z) ≤
              (ENNReal.ofReal (I58.uNormSq u) * ENNReal.ofReal (I512.sqEuclid y)) *
                (M.cutTwoPointE r 0 a * M.cutTwoPointE r a x * M.cutTwoPointE r a b *
                  M.cutTwoPointE r b y * M.cutTwoPointE r b z) :=
            mul_le_mul_of_nonneg_right (qWeight_le_uNormSq_mul_sqEuclid M u y) zero_le
          _ = ENNReal.ofReal (I58.uNormSq u) *
              (ENNReal.ofReal (I512.sqEuclid y) * M.cutTwoPointE r 0 a *
                M.cutTwoPointE r a x * M.cutTwoPointE r a b *
                  M.cutTwoPointE r b y * M.cutTwoPointE r b z) := by ring
      · have hρ : ¬M.S.ρ (toVec y) ≤ r := hy
        simp [ballWeight, hvec, hρ, hy]
    _ = ENNReal.ofReal (I58.uNormSq u) * ∑' x, ∑' z, ∑' a, ∑' b, ∑' y,
          (if y ∈ M.ball r then
            ENNReal.ofReal (I512.sqEuclid y) * M.cutTwoPointE r 0 a *
              M.cutTwoPointE r a x * M.cutTwoPointE r a b *
                M.cutTwoPointE r b y * M.cutTwoPointE r b z
          else 0) := by
      simp_rw [ENNReal.tsum_mul_left]

/-- Finiteness of the directional first gap follows from finiteness of the
already-defined Euclidean analytic diagram. -/
theorem firstFiveArmGap_ne_top_of_firstFiveArm_ne_top (r : ℝ) (u : Fin M.d → ℝ)
    (hF : I513.firstFiveArm M r ≠ ⊤) : firstFiveArmGap M r u ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF)
    (firstFiveArmGap_le_uNormSq_mul_firstFiveArm M r u)

/-- Finite-real first expectation-gap estimate.  The diagram-finiteness premise
is analytic only; the inequality itself is proved above without premises. -/
theorem abs_firstLeading_toReal_sub_firstSeparated_le_firstFiveArmGap
    (r : ℝ) (u : Fin M.d → ℝ) (h1 : M.cutMoment 1 r ≠ ⊤)
    (hD : firstFiveArmGap M r u ≠ ⊤) :
    |(firstLeading M r u).toReal - (firstSeparated M r u).toReal| ≤
      (firstFiveArmGap M r u).toReal :=
  abs_toReal_sub_le_of_le_of_le_add (firstSeparated_le_firstLeading M r u)
    (firstLeading_le_firstSeparated_add_firstFiveArmGap M r u)
    (firstLeading_ne_top_of_one M r u h1) hD

/-- Finite-real second expectation-gap estimate.  Its remaining analytic input
is precisely finiteness of the `x`-weighted five-arm diagram. -/
theorem abs_secondLeading_toReal_sub_secondSeparated_le_secondFiveArmGap
    (u : Fin M.d → ℝ) {r : ℝ} (hr : 0 ≤ r) (h1 : M.cutMoment 1 r ≠ ⊤)
    (hD : secondFiveArmGap M r u ≠ ⊤) :
    |(secondLeading M r u).toReal - (secondSeparated M r u).toReal| ≤
      (secondFiveArmGap M r u).toReal :=
  abs_toReal_sub_le_of_le_of_le_add (secondSeparated_le_secondLeading M r u)
    (secondLeading_le_secondSeparated_add_secondFiveArmGap M r u)
    (secondLeading_ne_top_of_one M u hr h1) hD

/-- The completed first analytic I.5.13 estimate transfers directly to the
actual separated-product gap.  The only phase-transition inputs are the same
named Case 2/Case 3, sharpness, and uncut critical-divergence premises. -/
theorem exists_firstFiveArmGap_error_bound
    (M : SourceModelData) (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (u : Fin M.d → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
      firstFiveArmGap M r u ≤ ENNReal.ofReal
        (I58.uNormSq u * (C * (r ^ ((M.d : ℝ) + 3 * M.α) *
          (Real.log r) ^ (-2 : ℝ)))) := by
  obtain ⟨C, hC, hbound⟩ := I513.exists_firstFiveArm_error_bound M hreg hsub htop
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with r hr
  calc
    firstFiveArmGap M r u ≤ ENNReal.ofReal (I58.uNormSq u) * I513.firstFiveArm M r :=
      firstFiveArmGap_le_uNormSq_mul_firstFiveArm M r u
    _ ≤ ENNReal.ofReal (I58.uNormSq u) * ENNReal.ofReal
        (C * (r ^ ((M.d : ℝ) + 3 * M.α) * (Real.log r) ^ (-2 : ℝ))) :=
      mul_le_mul_of_nonneg_left hr zero_le
    _ = ENNReal.ofReal (I58.uNormSq u * (C * (r ^ ((M.d : ℝ) + 3 * M.α) *
          (Real.log r) ^ (-2 : ℝ)))) :=
      (ENNReal.ofReal_mul (I58.uNormSq_nonneg u)).symm

/-- Finite-real first source inequality, with the first analytic error
calibrated by the accepted phase-transition hypotheses. -/
theorem exists_firstExpectationGap_error_bound
    (M : SourceModelData) (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (u : Fin M.d → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
      |(firstLeading M r u).toReal - (firstSeparated M r u).toReal| ≤
        I58.uNormSq u * (C * (r ^ ((M.d : ℝ) + 3 * M.α) *
          (Real.log r) ^ (-2 : ℝ))) := by
  have hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) := by
    simpa only [SourceModelData.cutMassReal] using
      I512.tendsto_cutMassReal_ratio_of_HD23 M hreg hsub htop
  obtain ⟨C, hC, hbound⟩ := exists_firstFiveArmGap_error_bound M hreg hsub htop u
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (Real.exp 1)] with r hr hre
  have hr0 : 0 < r := by
    have hexp : 0 < Real.exp 1 := Real.exp_pos 1
    linarith
  have hr1 : 1 ≤ r := by
    have hexp : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
    linarith
  have hpoly : 0 ≤ C * (r ^ ((M.d : ℝ) + 3 * M.α) *
      (Real.log r) ^ (-2 : ℝ)) := by
    exact mul_nonneg hC.le (mul_nonneg (Real.rpow_nonneg hr0.le _)
      (Real.rpow_nonneg (Real.log_nonneg hr1) _))
  have hD : firstFiveArmGap M r u ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hr
  have habs := abs_firstLeading_toReal_sub_firstSeparated_le_firstFiveArmGap M r u
    (M.cutMoment_one_ne_top_of_asymptotic hP r) hD
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hr
  rw [ENNReal.toReal_ofReal (mul_nonneg (I58.uNormSq_nonneg u) hpoly)] at hreal
  exact habs.trans hreal

end SourceModelData
end PercLib.CriticalLRP.Orchestration.I513.ExpectationGaps

end
