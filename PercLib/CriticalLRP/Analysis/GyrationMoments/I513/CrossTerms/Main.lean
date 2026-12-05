/-
# Genuine I.4.12 cross-term bounds for Lemma I.5.13

The old all-connected majorant is replaced by the separated-minus-independent
I.4.12 five-arm gap.  All conversions to real signed sums are gated by proved
finiteness of an analytic majorant.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I513.CrossTerms.Basic

/-! Definitions and proofs for the genuine I.5.13 cross-term estimates. -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

noncomputable section

open MeasureTheory Measure Finset Filter
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.Orchestration.I513.CrossTerms

open PercLib.CriticalLRP Orchestration CriticalLRPConv
open PercLib.CriticalLRP.I58FluxTransport
open PercLib.CriticalLRP.I58Covariance
open PercLib.CriticalLRP.I58Factoring
open PercLib.CriticalLRP.Orchestration.I513.ExpectationGaps

attribute [local instance] Classical.propDecidable

/-- Finite addition in `ℝ≥0∞` controls the corresponding real difference. -/
theorem ofReal_toReal_sub_le_of_le_add {s p F : ℝ≥0∞}
    (hs : s ≠ ⊤) (h : p ≤ s + F) :
    ENNReal.ofReal (p.toReal - s.toReal) ≤ F := by
  by_cases hF : F = ⊤
  · simp [hF]
  have hp : p ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hs, hF⟩) h
  have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hs, hF⟩) h
  rw [ENNReal.toReal_add hs hF] at ht
  calc
    ENNReal.ofReal (p.toReal - s.toReal) ≤ ENNReal.ofReal F.toReal :=
      ENNReal.ofReal_le_ofReal (by linarith)
    _ = F := ENNReal.ofReal_toReal hF

namespace SourceModelData

variable (M : SourceModelData)

/-- Lemma I.4.12 bounds the genuine separated-minus-independent covariance by
its five-arm kernel, without using the four-point all-connected event. -/
theorem ofReal_abs_cutCov_le_fiveArmCore (r : ℝ) (x y z : M.V) :
    ENNReal.ofReal |I58Covariance.SourceModelData.cutCov M r x y z| ≤
      ExpectationGaps.SourceModelData.fiveArmCore M r x y z := by
  have hgap := I58Covariance.SourceModelData.cutLaw_twoCluster_gap M r x y z
  have habs : |I58Covariance.SourceModelData.cutCov M r x y z| =
      M.cutTwoPoint r 0 x * M.cutTwoPoint r y z -
        (M.cutLaw r).real (pairDisjSet (0 : M.V) x y z) := by
    change |(M.cutLaw r).real (pairDisjSet (0 : M.V) x y z) -
      M.cutTwoPoint r 0 x * M.cutTwoPoint r y z| = _
    rw [abs_sub_comm, abs_of_nonneg hgap.1]
  have hprod : M.cutTwoPoint r 0 x * M.cutTwoPoint r y z =
      (M.cutTwoPointE r 0 x * M.cutTwoPointE r y z).toReal := by
    rw [ENNReal.toReal_mul, M.cutTwoPointE_eq_ofReal, M.cutTwoPointE_eq_ofReal,
      ENNReal.toReal_ofReal (M.cutTwoPoint_nonneg r 0 x),
      ENNReal.toReal_ofReal (M.cutTwoPoint_nonneg r y z)]
  rw [habs, hprod, Measure.real_def]
  change ENNReal.ofReal
    ((M.cutTwoPointE r 0 x * M.cutTwoPointE r y z).toReal -
      (M.cutLaw r (pairDisjSet (0 : M.V) x y z)).toReal) ≤ _
  exact ofReal_toReal_sub_le_of_le_add (measure_ne_top _ _)
    (ExpectationGaps.SourceModelData.cutLaw_twoCluster_gap_apart M r x y z)


/-- Unsigned AM--GM applied to the genuine I.4.12 covariance gap: T3 summand. -/
theorem ofReal_abs_cutCov_T3_summand_le_fiveArmCore
    (r : ℝ) (u : Fin M.d → ℝ) (x y z : M.V) :
    ENNReal.ofReal |I58Covariance.SourceModelData.cutCov M r x y z *
      (dotR u x * dotR u (z - y))| ≤
      (1 / 2 : ℝ≥0∞) *
        (ExpectationGaps.SourceModelData.fiveArmCore M r x y z * qWeight u x +
          ExpectationGaps.SourceModelData.fiveArmCore M r x y z * qWeight u (z - y)) := by
  calc
    ENNReal.ofReal |I58Covariance.SourceModelData.cutCov M r x y z *
        (dotR u x * dotR u (z - y))| =
        ENNReal.ofReal |I58Covariance.SourceModelData.cutCov M r x y z| *
          ENNReal.ofReal |dotR u x * dotR u (z - y)| := by
      rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
    _ ≤ ExpectationGaps.SourceModelData.fiveArmCore M r x y z *
        ENNReal.ofReal ((1 / 2 : ℝ) * (dotR u x ^ 2 + dotR u (z - y) ^ 2)) :=
      mul_le_mul' (ofReal_abs_cutCov_le_fiveArmCore M r x y z)
        (ENNReal.ofReal_le_ofReal (I58.abs_mul_le_half _ _))
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / 2),
        ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), I58Covariance.SourceModelData.ofReal_half]
      simp only [qWeight]
      ring

/-- Unsigned AM--GM applied to the genuine I.4.12 covariance gap: T4 summand. -/
theorem ofReal_abs_cutCov_T4_summand_le_fiveArmCore
    (r : ℝ) (u : Fin M.d → ℝ) (x y z : M.V) :
    ENNReal.ofReal |I58Covariance.SourceModelData.cutCov M r x y z *
      (dotR u x * dotR u y)| ≤
      (1 / 2 : ℝ≥0∞) *
        (ExpectationGaps.SourceModelData.fiveArmCore M r x y z * qWeight u x +
          ExpectationGaps.SourceModelData.fiveArmCore M r x y z * qWeight u y) := by
  calc
    ENNReal.ofReal |I58Covariance.SourceModelData.cutCov M r x y z *
        (dotR u x * dotR u y)| =
        ENNReal.ofReal |I58Covariance.SourceModelData.cutCov M r x y z| *
          ENNReal.ofReal |dotR u x * dotR u y| := by
      rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
    _ ≤ ExpectationGaps.SourceModelData.fiveArmCore M r x y z *
        ENNReal.ofReal ((1 / 2 : ℝ) * (dotR u x ^ 2 + dotR u y ^ 2)) :=
      mul_le_mul' (ofReal_abs_cutCov_le_fiveArmCore M r x y z)
        (ENNReal.ofReal_le_ofReal (I58.abs_mul_le_half _ _))
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / 2),
        ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), I58Covariance.SourceModelData.ofReal_half]
      simp only [qWeight]
      ring

/-- Fixed-`y` absolute T3 majorant, with no all-connected four-point event. -/
theorem absCrossT3_le_fiveArm (r : ℝ) (u : Fin M.d → ℝ) (y : M.V) :
    I58Covariance.SourceModelData.absCrossT3 M r u y ≤
      (1 / 2 : ℝ≥0∞) *
        (ExpectationGaps.SourceModelData.fiveArmWeighted M r
            (fun x => dotR u x ^ 2) y +
          fiveArmRelativeWeighted M r (fun x => dotR u x ^ 2) y) := by
  calc
    I58Covariance.SourceModelData.absCrossT3 M r u y = ∑' x, ∑' z,
        ENNReal.ofReal |I58Covariance.SourceModelData.cutCov M r x y z *
          (dotR u x * dotR u (z - y))| := rfl
    _ ≤ ∑' x, ∑' z, (1 / 2 : ℝ≥0∞) *
        (ExpectationGaps.SourceModelData.fiveArmCore M r x y z * qWeight u x +
          ExpectationGaps.SourceModelData.fiveArmCore M r x y z * qWeight u (z - y)) :=
      ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum fun z =>
        ofReal_abs_cutCov_T3_summand_le_fiveArmCore M r u x y z
    _ = _ := by
      simp only [ExpectationGaps.SourceModelData.fiveArmWeighted,
        fiveArmRelativeWeighted, qWeight, mul_add, ENNReal.tsum_add,
        ENNReal.tsum_mul_left]

/-- Fixed-`y` absolute T4 majorant, with no all-connected four-point event. -/
theorem absCrossT4_le_fiveArm (r : ℝ) (u : Fin M.d → ℝ) (y : M.V) :
    I58Covariance.SourceModelData.absCrossT4 M r u y ≤
      (1 / 2 : ℝ≥0∞) *
        (ExpectationGaps.SourceModelData.fiveArmWeighted M r
            (fun x => dotR u x ^ 2) y + qWeight u y *
          ExpectationGaps.SourceModelData.fiveArmWeighted M r (fun _ => 1) y) := by
  calc
    I58Covariance.SourceModelData.absCrossT4 M r u y = ∑' x, ∑' z,
        ENNReal.ofReal |I58Covariance.SourceModelData.cutCov M r x y z *
          (dotR u x * dotR u y)| := rfl
    _ ≤ ∑' x, ∑' z, (1 / 2 : ℝ≥0∞) *
        (ExpectationGaps.SourceModelData.fiveArmCore M r x y z * qWeight u x +
          ExpectationGaps.SourceModelData.fiveArmCore M r x y z * qWeight u y) :=
      ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum fun z =>
        ofReal_abs_cutCov_T4_summand_le_fiveArmCore M r u x y z
    _ = _ := by
      simp only [ExpectationGaps.SourceModelData.fiveArmWeighted, qWeight,
        mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.ofReal_one,
        mul_one]
      have hconst : (∑' x, ∑' z,
          ExpectationGaps.SourceModelData.fiveArmCore M r x y z *
            ENNReal.ofReal (dotR u y ^ 2)) =
          ENNReal.ofReal (dotR u y ^ 2) *
            ∑' x, ∑' z, ExpectationGaps.SourceModelData.fiveArmCore M r x y z := by
        calc
          (∑' x, ∑' z, ExpectationGaps.SourceModelData.fiveArmCore M r x y z *
              ENNReal.ofReal (dotR u y ^ 2)) =
              ∑' x, (∑' z, ExpectationGaps.SourceModelData.fiveArmCore M r x y z) *
                ENNReal.ofReal (dotR u y ^ 2) :=
            tsum_congr fun x => ENNReal.tsum_mul_right
          _ = (∑' x, ∑' z, ExpectationGaps.SourceModelData.fiveArmCore M r x y z) *
              ENNReal.ofReal (dotR u y ^ 2) := ENNReal.tsum_mul_right
          _ = _ := mul_comm _ _
      rw [hconst]

/-- Nonnegative Tonelli in five variables, as a single product sum. -/
theorem tsum_five_eq_product {α β γ δ ε : Type*}
    (f : α → β → γ → δ → ε → ℝ≥0∞) :
    (∑' a, ∑' b, ∑' c, ∑' d, ∑' e, f a b c d e) =
      ∑' p : α × β × γ × δ × ε,
        f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  symm
  simp only [ENNReal.tsum_prod']

/-- The relative-arm diagram in the literal `x,z,a,b,y` source order. -/
theorem relativeFiveArmGap_eq_source_order (r : ℝ) (u : Fin M.d → ℝ) :
    relativeFiveArmGap M r u = ∑' x, ∑' z, ∑' a, ∑' b, ∑' y,
      ballWeight M.S.ρ r y *
        ((M.cutTwoPointE r 0 a * M.cutTwoPointE r a x * M.cutTwoPointE r a b *
          M.cutTwoPointE r b y * M.cutTwoPointE r b z) * qWeight u (z - y)) := by
  let f : M.V → M.V → M.V → M.V → M.V → ℝ≥0∞ := fun y a b x z =>
    ballWeight M.S.ρ r y *
      ((M.cutTwoPointE r 0 a * M.cutTwoPointE r a x * M.cutTwoPointE r a b *
        M.cutTwoPointE r b y * M.cutTwoPointE r b z) * qWeight u (z - y))
  change relativeFiveArmGap M r u = ∑' x, ∑' z, ∑' a, ∑' b, ∑' y, f y a b x z
  have hstart : relativeFiveArmGap M r u =
      ∑' y, ∑' x, ∑' z, ∑' a, ∑' b, f y a b x z := by
    rw [relativeFiveArmGap]
    apply tsum_congr
    intro y
    simp only [fiveArmRelativeWeighted, ExpectationGaps.SourceModelData.fiveArmCore,
      qWeight, f]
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

/-- Exact H-graph reflection and translation: the global `q(z-y)` diagram is
the already-defined `q(x)` second five-arm gap.  No analytic comparison is
used, and the source-ball restriction is preserved by `y ↦ -y`. -/
theorem relativeFiveArmGap_eq_secondFiveArmGap (r : ℝ) (u : Fin M.d → ℝ) :
    relativeFiveArmGap M r u =
      ExpectationGaps.SourceModelData.secondFiveArmGap M r u := by
  rw [relativeFiveArmGap_eq_source_order,
    ExpectationGaps.SourceModelData.secondFiveArmGap_eq_source_order]
  let f : (M.V × M.V × M.V × M.V × M.V) → ℝ≥0∞ := fun p => match p with
    | (x, z, a, b, y) =>
      ballWeight M.S.ρ r y *
        ((M.cutTwoPointE r 0 a * M.cutTwoPointE r a x * M.cutTwoPointE r a b *
          M.cutTwoPointE r b y * M.cutTwoPointE r b z) * qWeight u (z - y))
  let g : (M.V × M.V × M.V × M.V × M.V) → ℝ≥0∞ := fun p => match p with
    | (x, z, a, b, y) =>
      ballWeight M.S.ρ r y *
        ((M.cutTwoPointE r 0 a * M.cutTwoPointE r a x * M.cutTwoPointE r a b *
          M.cutTwoPointE r b y * M.cutTwoPointE r b z) * qWeight u x)
  let e : (M.V × M.V × M.V × M.V × M.V) ≃ (M.V × M.V × M.V × M.V × M.V) :=
    { toFun := fun p => match p with
        | (x, z, a, b, y) => (z - y, x - y, b - y, a - y, -y)
      invFun := fun p => match p with
        | (x, z, a, b, y) => (z - y, x - y, b - y, a - y, -y)
      left_inv := by
        rintro ⟨x, z, a, b, y⟩
        simp only [Prod.mk.injEq]
        aesop
      right_inv := by
        rintro ⟨x, z, a, b, y⟩
        simp only [Prod.mk.injEq]
        aesop }
  rw [tsum_five_eq_product (fun x z a b y =>
      ballWeight M.S.ρ r y *
        ((M.cutTwoPointE r 0 a * M.cutTwoPointE r a x * M.cutTwoPointE r a b *
          M.cutTwoPointE r b y * M.cutTwoPointE r b z) * qWeight u (z - y))),
    tsum_five_eq_product (fun x z a b y =>
      ballWeight M.S.ρ r y *
        ((M.cutTwoPointE r 0 a * M.cutTwoPointE r a x * M.cutTwoPointE r a b *
          M.cutTwoPointE r b y * M.cutTwoPointE r b z) * qWeight u x))]
  change (∑' p, f p) = ∑' p, g p
  calc
    (∑' p, f p) = ∑' p, g (e p) := by
      apply tsum_congr
      rintro ⟨x, z, a, b, y⟩
      have htau (s t : M.V) : M.cutTwoPointE r (s - y) (t - y) =
          M.cutTwoPointE r s t := by
        rw [I512.cutoffTwoPointE_eq_sub M r (s - y) (t - y),
          I512.cutoffTwoPointE_eq_sub M r s t]
        have harg : t - y - (s - y) = t - s := by abel
        rw [harg]
      have h0 : M.cutTwoPointE r 0 (b - y) = M.cutTwoPointE r b y := by
        calc
          M.cutTwoPointE r 0 (b - y) = M.cutTwoPointE r y b := by
            simpa using htau y b
          _ = M.cutTwoPointE r b y := M.cutTwoPointE_comm r y b
      have h3 : M.cutTwoPointE r (b - y) (a - y) = M.cutTwoPointE r a b := by
        rw [htau b a, M.cutTwoPointE_comm r b a]
      have h4 : M.cutTwoPointE r (a - y) (-y) = M.cutTwoPointE r 0 a := by
        calc
          M.cutTwoPointE r (a - y) (-y) = M.cutTwoPointE r a 0 := by
            simpa using htau a 0
          _ = M.cutTwoPointE r 0 a := M.cutTwoPointE_comm r a 0
      change ballWeight M.S.ρ r y *
          ((M.cutTwoPointE r 0 a * M.cutTwoPointE r a x * M.cutTwoPointE r a b *
            M.cutTwoPointE r b y * M.cutTwoPointE r b z) * qWeight u (z - y)) =
        ballWeight M.S.ρ r (-y) *
          ((M.cutTwoPointE r 0 (b - y) * M.cutTwoPointE r (b - y) (z - y) *
            M.cutTwoPointE r (b - y) (a - y) * M.cutTwoPointE r (a - y) (-y) *
            M.cutTwoPointE r (a - y) (x - y)) * qWeight u (z - y))
      rw [I58Covariance.SourceModelData.ballWeight_neg, h0, htau b z, h3, h4, htau a x]
      ring
    _ = ∑' p, g p := Equiv.tsum_eq e g

/-- The T3 majorant is exactly the completed second five-arm gap. -/
theorem crossT3FiveArmGap_eq_secondFiveArmGap (r : ℝ) (u : Fin M.d → ℝ) :
    crossT3FiveArmGap M r u =
      ExpectationGaps.SourceModelData.secondFiveArmGap M r u := by
  rw [crossT3FiveArmGap, relativeFiveArmGap_eq_secondFiveArmGap]
  rw [← two_mul, one_div]
  exact ENNReal.inv_mul_cancel_left (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)

/-- Directional Cauchy--Schwarz transfers the accepted Euclidean second
five-arm estimate to the actual directional gap. -/
theorem secondFiveArmGap_le_uNormSq_mul_secondFiveArm (r : ℝ) (u : Fin M.d → ℝ) :
    ExpectationGaps.SourceModelData.secondFiveArmGap M r u ≤
      ENNReal.ofReal (I58.uNormSq u) * I513.secondFiveArm M r := by
  rw [ExpectationGaps.SourceModelData.secondFiveArmGap_eq_source_order,
    I513.secondFiveArm, I513.weightedFiveArm]
  calc
    (∑' x, ∑' z, ∑' a, ∑' b, ∑' y, ballWeight M.S.ρ r y *
        ((M.cutTwoPointE r 0 a * M.cutTwoPointE r a x * M.cutTwoPointE r a b *
          M.cutTwoPointE r b y * M.cutTwoPointE r b z) * qWeight u x)) ≤
        ∑' x, ∑' z, ∑' a, ∑' b, ∑' y, ENNReal.ofReal (I58.uNormSq u) *
          (if y ∈ M.ball r then
            ENNReal.ofReal (I512.sqEuclid x) * M.cutTwoPointE r 0 a *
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
          (M.cutTwoPointE r 0 a * M.cutTwoPointE r a x * M.cutTwoPointE r a b *
              M.cutTwoPointE r b y * M.cutTwoPointE r b z) * qWeight u x =
              qWeight u x * (M.cutTwoPointE r 0 a * M.cutTwoPointE r a x *
                M.cutTwoPointE r a b * M.cutTwoPointE r b y * M.cutTwoPointE r b z) := by ring
          _ ≤ (ENNReal.ofReal (I58.uNormSq u) * ENNReal.ofReal (I512.sqEuclid x)) *
              (M.cutTwoPointE r 0 a * M.cutTwoPointE r a x * M.cutTwoPointE r a b *
                M.cutTwoPointE r b y * M.cutTwoPointE r b z) :=
            mul_le_mul_of_nonneg_right
              (ExpectationGaps.SourceModelData.qWeight_le_uNormSq_mul_sqEuclid M u x) zero_le
          _ = ENNReal.ofReal (I58.uNormSq u) *
              (ENNReal.ofReal (I512.sqEuclid x) * M.cutTwoPointE r 0 a *
                M.cutTwoPointE r a x * M.cutTwoPointE r a b *
                  M.cutTwoPointE r b y * M.cutTwoPointE r b z) := by ring
      · have hρ : ¬M.S.ρ (toVec y) ≤ r := hy
        simp [ballWeight, hvec, hρ, hy]
    _ = ENNReal.ofReal (I58.uNormSq u) * ∑' x, ∑' z, ∑' a, ∑' b, ∑' y,
          (if y ∈ M.ball r then
            ENNReal.ofReal (I512.sqEuclid x) * M.cutTwoPointE r 0 a *
              M.cutTwoPointE r a x * M.cutTwoPointE r a b *
                M.cutTwoPointE r b y * M.cutTwoPointE r b z
          else 0) := by
      simp_rw [ENNReal.tsum_mul_left]

/-- Finiteness of the directional second gap follows from the Euclidean
analytic diagram, not from a convention about `toReal ⊤`. -/
theorem secondFiveArmGap_ne_top_of_secondFiveArm_ne_top (r : ℝ) (u : Fin M.d → ℝ)
    (hF : I513.secondFiveArm M r ≠ ⊤) :
    ExpectationGaps.SourceModelData.secondFiveArmGap M r u ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF)
    (secondFiveArmGap_le_uNormSq_mul_secondFiveArm M r u)

/-- Genuine gyration-moment finiteness from one finite cutoff first moment. -/
theorem gyrationMoment_ne_top_of_one {r : ℝ} (hr : 0 ≤ r)
    (h1 : M.cutMoment 1 r ≠ ⊤) : M2.gyrationMoment M r ≠ ⊤ := by
  rw [M2.DirectionalCovariance.gyrationMoment_eq_sum_coordinate_displacementMoment]
  exact ENNReal.sum_ne_top.mpr fun i _ =>
    M.displacementMoment_one_ne_top_of_one r hr h1 (Pi.single i 1)

/-- The accepted second analytic estimate applied to the directional gap. -/
theorem exists_secondFiveArmGap_error_bound
    (M : SourceModelData) (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (u : Fin M.d → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
      ExpectationGaps.SourceModelData.secondFiveArmGap M r u ≤
        ENNReal.ofReal (I58.uNormSq u) *
          (M2.gyrationMoment M r * ENNReal.ofReal
            (C * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ)))) := by
  obtain ⟨C, hC, hbound⟩ := I513.exists_secondFiveArm_error_bound M hreg hsub htop
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with r hr
  calc
    ExpectationGaps.SourceModelData.secondFiveArmGap M r u ≤
        ENNReal.ofReal (I58.uNormSq u) * I513.secondFiveArm M r :=
      secondFiveArmGap_le_uNormSq_mul_secondFiveArm M r u
    _ ≤ ENNReal.ofReal (I58.uNormSq u) *
        (M2.gyrationMoment M r * ENNReal.ofReal
          (C * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ)))) :=
      mul_le_mul_of_nonneg_left hr zero_le

/-- A uniform `r^(2α)` lower comparison, weakening only the Case-3 logarithm. -/
theorem exists_gyrationMoment_twoAlpha_lower (M : SourceModelData)
    (hreg : M.Case2HD ∨ M.Case3HD)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) :
    ∃ b r₀ : ℝ, 0 < b ∧ 1 ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
      ENNReal.ofReal (b * r ^ (2 * M.α)) ≤ M2.gyrationMoment M r := by
  rcases hreg with h2 | h3
  · exact I513.exists_gyrationMoment_lower_case2 M h2 hP
  · obtain ⟨b, r₀, hb, hr₀, hlower⟩ := I513.exists_gyrationMoment_lower_case3 M h3 hP
    refine ⟨b, max r₀ (Real.exp 1), hb, hr₀.le.trans (le_max_left _ _), fun r hr => ?_⟩
    have hrge : r₀ ≤ r := (le_max_left _ _).trans hr
    have hre : Real.exp 1 ≤ r := (le_max_right _ _).trans hr
    have hr0 : 0 < r := by linarith [Real.exp_pos 1]
    have hlog : 1 ≤ Real.log r := by
      have h := Real.log_le_log (Real.exp_pos 1) hre
      simpa only [Real.log_exp] using h
    calc
      ENNReal.ofReal (b * r ^ (2 * M.α)) ≤
          ENNReal.ofReal (b * r ^ (2 * M.α) * Real.log r) := by
        apply ENNReal.ofReal_le_ofReal
        calc
          b * r ^ (2 * M.α) = b * r ^ (2 * M.α) * 1 := (mul_one _).symm
          _ ≤ b * r ^ (2 * M.α) * Real.log r :=
            mul_le_mul_of_nonneg_left hlog
              (mul_nonneg hb.le (Real.rpow_nonneg hr0.le _))
      _ ≤ M2.gyrationMoment M r := hlower r hrge

/-- Absorb a pure `r^(d+3α)/log²` bound by the actual gyration moment. -/
theorem ofReal_polynomial_le_scaled_gyration_of_lower (M : SourceModelData)
    {r C₀ b : ℝ} (hC₀ : 0 < C₀) (hb : 0 < b) (hr0 : 0 < r)
    (hlower : ENNReal.ofReal (b * r ^ (2 * M.α)) ≤ M2.gyrationMoment M r) :
    ENNReal.ofReal (C₀ * (r ^ ((M.d : ℝ) + 3 * M.α) * (Real.log r) ^ (-2 : ℝ))) ≤
      M2.gyrationMoment M r * ENNReal.ofReal
        ((C₀ / b) * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))) := by
  have hpow : r ^ (2 * M.α) * r ^ ((M.d : ℝ) + M.α) =
      r ^ ((M.d : ℝ) + 3 * M.α) := by
    rw [← Real.rpow_add hr0]
    congr 1
    ring
  have hreal : C₀ * (r ^ ((M.d : ℝ) + 3 * M.α) * (Real.log r) ^ (-2 : ℝ)) =
      (b * r ^ (2 * M.α)) * ((C₀ / b) *
        (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))) := by
    symm
    calc
      (b * r ^ (2 * M.α)) * ((C₀ / b) *
          (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))) =
          C₀ * ((r ^ (2 * M.α) * r ^ ((M.d : ℝ) + M.α)) *
            (Real.log r) ^ (-2 : ℝ)) := by
        field_simp [hb.ne']
      _ = C₀ * (r ^ ((M.d : ℝ) + 3 * M.α) * (Real.log r) ^ (-2 : ℝ)) := by
        rw [hpow]
  calc
    ENNReal.ofReal (C₀ * (r ^ ((M.d : ℝ) + 3 * M.α) * (Real.log r) ^ (-2 : ℝ))) =
        ENNReal.ofReal ((b * r ^ (2 * M.α)) * ((C₀ / b) *
          (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ)))) := by rw [← hreal]
    _ = ENNReal.ofReal (b * r ^ (2 * M.α)) * ENNReal.ofReal ((C₀ / b) *
        (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))) := by
      rw [ENNReal.ofReal_mul (mul_nonneg hb.le (Real.rpow_nonneg hr0.le _))]
    _ ≤ M2.gyrationMoment M r * ENNReal.ofReal ((C₀ / b) *
        (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))) :=
      mul_le_mul' hlower le_rfl

/-- The first directional gap has the same gyration-scaled source order as the
second; the pure polynomial term is absorbed by the genuine I.5.11 lower bound. -/
theorem exists_firstFiveArmGap_scaled_error_bound
    (M : SourceModelData) (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (u : Fin M.d → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
      ExpectationGaps.SourceModelData.firstFiveArmGap M r u ≤
        ENNReal.ofReal (I58.uNormSq u) *
          (M2.gyrationMoment M r * ENNReal.ofReal
            (C * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ)))) := by
  have hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) := by
    simpa only [SourceModelData.cutMassReal] using
      I512.tendsto_cutMassReal_ratio_of_HD23 M hreg hsub htop
  obtain ⟨C₀, hC₀, hfirst⟩ :=
    ExpectationGaps.SourceModelData.exists_firstFiveArmGap_error_bound M hreg hsub htop u
  obtain ⟨b, r₀, hb, hr₀, hlower⟩ := exists_gyrationMoment_twoAlpha_lower M hreg hP
  refine ⟨C₀ / b, div_pos hC₀ hb, ?_⟩
  filter_upwards [hfirst, eventually_ge_atTop r₀, eventually_ge_atTop (2 : ℝ)] with r hf hr hr2
  have hr0 : 0 < r := by linarith
  have hpure := ofReal_polynomial_le_scaled_gyration_of_lower M hC₀ hb hr0 (hlower r hr)
  calc
    ExpectationGaps.SourceModelData.firstFiveArmGap M r u ≤ ENNReal.ofReal
        (I58.uNormSq u * (C₀ * (r ^ ((M.d : ℝ) + 3 * M.α) *
          (Real.log r) ^ (-2 : ℝ)))) := hf
    _ = ENNReal.ofReal (I58.uNormSq u) * ENNReal.ofReal
        (C₀ * (r ^ ((M.d : ℝ) + 3 * M.α) * (Real.log r) ^ (-2 : ℝ))) :=
      ENNReal.ofReal_mul (I58.uNormSq_nonneg u)
    _ ≤ ENNReal.ofReal (I58.uNormSq u) *
        (M2.gyrationMoment M r * ENNReal.ofReal
          ((C₀ / b) * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ)))) :=
      mul_le_mul_of_nonneg_left hpure zero_le

/-- Global absolute T3 majorant on the literal closed source ball. -/
theorem tsum_ballWeight_absCrossT3_le_crossT3FiveArmGap
    (r : ℝ) (u : Fin M.d → ℝ) :
    (∑' y, ballWeight M.S.ρ r y *
      I58Covariance.SourceModelData.absCrossT3 M r u y) ≤ crossT3FiveArmGap M r u := by
  rw [crossT3FiveArmGap, ExpectationGaps.SourceModelData.secondFiveArmGap,
    relativeFiveArmGap, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro y
  calc
    ballWeight M.S.ρ r y * I58Covariance.SourceModelData.absCrossT3 M r u y ≤
        ballWeight M.S.ρ r y * ((1 / 2 : ℝ≥0∞) *
          (ExpectationGaps.SourceModelData.fiveArmWeighted M r
              (fun x => dotR u x ^ 2) y +
            fiveArmRelativeWeighted M r (fun x => dotR u x ^ 2) y)) :=
      mul_le_mul_of_nonneg_left (absCrossT3_le_fiveArm M r u y) zero_le
    _ = (1 / 2 : ℝ≥0∞) *
        (ballWeight M.S.ρ r y * ExpectationGaps.SourceModelData.fiveArmWeighted M r
            (fun x => dotR u x ^ 2) y +
          ballWeight M.S.ρ r y * fiveArmRelativeWeighted M r
            (fun x => dotR u x ^ 2) y) := by ring

/-- Global absolute T4 majorant on the literal closed source ball. -/
theorem tsum_ballWeight_absCrossT4_le_crossT4FiveArmGap
    (r : ℝ) (u : Fin M.d → ℝ) :
    (∑' y, ballWeight M.S.ρ r y *
      I58Covariance.SourceModelData.absCrossT4 M r u y) ≤ crossT4FiveArmGap M r u := by
  rw [crossT4FiveArmGap, ExpectationGaps.SourceModelData.secondFiveArmGap,
    ExpectationGaps.SourceModelData.firstFiveArmGap,
    ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro y
  calc
    ballWeight M.S.ρ r y * I58Covariance.SourceModelData.absCrossT4 M r u y ≤
        ballWeight M.S.ρ r y * ((1 / 2 : ℝ≥0∞) *
          (ExpectationGaps.SourceModelData.fiveArmWeighted M r
              (fun x => dotR u x ^ 2) y + qWeight u y *
            ExpectationGaps.SourceModelData.fiveArmWeighted M r (fun _ => 1) y)) :=
      mul_le_mul_of_nonneg_left (absCrossT4_le_fiveArm M r u y) zero_le
    _ = (1 / 2 : ℝ≥0∞) *
        (ballWeight M.S.ρ r y * ExpectationGaps.SourceModelData.fiveArmWeighted M r
            (fun x => dotR u x ^ 2) y +
          ballWeight M.S.ρ r y * qWeight u y *
            ExpectationGaps.SourceModelData.fiveArmWeighted M r (fun _ => 1) y) := by ring


/-- Calibrated T3 majorant under exactly the fixed Case-2/Case-3 hypotheses. -/
theorem exists_crossT3FiveArmGap_error_bound
    (M : SourceModelData) (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (u : Fin M.d → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
      crossT3FiveArmGap M r u ≤ ENNReal.ofReal (I58.uNormSq u) *
        (M2.gyrationMoment M r * ENNReal.ofReal
          (C * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ)))) := by
  simpa only [crossT3FiveArmGap_eq_secondFiveArmGap] using
    exists_secondFiveArmGap_error_bound M hreg hsub htop u

/-- Calibrated T4 majorant, combining the two completed five-arm estimates. -/
theorem exists_crossT4FiveArmGap_error_bound
    (M : SourceModelData) (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (u : Fin M.d → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
      crossT4FiveArmGap M r u ≤ ENNReal.ofReal (I58.uNormSq u) *
        (M2.gyrationMoment M r * ENNReal.ofReal
          (C * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ)))) := by
  obtain ⟨C₂, hC₂, hsecond⟩ := exists_secondFiveArmGap_error_bound M hreg hsub htop u
  obtain ⟨C₁, hC₁, hfirst⟩ := exists_firstFiveArmGap_scaled_error_bound M hreg hsub htop u
  refine ⟨(C₂ + C₁) / 2, by positivity, ?_⟩
  filter_upwards [hsecond, hfirst, eventually_ge_atTop (1 : ℝ)] with r hs hf hr
  have hr0 : 0 < r := by linarith
  have hsp : 0 ≤ r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hr0.le _)
      (Real.rpow_nonneg (Real.log_nonneg hr) _)
  have hCreal : ((C₂ + C₁) / 2) *
      (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ)) =
      (1 / 2 : ℝ) * (C₂ * (r ^ ((M.d : ℝ) + M.α) *
          (Real.log r) ^ (-2 : ℝ)) + C₁ * (r ^ ((M.d : ℝ) + M.α) *
          (Real.log r) ^ (-2 : ℝ))) := by ring
  rw [crossT4FiveArmGap]
  calc
    (1 / 2 : ℝ≥0∞) *
        (ExpectationGaps.SourceModelData.secondFiveArmGap M r u +
          ExpectationGaps.SourceModelData.firstFiveArmGap M r u) ≤
        (1 / 2 : ℝ≥0∞) *
          ((ENNReal.ofReal (I58.uNormSq u) *
            (M2.gyrationMoment M r * ENNReal.ofReal
              (C₂ * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))))) +
          (ENNReal.ofReal (I58.uNormSq u) *
            (M2.gyrationMoment M r * ENNReal.ofReal
              (C₁ * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ)))))) :=
      mul_le_mul_of_nonneg_left (add_le_add hs hf) zero_le
    _ = ENNReal.ofReal (I58.uNormSq u) *
        (M2.gyrationMoment M r * ENNReal.ofReal
          (((C₂ + C₁) / 2) * (r ^ ((M.d : ℝ) + M.α) *
            (Real.log r) ^ (-2 : ℝ)))) := by
      rw [hCreal, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / 2),
        ENNReal.ofReal_add (mul_nonneg hC₂.le hsp) (mul_nonneg hC₁.le hsp),
        I58Covariance.SourceModelData.ofReal_half]
      ring

/-- Finite-real conversion for the actual signed T3 source-ball sum. -/
theorem abs_sum_crossT3_le_toReal_crossT3FiveArmGap (r : ℝ) (u : Fin M.d → ℝ)
    (hD : crossT3FiveArmGap M r u ≠ ⊤) :
    |∑ y ∈ (M.finite_ball r).toFinset,
      I58Covariance.SourceModelData.crossT3 M r u y| ≤
        (crossT3FiveArmGap M r u).toReal := by
  have hraw := tsum_ballWeight_absCrossT3_le_crossT3FiveArmGap M r u
  have htotal := ne_top_of_le_ne_top hD hraw
  calc
    |∑ y ∈ (M.finite_ball r).toFinset,
        I58Covariance.SourceModelData.crossT3 M r u y| ≤
        (∑' y, ballWeight M.S.ρ r y *
          I58Covariance.SourceModelData.absCrossT3 M r u y).toReal :=
      I58Covariance.SourceModelData.abs_sum_crossT3_le_toReal M r u htotal
    _ ≤ (crossT3FiveArmGap M r u).toReal := ENNReal.toReal_mono hD hraw

/-- Finite-real conversion for the actual signed T4 source-ball sum. -/
theorem abs_sum_crossT4_le_toReal_crossT4FiveArmGap (r : ℝ) (u : Fin M.d → ℝ)
    (hD : crossT4FiveArmGap M r u ≠ ⊤) :
    |∑ y ∈ (M.finite_ball r).toFinset,
      I58Covariance.SourceModelData.crossT4 M r u y| ≤
        (crossT4FiveArmGap M r u).toReal := by
  have hraw := tsum_ballWeight_absCrossT4_le_crossT4FiveArmGap M r u
  have htotal := ne_top_of_le_ne_top hD hraw
  calc
    |∑ y ∈ (M.finite_ball r).toFinset,
        I58Covariance.SourceModelData.crossT4 M r u y| ≤
        (∑' y, ballWeight M.S.ρ r y *
          I58Covariance.SourceModelData.absCrossT4 M r u y).toReal :=
      I58Covariance.SourceModelData.abs_sum_crossT4_le_toReal M r u htotal
    _ ≤ (crossT4FiveArmGap M r u).toReal := ENNReal.toReal_mono hD hraw

/-- Fixed-radius raw T3 interface consumed by the normalized assembly. -/
theorem abs_sum_crossT3_le_toReal_secondFiveArmGap (r : ℝ) (u : Fin M.d → ℝ)
    (hD : ExpectationGaps.SourceModelData.secondFiveArmGap M r u ≠ ⊤) :
    |∑ y ∈ (M.finite_ball r).toFinset,
      I58Covariance.SourceModelData.crossT3 M r u y| ≤
        (ExpectationGaps.SourceModelData.secondFiveArmGap M r u).toReal := by
  have hD' : crossT3FiveArmGap M r u ≠ ⊤ := by
    simpa only [crossT3FiveArmGap_eq_secondFiveArmGap] using hD
  simpa only [crossT3FiveArmGap_eq_secondFiveArmGap] using
    abs_sum_crossT3_le_toReal_crossT3FiveArmGap M r u hD'

/-- Fixed-radius raw T4 interface, with the source AM--GM factor `1/2`. -/
theorem abs_sum_crossT4_le_toReal_half_second_add_first
    (r : ℝ) (u : Fin M.d → ℝ)
    (hsecond : ExpectationGaps.SourceModelData.secondFiveArmGap M r u ≠ ⊤)
    (hfirst : ExpectationGaps.SourceModelData.firstFiveArmGap M r u ≠ ⊤) :
    |∑ y ∈ (M.finite_ball r).toFinset,
      I58Covariance.SourceModelData.crossT4 M r u y| ≤
        ((ExpectationGaps.SourceModelData.secondFiveArmGap M r u).toReal +
          (ExpectationGaps.SourceModelData.firstFiveArmGap M r u).toReal) / 2 := by
  have hD : crossT4FiveArmGap M r u ≠ ⊤ := by
    rw [crossT4FiveArmGap]
    exact ENNReal.mul_ne_top (by norm_num)
      (ENNReal.add_ne_top.mpr ⟨hsecond, hfirst⟩)
  calc
    |∑ y ∈ (M.finite_ball r).toFinset,
        I58Covariance.SourceModelData.crossT4 M r u y| ≤
        (crossT4FiveArmGap M r u).toReal :=
      abs_sum_crossT4_le_toReal_crossT4FiveArmGap M r u hD
    _ = ((ExpectationGaps.SourceModelData.secondFiveArmGap M r u).toReal +
          (ExpectationGaps.SourceModelData.firstFiveArmGap M r u).toReal) / 2 := by
      rw [crossT4FiveArmGap, ENNReal.toReal_mul, ENNReal.toReal_add hsecond hfirst]
      norm_num
      ring

/-- **First genuine signed cross-term estimate of I.5.13.**  The dominant
absolute sum is finite before the real `tsum` is bounded; no infinite
subtraction or `toReal ⊤ = 0` cancellation occurs. -/
theorem exists_crossT3_error_bound
    (M : SourceModelData) (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (u : Fin M.d → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
      |∑ y ∈ (M.finite_ball r).toFinset,
        I58Covariance.SourceModelData.crossT3 M r u y| ≤
        I58.uNormSq u * ((M2.gyrationMoment M r).toReal *
          (C * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ)))) := by
  have hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) := by
    simpa only [SourceModelData.cutMassReal] using
      I512.tendsto_cutMassReal_ratio_of_HD23 M hreg hsub htop
  obtain ⟨C, hC, hbound⟩ := exists_crossT3FiveArmGap_error_bound M hreg hsub htop u
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (2 : ℝ)] with r hb hr
  have hr0 : 0 < r := by linarith
  have h1 : M.cutMoment 1 r ≠ ⊤ := M.cutMoment_one_ne_top_of_asymptotic hP r
  have hg : M2.gyrationMoment M r ≠ ⊤ := gyrationMoment_ne_top_of_one M hr0.le h1
  have hsp : 0 ≤ C * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ)) :=
    mul_nonneg hC.le (mul_nonneg (Real.rpow_nonneg hr0.le _)
      (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _))
  have hmajor : ENNReal.ofReal (I58.uNormSq u) *
      (M2.gyrationMoment M r * ENNReal.ofReal
        (C * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ)))) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top hg ENNReal.ofReal_ne_top)
  have hD := ne_top_of_le_ne_top hmajor hb
  calc
    |∑ y ∈ (M.finite_ball r).toFinset,
        I58Covariance.SourceModelData.crossT3 M r u y| ≤
        (crossT3FiveArmGap M r u).toReal :=
      abs_sum_crossT3_le_toReal_crossT3FiveArmGap M r u hD
    _ ≤ (ENNReal.ofReal (I58.uNormSq u) *
        (M2.gyrationMoment M r * ENNReal.ofReal
          (C * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))))).toReal :=
      ENNReal.toReal_mono hmajor hb
    _ = I58.uNormSq u * ((M2.gyrationMoment M r).toReal *
        (C * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ)))) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (I58.uNormSq_nonneg u), ENNReal.toReal_ofReal hsp]

/-- **Second genuine signed cross-term estimate of I.5.13.** -/
theorem exists_crossT4_error_bound
    (M : SourceModelData) (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (u : Fin M.d → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
      |∑ y ∈ (M.finite_ball r).toFinset,
        I58Covariance.SourceModelData.crossT4 M r u y| ≤
        I58.uNormSq u * ((M2.gyrationMoment M r).toReal *
          (C * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ)))) := by
  have hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) := by
    simpa only [SourceModelData.cutMassReal] using
      I512.tendsto_cutMassReal_ratio_of_HD23 M hreg hsub htop
  obtain ⟨C, hC, hbound⟩ := exists_crossT4FiveArmGap_error_bound M hreg hsub htop u
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (2 : ℝ)] with r hb hr
  have hr0 : 0 < r := by linarith
  have h1 : M.cutMoment 1 r ≠ ⊤ := M.cutMoment_one_ne_top_of_asymptotic hP r
  have hg : M2.gyrationMoment M r ≠ ⊤ := gyrationMoment_ne_top_of_one M hr0.le h1
  have hsp : 0 ≤ C * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ)) :=
    mul_nonneg hC.le (mul_nonneg (Real.rpow_nonneg hr0.le _)
      (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _))
  have hmajor : ENNReal.ofReal (I58.uNormSq u) *
      (M2.gyrationMoment M r * ENNReal.ofReal
        (C * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ)))) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top hg ENNReal.ofReal_ne_top)
  have hD := ne_top_of_le_ne_top hmajor hb
  calc
    |∑ y ∈ (M.finite_ball r).toFinset,
        I58Covariance.SourceModelData.crossT4 M r u y| ≤
        (crossT4FiveArmGap M r u).toReal :=
      abs_sum_crossT4_le_toReal_crossT4FiveArmGap M r u hD
    _ ≤ (ENNReal.ofReal (I58.uNormSq u) *
        (M2.gyrationMoment M r * ENNReal.ofReal
          (C * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))))).toReal :=
      ENNReal.toReal_mono hmajor hb
    _ = I58.uNormSq u * ((M2.gyrationMoment M r).toReal *
        (C * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ)))) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (I58.uNormSq_nonneg u), ENNReal.toReal_ofReal hsp]

end SourceModelData
end PercLib.CriticalLRP.Orchestration.I513.CrossTerms

end
