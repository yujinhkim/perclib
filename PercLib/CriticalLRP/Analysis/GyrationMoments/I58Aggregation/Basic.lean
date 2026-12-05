module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58Canonical.Expansion
public import PercLib.CriticalLRP.I58Covariance.Main

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

open MeasureTheory Measure Finset Filter
open scoped ENNReal NNReal Topology

@[expose] public section

namespace PercLib.CriticalLRP.I58Aggregation

open PercLib.CriticalLRP Orchestration I58FluxTransport I58Canonical
open I58Covariance

attribute [local instance] Classical.propDecidable

/-- A finite extended-real absolute double sum gives genuine product summability. -/
theorem summable_prod_of_ofReal_abs_ne_top {α β : Type*} (f : α → β → ℝ)
    (h : (∑' a, ∑' b, ENNReal.ofReal |f a b|) ≠ ⊤) :
    Summable (fun p : α × β => f p.1 p.2) := by
  have hprod : (∑' p : α × β, ENNReal.ofReal |f p.1 p.2|) ≠ ⊤ := by
    rw [ENNReal.tsum_prod']
    exact h
  have habs : Summable fun p : α × β => |f p.1 p.2| := by
    have hs := ENNReal.summable_toReal hprod
    exact hs.congr fun p => ENNReal.toReal_ofReal (abs_nonneg _)
  exact Summable.of_abs habs

/-- Addition of two absolutely summable iterated real series, in their iterated form. -/
theorem tsum_tsum_add_of_abs_ne_top {α β : Type*} (f g : α → β → ℝ)
    (hf : (∑' a, ∑' b, ENNReal.ofReal |f a b|) ≠ ⊤)
    (hg : (∑' a, ∑' b, ENNReal.ofReal |g a b|) ≠ ⊤) :
    (∑' a, ∑' b, (f a b + g a b)) =
      (∑' a, ∑' b, f a b) + ∑' a, ∑' b, g a b := by
  have hfs := summable_prod_of_ofReal_abs_ne_top f hf
  have hgs := summable_prod_of_ofReal_abs_ne_top g hg
  calc
    (∑' a, ∑' b, (f a b + g a b)) = ∑' p : α × β, (f p.1 p.2 + g p.1 p.2) :=
      ((hfs.add hgs).tsum_prod).symm
    _ = (∑' p : α × β, f p.1 p.2) + ∑' p : α × β, g p.1 p.2 := hfs.tsum_add hgs
    _ = (∑' a, ∑' b, f a b) + ∑' a, ∑' b, g a b := by
      rw [hfs.tsum_prod, hgs.tsum_prod]

namespace Orchestration.SourceModelData

variable (M : SourceModelData)

/-- The weighted two-point first absolute moment at the origin is finite whenever the
ordinary first cutoff moment is finite. -/
theorem tsum_cutTwoPoint_mul_abs_dot_ne_top (u : Fin M.d → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h1 : M.cutMoment 1 r ≠ ⊤) :
    (∑' x : M.V, ENNReal.ofReal (M.cutTwoPoint r 0 x * |dotR u x|)) ≠ ⊤ := by
  have h2 : M2.displacementMoment M 1 r u ≠ ⊤ :=
    M.displacementMoment_one_ne_top_of_one r hr h1 u
  have hle : (∑' x : M.V, ENNReal.ofReal (M.cutTwoPoint r 0 x * |dotR u x|)) ≤
      M.cutMoment 1 r + M2.displacementMoment M 1 r u := by
    calc
      (∑' x : M.V, ENNReal.ofReal (M.cutTwoPoint r 0 x * |dotR u x|)) ≤
          ∑' x : M.V, (ENNReal.ofReal (M.cutTwoPoint r 0 x) +
            ENNReal.ofReal (dotR u x ^ 2) * M.cutTwoPointE r 0 x) := by
        apply ENNReal.tsum_le_tsum
        intro x
        have hT : 0 ≤ M.cutTwoPoint r 0 x := M.cutTwoPoint_nonneg r 0 x
        have hd : |dotR u x| ≤ 1 + dotR u x ^ 2 := by
          nlinarith [sq_nonneg (|dotR u x| - 1), sq_abs (dotR u x)]
        calc
          ENNReal.ofReal (M.cutTwoPoint r 0 x * |dotR u x|) ≤
              ENNReal.ofReal (M.cutTwoPoint r 0 x * (1 + dotR u x ^ 2)) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hd hT)
          _ = ENNReal.ofReal (M.cutTwoPoint r 0 x) +
              ENNReal.ofReal (M.cutTwoPoint r 0 x * dotR u x ^ 2) := by
            rw [mul_add, mul_one, ENNReal.ofReal_add hT (mul_nonneg hT (sq_nonneg _))]
          _ = ENNReal.ofReal (M.cutTwoPoint r 0 x) +
              ENNReal.ofReal (dotR u x ^ 2) * M.cutTwoPointE r 0 x := by
            rw [ENNReal.ofReal_mul hT, M.cutTwoPointE_eq_ofReal]
            ring
      _ = (∑' x : M.V, ENNReal.ofReal (M.cutTwoPoint r 0 x)) +
          ∑' x : M.V, ENNReal.ofReal (dotR u x ^ 2) * M.cutTwoPointE r 0 x :=
        ENNReal.tsum_add
      _ = M.cutMoment 1 r + M2.displacementMoment M 1 r u := by
        rw [M.tsum_ofReal_cutTwoPoint_eq_cutMoment, M2.displacementMoment_eq_tsum]
        congr 1
        apply tsum_congr
        intro x
        simp only [Nat.mul_one, pow_two]
        rw [M2.cutTwoPointE_eq_production]
        congr 2
        exact congrArg (fun a : ℝ => a * a)
          (PercLib.CriticalLRP.I58Covariance.SourceModelData.dotR_eq_M2_dot M u x)
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) hle

/-- Translation identifies the rooted and origin weighted two-point absolute moments. -/
theorem tsum_cutTwoPoint_rooted_mul_abs_dot_sub (r : ℝ) (u : Fin M.d → ℝ)
    (y : M.V) :
    (∑' z : M.V, ENNReal.ofReal (M.cutTwoPoint r y z * |dotR u (z - y)|)) =
      ∑' x : M.V, ENNReal.ofReal (M.cutTwoPoint r 0 x * |dotR u x|) := by
  calc
    (∑' z : M.V, ENNReal.ofReal (M.cutTwoPoint r y z * |dotR u (z - y)|)) =
        ∑' x : M.V, ENNReal.ofReal
          (M.cutTwoPoint r y (x + y) * |dotR u ((x + y) - y)|) :=
      (Equiv.tsum_eq (Equiv.addRight y)
        (fun z : M.V => ENNReal.ofReal (M.cutTwoPoint r y z * |dotR u (z - y)|))).symm
    _ = ∑' x : M.V, ENNReal.ofReal (M.cutTwoPoint r 0 x * |dotR u x|) := by
      apply tsum_congr
      intro x
      rw [M.cutTwoPoint_eq_sub]
      congr 2
      · congr 1
        abel
      · congr 1
        abel


/-- The first absolute moment is finite at every root, not just at the origin. -/
theorem tsum_cutTwoPoint_rooted_mul_abs_dot_sub_ne_top (u : Fin M.d → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (h1 : M.cutMoment 1 r ≠ ⊤) (y : M.V) :
    (∑' z : M.V, ENNReal.ofReal (M.cutTwoPoint r y z * |dotR u (z - y)|)) ≠ ⊤ := by
  rw [tsum_cutTwoPoint_rooted_mul_abs_dot_sub]
  exact tsum_cutTwoPoint_mul_abs_dot_ne_top M u hr h1

/-- Every rooted row of the real cutoff two-point function sums to the first cutoff moment. -/
theorem tsum_ofReal_cutTwoPoint_rooted_eq_cutMoment (r : ℝ) (y : M.V) :
    (∑' z : M.V, ENNReal.ofReal (M.cutTwoPoint r y z)) = M.cutMoment 1 r := by
  calc
    (∑' z : M.V, ENNReal.ofReal (M.cutTwoPoint r y z)) =
        ∑' x : M.V, ENNReal.ofReal (M.cutTwoPoint r y (x + y)) :=
      (Equiv.tsum_eq (Equiv.addRight y)
        (fun z : M.V => ENNReal.ofReal (M.cutTwoPoint r y z))).symm
    _ = ∑' x : M.V, ENNReal.ofReal (M.cutTwoPoint r 0 x) := by
      apply tsum_congr
      intro x
      rw [M.cutTwoPoint_eq_sub]
      congr 2
      abel
    _ = M.cutMoment 1 r := M.tsum_ofReal_cutTwoPoint_eq_cutMoment r

/-- The independent-product T3 family has a finite absolute double sum.  In particular
its iterated real `tsum` is a bona fide summable product series. -/
theorem independentT3_abs_ne_top (u : Fin M.d → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h1 : M.cutMoment 1 r ≠ ⊤) (y : M.V) :
    (∑' x : M.V, ∑' z : M.V, ENNReal.ofReal |(M.cutTwoPoint r 0 x * M.cutTwoPoint r y z) *
        (dotR u x * dotR u (z - y))|) ≠ ⊤ := by
  have heq : (∑' x : M.V, ∑' z : M.V, ENNReal.ofReal |(M.cutTwoPoint r 0 x * M.cutTwoPoint r y z) *
        (dotR u x * dotR u (z - y))|) =
      (∑' x : M.V, ENNReal.ofReal (M.cutTwoPoint r 0 x * |dotR u x|)) *
        ∑' z : M.V, ENNReal.ofReal (M.cutTwoPoint r y z * |dotR u (z - y)|) := by
    calc
      (∑' x : M.V, ∑' z : M.V, ENNReal.ofReal |(M.cutTwoPoint r 0 x * M.cutTwoPoint r y z) *
          (dotR u x * dotR u (z - y))|) =
          ∑' x : M.V, ENNReal.ofReal (M.cutTwoPoint r 0 x * |dotR u x|) *
            ∑' z : M.V, ENNReal.ofReal (M.cutTwoPoint r y z * |dotR u (z - y)|) := by
        apply tsum_congr
        intro x
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro z
        have hTx : 0 ≤ M.cutTwoPoint r 0 x := M.cutTwoPoint_nonneg r 0 x
        have hTz : 0 ≤ M.cutTwoPoint r y z := M.cutTwoPoint_nonneg r y z
        calc
          ENNReal.ofReal |(M.cutTwoPoint r 0 x * M.cutTwoPoint r y z) *
              (dotR u x * dotR u (z - y))| =
              ENNReal.ofReal ((M.cutTwoPoint r 0 x * |dotR u x|) *
                (M.cutTwoPoint r y z * |dotR u (z - y)|)) := by
            congr 1
            simp only [abs_mul, abs_of_nonneg hTx, abs_of_nonneg hTz]
            ring
          _ = ENNReal.ofReal (M.cutTwoPoint r 0 x * |dotR u x|) *
              ENNReal.ofReal (M.cutTwoPoint r y z * |dotR u (z - y)|) :=
            ENNReal.ofReal_mul (mul_nonneg hTx (abs_nonneg _))
      _ = _ := ENNReal.tsum_mul_right
  rw [heq]
  exact ENNReal.mul_ne_top (tsum_cutTwoPoint_mul_abs_dot_ne_top M u hr h1)
    (tsum_cutTwoPoint_rooted_mul_abs_dot_sub_ne_top M u hr h1 y)


/-- The independent-product T4 family also has a finite absolute double sum. -/
theorem independentT4_abs_ne_top (u : Fin M.d → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h1 : M.cutMoment 1 r ≠ ⊤) (y : M.V) :
    (∑' x : M.V, ∑' z : M.V, ENNReal.ofReal |(M.cutTwoPoint r 0 x * M.cutTwoPoint r y z) *
      (dotR u x * dotR u y)|) ≠ ⊤ := by
  have hinner : ∀ x : M.V,
      (∑' z : M.V, ENNReal.ofReal |(M.cutTwoPoint r 0 x * M.cutTwoPoint r y z) *
        (dotR u x * dotR u y)|) =
        ENNReal.ofReal (M.cutTwoPoint r 0 x * |dotR u x * dotR u y|) *
          M.cutMoment 1 r := by
    intro x
    calc
      (∑' z : M.V, ENNReal.ofReal |(M.cutTwoPoint r 0 x * M.cutTwoPoint r y z) *
          (dotR u x * dotR u y)|) =
          ∑' z : M.V, ENNReal.ofReal (M.cutTwoPoint r 0 x * |dotR u x * dotR u y|) *
            ENNReal.ofReal (M.cutTwoPoint r y z) := by
        apply tsum_congr
        intro z
        have hTx : 0 ≤ M.cutTwoPoint r 0 x := M.cutTwoPoint_nonneg r 0 x
        have hTz : 0 ≤ M.cutTwoPoint r y z := M.cutTwoPoint_nonneg r y z
        calc
          ENNReal.ofReal |(M.cutTwoPoint r 0 x * M.cutTwoPoint r y z) *
              (dotR u x * dotR u y)| =
              ENNReal.ofReal ((M.cutTwoPoint r 0 x * |dotR u x * dotR u y|) *
                M.cutTwoPoint r y z) := by
            congr 1
            simp only [abs_mul, abs_of_nonneg hTx, abs_of_nonneg hTz]
            ring
          _ = _ := ENNReal.ofReal_mul (mul_nonneg hTx (abs_nonneg _))
      _ = ENNReal.ofReal (M.cutTwoPoint r 0 x * |dotR u x * dotR u y|) *
          ∑' z : M.V, ENNReal.ofReal (M.cutTwoPoint r y z) := ENNReal.tsum_mul_left
      _ = _ := by rw [tsum_ofReal_cutTwoPoint_rooted_eq_cutMoment]
  have heq : (∑' x : M.V, ∑' z : M.V, ENNReal.ofReal |(M.cutTwoPoint r 0 x * M.cutTwoPoint r y z) * (dotR u x * dotR u y)|) =
      (ENNReal.ofReal |dotR u y| *
        ∑' x : M.V, ENNReal.ofReal (M.cutTwoPoint r 0 x * |dotR u x|)) *
        M.cutMoment 1 r := by
    calc
      (∑' x : M.V, ∑' z : M.V, ENNReal.ofReal |(M.cutTwoPoint r 0 x * M.cutTwoPoint r y z) * (dotR u x * dotR u y)|) =
          ∑' x : M.V, ENNReal.ofReal (M.cutTwoPoint r 0 x * |dotR u x * dotR u y|) *
            M.cutMoment 1 r := tsum_congr hinner
      _ = (∑' x : M.V,
          ENNReal.ofReal (M.cutTwoPoint r 0 x * |dotR u x * dotR u y|)) *
          M.cutMoment 1 r := ENNReal.tsum_mul_right
      _ = (∑' x : M.V, ENNReal.ofReal |dotR u y| *
          ENNReal.ofReal (M.cutTwoPoint r 0 x * |dotR u x|)) * M.cutMoment 1 r := by
        congr 1
        apply tsum_congr
        intro x
        have hTx : 0 ≤ M.cutTwoPoint r 0 x := M.cutTwoPoint_nonneg r 0 x
        rw [ENNReal.ofReal_mul hTx, abs_mul]
        have hd : 0 ≤ |dotR u x| := abs_nonneg _
        rw [ENNReal.ofReal_mul hd, ENNReal.ofReal_mul hTx]
        ring
      _ = _ := by rw [ENNReal.tsum_mul_left]
  rw [heq]
  exact ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (tsum_cutTwoPoint_mul_abs_dot_ne_top M u hr h1)) h1


/-- A finite ball-weighted sum bounds each term at a site of the closed source ball. -/
theorem ne_top_of_tsum_ballWeight_ne_top_of_mem (A : M.V → ℝ≥0∞) (r : ℝ)
    (h : (∑' y, ballWeight M.S.ρ r y * A y) ≠ ⊤) {y : M.V} (hy : y ∈ M.ball r) :
    A y ≠ ⊤ := by
  have hyw : ballWeight M.S.ρ r y = 1 := by
    have hy' : M.S.ρ (toVec y) ≤ r := hy
    change (if M.S.ρ (toVec y) ≤ r then (1 : ℝ≥0∞) else 0) = 1
    rw [ite_eq_left hy']
  have hle : A y ≤ ∑' y, ballWeight M.S.ρ r y * A y := by
    calc
      A y = ballWeight M.S.ρ r y * A y := by rw [hyw, one_mul]
      _ ≤ _ := ENNReal.le_tsum (f := fun y : M.V => ballWeight M.S.ρ r y * A y) y
  exact ne_top_of_le_ne_top h hle

/-- Finite covariance absolute sums for T3 at each site of the source ball. -/
theorem absCrossT3_ne_top_of_mem_ball (u : Fin M.d → ℝ) {r C : ℝ} (hr : 0 ≤ r)
    (hC : 0 ≤ C) (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2)
    (h1 : M.cutMoment 1 r ≠ ⊤) {y : M.V} (hy : y ∈ M.ball r) :
    I58Covariance.SourceModelData.absCrossT3 M r u y ≠ ⊤ := by
  have hmajor : ENNReal.ofReal (C * r ^ 2 + 1) * M.cutMoment 5 r ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (cutMoment_ne_top_of_one M r h1 5)
  have hle : (∑' y, ballWeight M.S.ρ r y *
      I58Covariance.SourceModelData.absCrossT3 M r u y) ≤
      ENNReal.ofReal (C * r ^ 2 + 1) * M.cutMoment 5 r :=
    (I58Covariance.SourceModelData.tsum_ballWeight_absCrossT3_le M r u).trans
      (I58Covariance.SourceModelData.tsum_connectedX_le_cutMoment_five M u hr hC hCle)
  exact ne_top_of_tsum_ballWeight_ne_top_of_mem M _ r
    (ne_top_of_le_ne_top hmajor hle) hy

/-- Finite covariance absolute sums for T4 at each site of the source ball. -/
theorem absCrossT4_ne_top_of_mem_ball (u : Fin M.d → ℝ) {r C : ℝ} (hr : 0 ≤ r)
    (hC : 0 ≤ C) (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2)
    (h1 : M.cutMoment 1 r ≠ ⊤) {y : M.V} (hy : y ∈ M.ball r) :
    I58Covariance.SourceModelData.absCrossT4 M r u y ≠ ⊤ := by
  have h5 : ENNReal.ofReal (C * r ^ 2 + 1) * M.cutMoment 5 r ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (cutMoment_ne_top_of_one M r h1 5)
  have h3 : ENNReal.ofReal (C * r ^ 2) * M.cutMoment 3 r ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (cutMoment_ne_top_of_one M r h1 3)
  have hmajor : (1 / 2 : ℝ≥0∞) *
      (ENNReal.ofReal (C * r ^ 2 + 1) * M.cutMoment 5 r +
        ENNReal.ofReal (C * r ^ 2) * M.cutMoment 3 r) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨h5, h3⟩)
  have hmoms : (1 / 2 : ℝ≥0∞) *
      ((∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball r) *
        spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r)) +
       ∫⁻ ω, clusterVol ω 0 ^ 2 *
        I58Covariance.spatialMomentInENN (fun y => dotR u y ^ 2) 0 (M.ball r) ω
          ∂(M.cutLaw r)) ≤
      (1 / 2 : ℝ≥0∞) *
        (ENNReal.ofReal (C * r ^ 2 + 1) * M.cutMoment 5 r +
          ENNReal.ofReal (C * r ^ 2) * M.cutMoment 3 r) :=
    mul_le_mul_of_nonneg_left
      (add_le_add (I58Covariance.SourceModelData.tsum_connectedX_le_cutMoment_five M u hr hC hCle)
        (I58Covariance.SourceModelData.tsum_connectedY_le_cutMoment_three M u hC hCle)) zero_le
  have hle := (I58Covariance.SourceModelData.tsum_ballWeight_absCrossT4_le M r u).trans hmoms
  exact ne_top_of_tsum_ballWeight_ne_top_of_mem M _ r
    (ne_top_of_le_ne_top hmajor hle) hy


/-- Literal raw = covariance + independent-product identification for T3.  Both absolute
family sums are hypotheses here, so no nonsummable zero-`tsum` convention is used. -/
theorem rawT3_eq_crossT3_add_independentT3 (r : ℝ) (u : Fin M.d → ℝ) (y : M.V)
    (hc : I58Covariance.SourceModelData.absCrossT3 M r u y ≠ ⊤)
    (hi : (∑' x : M.V, ∑' z : M.V, ENNReal.ofReal |(M.cutTwoPoint r 0 x * M.cutTwoPoint r y z) *
        (dotR u x * dotR u (z - y))|) ≠ ⊤) :
    (∑' x : M.V, ∑' z : M.V, (M.cutLaw r).real (pairDisjSet (0 : M.V) x y z) *
      (dotR u x * dotR u (z - y))) =
      I58Covariance.SourceModelData.crossT3 M r u y + independentT3 M r u y := by
  have hadd := tsum_tsum_add_of_abs_ne_top
    (fun x z : M.V => I58Covariance.SourceModelData.cutCov M r x y z *
      (dotR u x * dotR u (z - y)))
    (fun x z : M.V => (M.cutTwoPoint r 0 x * M.cutTwoPoint r y z) *
      (dotR u x * dotR u (z - y))) hc hi
  calc
    (∑' x : M.V, ∑' z : M.V, (M.cutLaw r).real (pairDisjSet (0 : M.V) x y z) *
        (dotR u x * dotR u (z - y))) =
        ∑' x : M.V, ∑' z : M.V,
          (I58Covariance.SourceModelData.cutCov M r x y z *
            (dotR u x * dotR u (z - y)) +
           (M.cutTwoPoint r 0 x * M.cutTwoPoint r y z) *
            (dotR u x * dotR u (z - y))) := by
      apply tsum_congr
      intro x
      apply tsum_congr
      intro z
      unfold I58Covariance.SourceModelData.cutCov
      ring
    _ = _ := hadd

/-- Literal raw = covariance + independent-product identification for T4. -/
theorem rawT4_eq_crossT4_add_independentT4 (r : ℝ) (u : Fin M.d → ℝ) (y : M.V)
    (hc : I58Covariance.SourceModelData.absCrossT4 M r u y ≠ ⊤)
    (hi : (∑' x : M.V, ∑' z : M.V, ENNReal.ofReal |(M.cutTwoPoint r 0 x * M.cutTwoPoint r y z) * (dotR u x * dotR u y)|) ≠ ⊤) :
    (∑' x : M.V, ∑' z : M.V, (M.cutLaw r).real (pairDisjSet (0 : M.V) x y z) *
      (dotR u x * dotR u y)) =
      I58Covariance.SourceModelData.crossT4 M r u y + independentT4 M r u y := by
  have hadd := tsum_tsum_add_of_abs_ne_top
    (fun x z : M.V => I58Covariance.SourceModelData.cutCov M r x y z *
      (dotR u x * dotR u y))
    (fun x z : M.V => (M.cutTwoPoint r 0 x * M.cutTwoPoint r y z) *
      (dotR u x * dotR u y)) hc hi
  calc
    (∑' x : M.V, ∑' z : M.V, (M.cutLaw r).real (pairDisjSet (0 : M.V) x y z) *
        (dotR u x * dotR u y)) =
        ∑' x : M.V, ∑' z : M.V,
          (I58Covariance.SourceModelData.cutCov M r x y z * (dotR u x * dotR u y) +
           (M.cutTwoPoint r 0 x * M.cutTwoPoint r y z) * (dotR u x * dotR u y)) := by
      apply tsum_congr
      intro x
      apply tsum_congr
      intro z
      unfold I58Covariance.SourceModelData.cutCov
      ring
    _ = _ := hadd

/-- On one finite-first-moment cutoff law, the raw T3 family is genuinely product-summable
at every source-ball site. -/
theorem rawT3_summable_of_one {r : ℝ} (hr : 0 ≤ r) (h1 : M.cutMoment 1 r ≠ ⊤)
    (u : Fin M.d → ℝ) {y : M.V} (hy : y ∈ M.ball r) :
    Summable (fun p : M.V × M.V =>
      (M.cutLaw r).real (pairDisjSet (0 : M.V) p.1 y p.2) *
        (dotR u p.1 * dotR u (p.2 - y))) := by
  obtain ⟨C, hC, hCle⟩ := M.exists_directional_sq_le_srcNorm u
  have hc := summable_prod_of_ofReal_abs_ne_top
    (fun x z : M.V => I58Covariance.SourceModelData.cutCov M r x y z *
      (dotR u x * dotR u (z - y))) (absCrossT3_ne_top_of_mem_ball M u hr hC hCle h1 hy)
  have hi := summable_prod_of_ofReal_abs_ne_top
    (fun x z : M.V => (M.cutTwoPoint r 0 x * M.cutTwoPoint r y z) *
      (dotR u x * dotR u (z - y))) (independentT3_abs_ne_top M u hr h1 y)
  apply (hc.add hi).congr
  rintro ⟨x, z⟩
  unfold I58Covariance.SourceModelData.cutCov
  ring

/-- The T4 raw family is genuinely product-summable on the same domain. -/
theorem rawT4_summable_of_one {r : ℝ} (hr : 0 ≤ r) (h1 : M.cutMoment 1 r ≠ ⊤)
    (u : Fin M.d → ℝ) {y : M.V} (hy : y ∈ M.ball r) :
    Summable (fun p : M.V × M.V =>
      (M.cutLaw r).real (pairDisjSet (0 : M.V) p.1 y p.2) *
        (dotR u p.1 * dotR u y)) := by
  obtain ⟨C, hC, hCle⟩ := M.exists_directional_sq_le_srcNorm u
  have hc := summable_prod_of_ofReal_abs_ne_top
    (fun x z : M.V => I58Covariance.SourceModelData.cutCov M r x y z *
      (dotR u x * dotR u y)) (absCrossT4_ne_top_of_mem_ball M u hr hC hCle h1 hy)
  have hi := summable_prod_of_ofReal_abs_ne_top
    (fun x z : M.V => (M.cutTwoPoint r 0 x * M.cutTwoPoint r y z) *
      (dotR u x * dotR u y)) (independentT4_abs_ne_top M u hr h1 y)
  apply (hc.add hi).congr
  rintro ⟨x, z⟩
  unfold I58Covariance.SourceModelData.cutCov
  ring

/-- At the genuine loop-safe cutoff law, raw T3 is exactly its covariance term: the
independent product is first shown summable, and only then set to its proved value zero. -/
theorem rawT3_eq_crossT3_of_one {r : ℝ} (hr : 0 ≤ r) (h1 : M.cutMoment 1 r ≠ ⊤)
    (u : Fin M.d → ℝ) {y : M.V} (hy : y ∈ M.ball r) :
    (∑' x : M.V, ∑' z : M.V, (M.cutLaw r).real (pairDisjSet (0 : M.V) x y z) *
      (dotR u x * dotR u (z - y))) =
      I58Covariance.SourceModelData.crossT3 M r u y := by
  obtain ⟨C, hC, hCle⟩ := M.exists_directional_sq_le_srcNorm u
  rw [rawT3_eq_crossT3_add_independentT3 M r u y
    (absCrossT3_ne_top_of_mem_ball M u hr hC hCle h1 hy)
    (independentT3_abs_ne_top M u hr h1 y), independentT3_eq_zero, add_zero]

/-- At the genuine loop-safe cutoff law, raw T4 is exactly its covariance term. -/
theorem rawT4_eq_crossT4_of_one {r : ℝ} (hr : 0 ≤ r) (h1 : M.cutMoment 1 r ≠ ⊤)
    (u : Fin M.d → ℝ) {y : M.V} (hy : y ∈ M.ball r) :
    (∑' x : M.V, ∑' z : M.V, (M.cutLaw r).real (pairDisjSet (0 : M.V) x y z) *
      (dotR u x * dotR u y)) =
      I58Covariance.SourceModelData.crossT4 M r u y := by
  obtain ⟨C, hC, hCle⟩ := M.exists_directional_sq_le_srcNorm u
  rw [rawT4_eq_crossT4_add_independentT4 M r u y
    (absCrossT4_ne_top_of_mem_ball M u hr hC hCle h1 hy)
    (independentT4_abs_ne_top M u hr h1 y), independentT4_eq_zero, add_zero]


/-- The three real connection indicators are exactly the indicator of `pairDisjSet`. -/
theorem discR_connR_eq_pairDisj_indicator (x y z : M.V) (ω : Config M.V) :
    discR y 0 ω * (connR 0 x ω * connR y z ω) =
      (pairDisjSet (0 : M.V) x y z).indicator (fun _ => (1 : ℝ)) ω := by
  have hsymm : Connects ω y 0 ↔ Connects ω 0 y := ⟨connects_symm, connects_symm⟩
  by_cases hx : Connects ω 0 x <;> by_cases hy : Connects ω 0 y <;>
    by_cases hz : Connects ω y z
  all_goals simp [connR, discR, pairDisjSet, connSet, hsymm, hx, hy, hz]

/-- Exact integral of a constant times the three connection indicators. -/
theorem integral_pairDisj_weighted (M : SourceModelData) (r : ℝ) (x y z : M.V) (a : ℝ) :
    (∫ ω, a * (discR y 0 ω * (connR 0 x ω * connR y z ω)) ∂(M.cutLaw r)) =
      (M.cutLaw r).real (pairDisjSet (0 : M.V) x y z) * a := by
  calc
    (∫ ω, a * (discR y 0 ω * (connR 0 x ω * connR y z ω)) ∂(M.cutLaw r)) =
        ∫ ω, a * (pairDisjSet (0 : M.V) x y z).indicator (fun _ => (1 : ℝ)) ω
          ∂(M.cutLaw r) := integral_congr_ae (Filter.Eventually.of_forall fun ω => by
          dsimp only
          rw [discR_connR_eq_pairDisj_indicator])
    _ = a * ∫ ω, (pairDisjSet (0 : M.V) x y z).indicator (fun _ => (1 : ℝ)) ω
          ∂(M.cutLaw r) := integral_const_mul _ _
    _ = _ := by
      have hi := integral_indicator_const (μ := M.cutLaw r) (1 : ℝ)
        (measurableSet_pairDisjSet 0 x y z)
      rw [hi]
      ring

/-- Exact integral of the norm of the same weighted indicator. -/
theorem integral_norm_pairDisj_weighted (M : SourceModelData) (r : ℝ) (x y z : M.V)
    (a : ℝ) :
    (∫ ω, ‖a * (discR y 0 ω * (connR 0 x ω * connR y z ω))‖ ∂(M.cutLaw r)) =
      |(M.cutLaw r).real (pairDisjSet (0 : M.V) x y z) * a| := by
  have hpoint : ∀ ω : Config M.V,
      ‖a * (discR y 0 ω * (connR 0 x ω * connR y z ω))‖ =
        |a| * (pairDisjSet (0 : M.V) x y z).indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    rw [discR_connR_eq_pairDisj_indicator]
    by_cases hmem : ω ∈ pairDisjSet (0 : M.V) x y z <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, hmem, Real.norm_eq_abs]
  calc
    (∫ ω, ‖a * (discR y 0 ω * (connR 0 x ω * connR y z ω))‖ ∂(M.cutLaw r)) =
        ∫ ω, |a| * (pairDisjSet (0 : M.V) x y z).indicator (fun _ => (1 : ℝ)) ω
          ∂(M.cutLaw r) := integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = |a| * (M.cutLaw r).real (pairDisjSet (0 : M.V) x y z) := by
      rw [integral_const_mul]
      have hi := integral_indicator_const (μ := M.cutLaw r) (1 : ℝ)
        (measurableSet_pairDisjSet 0 x y z)
      rw [hi]
      simp only [smul_eq_mul, mul_one]
    _ = |(M.cutLaw r).real (pairDisjSet (0 : M.V) x y z) * a| := by
      have hr : 0 ≤ (M.cutLaw r).real (pairDisjSet (0 : M.V) x y z) :=
        ENNReal.toReal_nonneg
      rw [abs_mul, abs_of_nonneg hr]
      ring

/-- Every weighted pair-disjoint indicator is integrable, with no moment assumption. -/
theorem integrable_pairDisj_weighted (M : SourceModelData) (r : ℝ) (x y z : M.V)
    (a : ℝ) :
    Integrable (fun ω => a * (discR y 0 ω * (connR 0 x ω * connR y z ω)))
      (M.cutLaw r) := by
  have hmeas : AEStronglyMeasurable
      (fun ω => a * (discR y 0 ω * (connR 0 x ω * connR y z ω))) (M.cutLaw r) :=
    (measurable_const.mul (measurable_discR y 0 |>.mul
      ((measurable_connR 0 x).mul (measurable_connR y z)))).aestronglyMeasurable
  apply Integrable.of_bound hmeas |a|
  filter_upwards [] with ω
  rw [discR_connR_eq_pairDisj_indicator]
  by_cases hmem : ω ∈ pairDisjSet (0 : M.V) x y z <;>
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, hmem, Real.norm_eq_abs]


/-- On finite clusters, `sixTermE` is the product sum of the raw pair-disjoint indicators. -/
theorem sixTermE_one_eq_tsum_pairDisj (u : Fin M.d → ℝ) (y : M.V) (ω : Config M.V)
    (h0fin : (cluster ω 0).Finite) (hyfin : (cluster ω y).Finite) :
    sixTermE (fun _ => 1) u y ω =
      ∑' p : M.V × M.V, (dotR u p.1 * dotR u (p.2 - y)) *
        (discR y 0 ω * (connR 0 p.1 ω * connR y p.2 ω)) := by
  have hlin0 := linearClusterMoment_eq_sum h0fin u
  have hliny := shiftedLinearClusterMoment_eq_sum hyfin (a := y) (y := y) u
  unfold sixTermE
  simp only [one_mul]
  rw [hlin0, hliny]
  rw [tsum_eq_sum (s := h0fin.toFinset ×ˢ hyfin.toFinset) ?_]
  · rw [Finset.sum_product]
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro z hz
    have hxc : Connects ω 0 x := mem_cluster_iff.mp (h0fin.mem_toFinset.mp hx)
    have hzc : Connects ω y z := mem_cluster_iff.mp (hyfin.mem_toFinset.mp hz)
    simp only [connR, hxc, hzc, ite_true]
    ring
  · rintro ⟨x, z⟩ hxz
    by_cases hx : x ∈ h0fin.toFinset
    · have hz : z ∉ hyfin.toFinset := fun hz => hxz (Finset.mem_product.mpr ⟨hx, hz⟩)
      have hzc : ¬ Connects ω y z := fun h =>
        hz (hyfin.mem_toFinset.mpr (mem_cluster_iff.mpr h))
      simp [connR, hzc]
    · have hxc : ¬ Connects ω 0 x := fun h =>
        hx (h0fin.mem_toFinset.mpr (mem_cluster_iff.mpr h))
      simp [connR, hxc]

/-- The expectation of the raw per-site third cross term is exactly `crossT3`. -/
theorem integral_sixTermE_one_eq_crossT3_of_one {r : ℝ} (hr : 0 ≤ r)
    (h1 : M.cutMoment 1 r ≠ ⊤) (u : Fin M.d → ℝ) {y : M.V} (hy : y ∈ M.ball r) :
    (∫ ω, sixTermE (fun _ => 1) u y ω ∂(M.cutLaw r)) =
      I58Covariance.SourceModelData.crossT3 M r u y := by
  let F : M.V × M.V → Config M.V → ℝ := fun p ω =>
    (dotR u p.1 * dotR u (p.2 - y)) *
      (discR y 0 ω * (connR 0 p.1 ω * connR y p.2 ω))
  have hraw := rawT3_summable_of_one M hr h1 u hy
  have hFint : ∀ p, Integrable (F p) (M.cutLaw r) := by
    rintro ⟨x, z⟩
    exact integrable_pairDisj_weighted M r x y z (dotR u x * dotR u (z - y))
  have hFsum : Summable (fun p => ∫ ω, ‖F p ω‖ ∂(M.cutLaw r)) := by
    apply hraw.norm.congr
    rintro ⟨x, z⟩
    simpa only [F, Real.norm_eq_abs] using
      (integral_norm_pairDisj_weighted M r x y z (dotR u x * dotR u (z - y))).symm
  have hswap := integral_tsum_of_summable_integral_norm hFint hFsum
  have hpoint : ∀ᵐ ω ∂(M.cutLaw r), sixTermE (fun _ => 1) u y ω = ∑' p, F p ω := by
    filter_upwards [PivotFlux.ae_forall_lt_top_clusterVol M r h1] with ω hω
    exact sixTermE_one_eq_tsum_pairDisj M u y ω
      (finite_cluster_of_ne_top (hω 0).ne) (finite_cluster_of_ne_top (hω y).ne)
  calc
    (∫ ω, sixTermE (fun _ => 1) u y ω ∂(M.cutLaw r)) =
        ∫ ω, ∑' p, F p ω ∂(M.cutLaw r) := integral_congr_ae hpoint
    _ = ∑' p, ∫ ω, F p ω ∂(M.cutLaw r) := hswap.symm
    _ = ∑' p : M.V × M.V, (M.cutLaw r).real (pairDisjSet (0 : M.V) p.1 y p.2) *
        (dotR u p.1 * dotR u (p.2 - y)) := by
      apply tsum_congr
      rintro ⟨x, z⟩
      exact integral_pairDisj_weighted M r x y z (dotR u x * dotR u (z - y))
    _ = ∑' x : M.V, ∑' z : M.V, (M.cutLaw r).real (pairDisjSet (0 : M.V) x y z) *
        (dotR u x * dotR u (z - y)) := hraw.tsum_prod
    _ = _ := rawT3_eq_crossT3_of_one M hr h1 u hy


/-- On finite clusters, `dfTermF` is the product sum of the raw pair-disjoint indicators. -/
theorem dfTermF_one_eq_tsum_pairDisj (u : Fin M.d → ℝ) (y : M.V) (ω : Config M.V)
    (h0fin : (cluster ω 0).Finite) (hyfin : (cluster ω y).Finite) :
    dfTermF (fun _ => 1) u y ω =
      ∑' p : M.V × M.V, (dotR u p.1 * dotR u y) *
        (discR y 0 ω * (connR 0 p.1 ω * connR y p.2 ω)) := by
  have hlin0 := linearClusterMoment_eq_sum h0fin u
  have hvol := clusterVol_toReal_eq_card hyfin
  have hcard : (hyfin.toFinset.card : ℝ) = ∑ z ∈ hyfin.toFinset, (1 : ℝ) := by simp
  unfold dfTermF
  simp only [one_mul]
  rw [hlin0, hvol, hcard]
  rw [tsum_eq_sum (s := h0fin.toFinset ×ˢ hyfin.toFinset) ?_]
  · rw [Finset.sum_product]
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro z hz
    have hxc : Connects ω 0 x := mem_cluster_iff.mp (h0fin.mem_toFinset.mp hx)
    have hzc : Connects ω y z := mem_cluster_iff.mp (hyfin.mem_toFinset.mp hz)
    simp only [connR, hxc, hzc, ite_true]
    ring
  · rintro ⟨x, z⟩ hxz
    by_cases hx : x ∈ h0fin.toFinset
    · have hz : z ∉ hyfin.toFinset := fun hz => hxz (Finset.mem_product.mpr ⟨hx, hz⟩)
      have hzc : ¬ Connects ω y z := fun h =>
        hz (hyfin.mem_toFinset.mpr (mem_cluster_iff.mpr h))
      simp [connR, hzc]
    · have hxc : ¬ Connects ω 0 x := fun h =>
        hx (h0fin.mem_toFinset.mpr (mem_cluster_iff.mpr h))
      simp [connR, hxc]

/-- The expectation of the raw per-site fourth cross term is exactly `crossT4`. -/
theorem integral_dfTermF_one_eq_crossT4_of_one {r : ℝ} (hr : 0 ≤ r)
    (h1 : M.cutMoment 1 r ≠ ⊤) (u : Fin M.d → ℝ) {y : M.V} (hy : y ∈ M.ball r) :
    (∫ ω, dfTermF (fun _ => 1) u y ω ∂(M.cutLaw r)) =
      I58Covariance.SourceModelData.crossT4 M r u y := by
  let F : M.V × M.V → Config M.V → ℝ := fun p ω =>
    (dotR u p.1 * dotR u y) *
      (discR y 0 ω * (connR 0 p.1 ω * connR y p.2 ω))
  have hraw := rawT4_summable_of_one M hr h1 u hy
  have hFint : ∀ p, Integrable (F p) (M.cutLaw r) := by
    rintro ⟨x, z⟩
    exact integrable_pairDisj_weighted M r x y z (dotR u x * dotR u y)
  have hFsum : Summable (fun p => ∫ ω, ‖F p ω‖ ∂(M.cutLaw r)) := by
    apply hraw.norm.congr
    rintro ⟨x, z⟩
    simpa only [F, Real.norm_eq_abs] using
      (integral_norm_pairDisj_weighted M r x y z (dotR u x * dotR u y)).symm
  have hswap := integral_tsum_of_summable_integral_norm hFint hFsum
  have hpoint : ∀ᵐ ω ∂(M.cutLaw r), dfTermF (fun _ => 1) u y ω = ∑' p, F p ω := by
    filter_upwards [PivotFlux.ae_forall_lt_top_clusterVol M r h1] with ω hω
    exact dfTermF_one_eq_tsum_pairDisj M u y ω
      (finite_cluster_of_ne_top (hω 0).ne) (finite_cluster_of_ne_top (hω y).ne)
  calc
    (∫ ω, dfTermF (fun _ => 1) u y ω ∂(M.cutLaw r)) =
        ∫ ω, ∑' p, F p ω ∂(M.cutLaw r) := integral_congr_ae hpoint
    _ = ∑' p, ∫ ω, F p ω ∂(M.cutLaw r) := hswap.symm
    _ = ∑' p : M.V × M.V, (M.cutLaw r).real (pairDisjSet (0 : M.V) p.1 y p.2) *
        (dotR u p.1 * dotR u y) := by
      apply tsum_congr
      rintro ⟨x, z⟩
      exact integral_pairDisj_weighted M r x y z (dotR u x * dotR u y)
    _ = ∑' x : M.V, ∑' z : M.V, (M.cutLaw r).real (pairDisjSet (0 : M.V) x y z) *
        (dotR u x * dotR u y) := hraw.tsum_prod
    _ = _ := rawT4_eq_crossT4_of_one M hr h1 u hy


/-- Integrability of a real pointwise series from the summable series of integral norms. -/
theorem integrable_tsum_real_of_summable_integral_norm {Ω ι : Type*} [MeasurableSpace Ω]
    [Countable ι] {μ : Measure Ω} (F : ι → Ω → ℝ)
    (hF_int : ∀ i, Integrable (F i) μ)
    (hF_sum : Summable fun i => ∫ a, ‖F i a‖ ∂μ) :
    Integrable (fun a => ∑' i, F i a) μ := by
  have hF' : (∑' i, ∫⁻ a, ‖F i a‖ₑ ∂μ) ≠ ⊤ := by
    have heq : ∀ i, ∫⁻ a, ‖F i a‖ₑ ∂μ = ‖∫ a, ‖F i a‖ ∂μ‖ₑ := by
      intro i
      have hfin : (∫⁻ a, ‖F i a‖ₑ ∂μ) ≠ ⊤ :=
        ne_of_lt (hasFiniteIntegral_iff_enorm.mp (hF_int i).hasFiniteIntegral)
      calc
        (∫⁻ a, ‖F i a‖ₑ ∂μ) = ‖(∫⁻ a, ‖F i a‖ₑ ∂μ).toReal‖ₑ := by
          rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
        _ = ‖∫ a, ‖F i a‖ ∂μ‖ₑ := by
          rw [← integral_norm_eq_lintegral_enorm (hF_int i).1]
    rw [funext heq]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hF_sum.abs)
  refine ⟨(AEMeasurable.tsum fun i => (hF_int i).1.aemeasurable).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  calc
    (∫⁻ a, ‖∑' i, F i a‖ₑ ∂μ) ≤ ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ :=
      lintegral_mono fun a => enorm_tsum_le_tsum_enorm
    _ = ∑' i, ∫⁻ a, ‖F i a‖ₑ ∂μ :=
      lintegral_tsum (fun i => (hF_int i).1.enorm)
    _ < ⊤ := lt_top_iff_ne_top.mpr hF'

/-- The raw third cross integrand is integrable on the finite-first-moment source-ball domain. -/
theorem integrable_sixTermE_one_of_one {r : ℝ} (hr : 0 ≤ r)
    (h1 : M.cutMoment 1 r ≠ ⊤) (u : Fin M.d → ℝ) {y : M.V} (hy : y ∈ M.ball r) :
    Integrable (sixTermE (fun _ => 1) u y) (M.cutLaw r) := by
  let F : M.V × M.V → Config M.V → ℝ := fun p ω =>
    (dotR u p.1 * dotR u (p.2 - y)) *
      (discR y 0 ω * (connR 0 p.1 ω * connR y p.2 ω))
  have hraw := rawT3_summable_of_one M hr h1 u hy
  have hFint : ∀ p, Integrable (F p) (M.cutLaw r) := by
    rintro ⟨x, z⟩
    exact integrable_pairDisj_weighted M r x y z (dotR u x * dotR u (z - y))
  have hFsum : Summable (fun p => ∫ ω, ‖F p ω‖ ∂(M.cutLaw r)) := by
    apply hraw.norm.congr
    rintro ⟨x, z⟩
    simpa only [F, Real.norm_eq_abs] using
      (integral_norm_pairDisj_weighted M r x y z (dotR u x * dotR u (z - y))).symm
  have hsum := integrable_tsum_real_of_summable_integral_norm F hFint hFsum
  apply hsum.congr
  filter_upwards [PivotFlux.ae_forall_lt_top_clusterVol M r h1] with ω hω
  exact (sixTermE_one_eq_tsum_pairDisj M u y ω
    (finite_cluster_of_ne_top (hω 0).ne) (finite_cluster_of_ne_top (hω y).ne)).symm

/-- The raw fourth cross integrand is integrable on the same source-ball domain. -/
theorem integrable_dfTermF_one_of_one {r : ℝ} (hr : 0 ≤ r)
    (h1 : M.cutMoment 1 r ≠ ⊤) (u : Fin M.d → ℝ) {y : M.V} (hy : y ∈ M.ball r) :
    Integrable (dfTermF (fun _ => 1) u y) (M.cutLaw r) := by
  let F : M.V × M.V → Config M.V → ℝ := fun p ω =>
    (dotR u p.1 * dotR u y) *
      (discR y 0 ω * (connR 0 p.1 ω * connR y p.2 ω))
  have hraw := rawT4_summable_of_one M hr h1 u hy
  have hFint : ∀ p, Integrable (F p) (M.cutLaw r) := by
    rintro ⟨x, z⟩
    exact integrable_pairDisj_weighted M r x y z (dotR u x * dotR u y)
  have hFsum : Summable (fun p => ∫ ω, ‖F p ω‖ ∂(M.cutLaw r)) := by
    apply hraw.norm.congr
    rintro ⟨x, z⟩
    simpa only [F, Real.norm_eq_abs] using
      (integral_norm_pairDisj_weighted M r x y z (dotR u x * dotR u y)).symm
  have hsum := integrable_tsum_real_of_summable_integral_norm F hFint hFsum
  apply hsum.congr
  filter_upwards [PivotFlux.ae_forall_lt_top_clusterVol M r h1] with ω hω
  exact (dfTermF_one_eq_tsum_pairDisj M u y ω
    (finite_cluster_of_ne_top (hω 0).ne) (finite_cluster_of_ne_top (hω y).ne)).symm


/-- Integrability of a nonnegative real observable from a finite `ofReal` lintegral. -/
theorem integrable_of_ofReal_ne_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x)
    (hfin : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≠ ⊤) : Integrable f μ := by
  have hi := integrable_toReal_of_lintegral_ne_top hf.ennreal_ofReal.aemeasurable hfin
  exact hi.congr (Filter.Eventually.of_forall fun x => ENNReal.toReal_ofReal (hfn x))

/-- The two quadratic cluster observables are measurable. -/
theorem measurable_quadraticClusterMoment (u : Fin M.d → ℝ) (a : M.V) :
    Measurable (quadraticClusterMoment u a) :=
  Measurable.tsum fun z => (measurable_connR a z).mul measurable_const

theorem measurable_shiftedQuadraticClusterMoment (u : Fin M.d → ℝ) (a y : M.V) :
    Measurable (shiftedQuadraticClusterMoment u a y) :=
  Measurable.tsum fun z => (measurable_connR a z).mul measurable_const

/-- The real squared spatial moment is the extended spatial observable on finite clusters. -/
theorem ofReal_quadraticClusterMoment (u : Fin M.d → ℝ) (a : M.V) (ω : Config M.V)
    (hfin : (cluster ω a).Finite) :
    ENNReal.ofReal (quadraticClusterMoment u a ω) =
      spatialMomentENN (fun z => dotR u z ^ 2) a ω := by
  rw [quadraticClusterMoment_eq_sum hfin]
  unfold spatialMomentENN
  rw [tsum_eq_sum (s := hfin.toFinset) ?_]
  · rw [ENNReal.ofReal_sum_of_nonneg (fun z _ => sq_nonneg _)]
    apply Finset.sum_congr rfl
    intro z hz
    have hzc : Connects ω a z := mem_cluster_iff.mp (hfin.mem_toFinset.mp hz)
    simp [hzc, mem_cluster_iff]
  · intro z hz
    have hzc : z ∉ cluster ω a := fun h => hz (hfin.mem_toFinset.mpr h)
    simp [Set.indicator_of_notMem hzc]

/-- The recentred real squared spatial moment has the analogous finite-cluster conversion. -/
theorem ofReal_shiftedQuadraticClusterMoment (u : Fin M.d → ℝ) (a y : M.V)
    (ω : Config M.V) (hfin : (cluster ω a).Finite) :
    ENNReal.ofReal (shiftedQuadraticClusterMoment u a y ω) =
      ∑' z : M.V, indC a z ω * qWeight u (z - y) := by
  rw [shiftedQuadraticClusterMoment_eq_sum hfin]
  rw [tsum_eq_sum (s := hfin.toFinset) ?_]
  · rw [ENNReal.ofReal_sum_of_nonneg (fun z _ => sq_nonneg _)]
    apply Finset.sum_congr rfl
    intro z hz
    have hzc : Connects ω a z := mem_cluster_iff.mp (hfin.mem_toFinset.mp hz)
    simp [indC, configIndicator, hzc, qWeight]
  · intro z hz
    have hzc : ¬ Connects ω a z := fun h => hz (hfin.mem_toFinset.mpr (mem_cluster_iff.mpr h))
    simp [indC, configIndicator, hzc]

/-- Crude Young bounds with unit constants, sufficient for integrability (not for error assembly). -/
theorem mul_le_sq_add_sq (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with hab | hba
  · calc
      a * b ≤ b * b := mul_le_mul_of_nonneg_right hab zero_le
      _ = b ^ 2 := by ring
      _ ≤ a ^ 2 + b ^ 2 := le_add_left (le_refl _)
  · calc
      a * b ≤ a * a := mul_le_mul_of_nonneg_left hba zero_le
      _ = a ^ 2 := by ring
      _ ≤ a ^ 2 + b ^ 2 := le_add_right (le_refl _)

theorem mul_pow_three_le_pow_four_add_pow_four (a b : ℝ≥0∞) :
    a * b ^ 3 ≤ a ^ 4 + b ^ 4 := by
  rcases le_total a b with hab | hba
  · calc
      a * b ^ 3 ≤ b * b ^ 3 := mul_le_mul_of_nonneg_right hab zero_le
      _ = b ^ 4 := by ring
      _ ≤ a ^ 4 + b ^ 4 := le_add_left (le_refl _)
  · calc
      a * b ^ 3 ≤ a * a ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left' hba 3) zero_le
      _ = a ^ 4 := by ring
      _ ≤ a ^ 4 + b ^ 4 := le_add_right (le_refl _)

/-- Every rooted cutoff moment has the same value as the displayed origin moment. -/
theorem lintegral_clusterVol_root (r : ℝ) (p : ℕ) (a : M.V) :
    (∫⁻ ω, clusterVol ω a ^ p ∂(M.cutLaw r)) = M.cutMoment p r := by
  rw [M.cutMoment_eq_lintegral_vertex r p a]
  rfl


theorem connR_nonneg (a b : M.V) (ω : Config M.V) : 0 ≤ connR a b ω := by
  by_cases h : Connects ω a b <;> simp [connR, h]

theorem quadraticClusterMoment_nonneg (u : Fin M.d → ℝ) (a : M.V) (ω : Config M.V) :
    0 ≤ quadraticClusterMoment u a ω :=
  tsum_nonneg fun z => mul_nonneg (connR_nonneg M a z ω) (sq_nonneg _)

theorem shiftedQuadraticClusterMoment_nonneg (u : Fin M.d → ℝ) (a y : M.V)
    (ω : Config M.V) : 0 ≤ shiftedQuadraticClusterMoment u a y ω :=
  tsum_nonneg fun z => mul_nonneg (connR_nonneg M a z ω) (sq_nonneg _)

/-- Exact extended shadow of the unit-weight `C` term on finite clusters. -/
theorem ofReal_sixTermC_one (u : Fin M.d → ℝ) (y : M.V) (ω : Config M.V)
    (h0fin : (cluster ω 0).Finite) (hyfin : clusterVol ω y ≠ ⊤) :
    ENNReal.ofReal (sixTermC (fun _ => 1) u y ω) =
      indN y 0 ω * (clusterVol ω y * spatialMomentENN (fun z => dotR u z ^ 2) 0 ω) := by
  unfold sixTermC
  simp only [one_mul]
  rw [ENNReal.ofReal_mul (discR_nonneg _), ofReal_discR,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hyfin,
    ofReal_quadraticClusterMoment M u 0 ω h0fin]

/-- Integrability of the unit-weight `C` term from one finite ordinary cutoff moment. -/
theorem integrable_sixTermC_one_of_one (u : Fin M.d → ℝ) {r C : ℝ} (hr : 0 ≤ r)
    (hC : 0 ≤ C) (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2)
    (h1 : M.cutMoment 1 r ≠ ⊤) (y : M.V) :
    Integrable (sixTermC (fun _ => 1) u y) (M.cutLaw r) := by
  let D : ℝ≥0∞ := ENNReal.ofReal (C * r ^ 2 + 1)
  have hmeas : Measurable (sixTermC (fun _ => 1) u y) :=
    measurable_const.mul (measurable_discR y 0 |>.mul
      ((measurable_clusterVol y).ennreal_toReal.mul (measurable_quadraticClusterMoment M u 0)))
  have hnn : ∀ ω, 0 ≤ sixTermC (fun _ => 1) u y ω := by
    intro ω
    exact mul_nonneg zero_le_one (mul_nonneg (discR_nonneg ω)
      (mul_nonneg ENNReal.toReal_nonneg (quadraticClusterMoment_nonneg M u 0 ω)))
  have hmajor : D * (M.cutMoment 4 r + M.cutMoment 4 r) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp [D])
      (ENNReal.add_ne_top.mpr ⟨cutMoment_ne_top_of_one M r h1 4,
        cutMoment_ne_top_of_one M r h1 4⟩)
  have hle : (∫⁻ ω, ENNReal.ofReal (sixTermC (fun _ => 1) u y ω) ∂(M.cutLaw r)) ≤
      D * (M.cutMoment 4 r + M.cutMoment 4 r) := by
    calc
      (∫⁻ ω, ENNReal.ofReal (sixTermC (fun _ => 1) u y ω) ∂(M.cutLaw r)) ≤
          ∫⁻ ω, D * (clusterVol ω y ^ 4 + clusterVol ω 0 ^ 4) ∂(M.cutLaw r) := by
        apply lintegral_mono_ae
        filter_upwards [PivotFlux.ae_forall_lt_top_clusterVol M r h1,
          M.ae_open_edge_dist_le r] with ω hω hedge
        have h0fin : (cluster ω 0).Finite := finite_cluster_of_ne_top (hω 0).ne
        have hyfin : clusterVol ω y ≠ ⊤ := (hω y).ne
        have hsp : spatialMomentENN (fun z => dotR u z ^ 2) 0 ω ≤ D * clusterVol ω 0 ^ 3 := by
          simpa only [D, PercLib.CriticalLRP.I58Covariance.SourceModelData.dotR_eq_M2_dot] using
            M.spatialMomentENN_second_le u hr hC hCle hedge
        have hind : indN y 0 ω ≤ 1 := by
          by_cases h : Connects ω y 0 <;> simp [indN, configIndicator, h]
        rw [ofReal_sixTermC_one M u y ω h0fin hyfin]
        calc
          indN y 0 ω * (clusterVol ω y * spatialMomentENN (fun z => dotR u z ^ 2) 0 ω) ≤
              clusterVol ω y * spatialMomentENN (fun z => dotR u z ^ 2) 0 ω := by
            calc
              _ ≤ 1 * (clusterVol ω y * spatialMomentENN (fun z => dotR u z ^ 2) 0 ω) :=
                mul_le_mul_of_nonneg_right hind zero_le
              _ = clusterVol ω y * spatialMomentENN (fun z => dotR u z ^ 2) 0 ω :=
                one_mul _
          _ ≤ clusterVol ω y * (D * clusterVol ω 0 ^ 3) :=
            mul_le_mul_of_nonneg_left hsp zero_le
          _ = D * (clusterVol ω y * clusterVol ω 0 ^ 3) := by ring
          _ ≤ D * (clusterVol ω y ^ 4 + clusterVol ω 0 ^ 4) :=
            mul_le_mul_of_nonneg_left (mul_pow_three_le_pow_four_add_pow_four _ _) zero_le
      _ = D * ((∫⁻ ω, clusterVol ω y ^ 4 ∂(M.cutLaw r)) +
          ∫⁻ ω, clusterVol ω 0 ^ 4 ∂(M.cutLaw r)) := by
        have hm : Measurable (fun ω : Config M.V =>
            clusterVol ω y ^ 4 + clusterVol ω 0 ^ 4) :=
          ((measurable_clusterVol y).pow_const 4).add ((measurable_clusterVol 0).pow_const 4)
        rw [lintegral_const_mul _ hm, lintegral_add_left ((measurable_clusterVol y).pow_const 4)]
      _ = D * (M.cutMoment 4 r + M.cutMoment 4 r) := by
        rw [lintegral_clusterVol_root, lintegral_clusterVol_root]
  exact integrable_of_ofReal_ne_top hmeas hnn (ne_top_of_le_ne_top hmajor hle)


/-- Exact extended shadow of the unit-weight `A` term on finite clusters. -/
theorem ofReal_sixTermA_one (u : Fin M.d → ℝ) (y : M.V) (ω : Config M.V)
    (h0fin : clusterVol ω 0 ≠ ⊤) (hyfin : clusterVol ω y ≠ ⊤) :
    ENNReal.ofReal (sixTermA (fun _ => 1) u y ω) =
      indN y 0 ω * (clusterVol ω 0 * (clusterVol ω y * qWeight u y)) := by
  unfold sixTermA
  simp only [one_mul]
  rw [ENNReal.ofReal_mul (discR_nonneg _), ofReal_discR,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h0fin,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hyfin]
  rfl

/-- Integrability of the unit-weight `A` term from second rooted cutoff moments. -/
theorem integrable_sixTermA_one_of_one (u : Fin M.d → ℝ) {r : ℝ}
    (h1 : M.cutMoment 1 r ≠ ⊤) (y : M.V) :
    Integrable (sixTermA (fun _ => 1) u y) (M.cutLaw r) := by
  have hmeas : Measurable (sixTermA (fun _ => 1) u y) :=
    measurable_const.mul (measurable_discR y 0 |>.mul
      ((measurable_clusterVol 0).ennreal_toReal.mul
        ((measurable_clusterVol y).ennreal_toReal.mul measurable_const)))
  have hnn : ∀ ω, 0 ≤ sixTermA (fun _ => 1) u y ω := by
    intro ω
    exact mul_nonneg zero_le_one (mul_nonneg (discR_nonneg ω)
      (mul_nonneg ENNReal.toReal_nonneg (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))))
  have hmajor : qWeight u y * (M.cutMoment 2 r + M.cutMoment 2 r) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
      ⟨cutMoment_ne_top_of_one M r h1 2, cutMoment_ne_top_of_one M r h1 2⟩)
  have hle : (∫⁻ ω, ENNReal.ofReal (sixTermA (fun _ => 1) u y ω) ∂(M.cutLaw r)) ≤
      qWeight u y * (M.cutMoment 2 r + M.cutMoment 2 r) := by
    calc
      (∫⁻ ω, ENNReal.ofReal (sixTermA (fun _ => 1) u y ω) ∂(M.cutLaw r)) ≤
          ∫⁻ ω, qWeight u y * (clusterVol ω 0 ^ 2 + clusterVol ω y ^ 2) ∂(M.cutLaw r) := by
        apply lintegral_mono_ae
        filter_upwards [PivotFlux.ae_forall_lt_top_clusterVol M r h1] with ω hω
        have hind : indN y 0 ω ≤ 1 := by
          by_cases h : Connects ω y 0 <;> simp [indN, configIndicator, h]
        rw [ofReal_sixTermA_one M u y ω (hω 0).ne (hω y).ne]
        calc
          indN y 0 ω * (clusterVol ω 0 * (clusterVol ω y * qWeight u y)) ≤
              clusterVol ω 0 * (clusterVol ω y * qWeight u y) := by
            calc
              _ ≤ 1 * (clusterVol ω 0 * (clusterVol ω y * qWeight u y)) :=
                mul_le_mul_of_nonneg_right hind zero_le
              _ = _ := one_mul _
          _ = qWeight u y * (clusterVol ω 0 * clusterVol ω y) := by ring
          _ ≤ qWeight u y * (clusterVol ω 0 ^ 2 + clusterVol ω y ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_sq_add_sq _ _) zero_le
      _ = qWeight u y * ((∫⁻ ω, clusterVol ω 0 ^ 2 ∂(M.cutLaw r)) +
          ∫⁻ ω, clusterVol ω y ^ 2 ∂(M.cutLaw r)) := by
        have hm : Measurable (fun ω : Config M.V =>
            clusterVol ω 0 ^ 2 + clusterVol ω y ^ 2) :=
          ((measurable_clusterVol 0).pow_const 2).add ((measurable_clusterVol y).pow_const 2)
        rw [lintegral_const_mul _ hm, lintegral_add_left ((measurable_clusterVol 0).pow_const 2)]
      _ = qWeight u y * (M.cutMoment 2 r + M.cutMoment 2 r) := by
        rw [lintegral_clusterVol_root, lintegral_clusterVol_root]
  exact integrable_of_ofReal_ne_top hmeas hnn (ne_top_of_le_ne_top hmajor hle)


/-- The spatial observable is the same sum written with connection indicators. -/
theorem spatialMomentENN_eq_tsum_indC (q : M.V → ℝ) (a : M.V) (ω : Config M.V) :
    spatialMomentENN q a ω = ∑' x : M.V, indC a x ω * ENNReal.ofReal (q x) := by
  unfold spatialMomentENN
  apply tsum_congr
  intro x
  by_cases h : Connects ω a x
  · have hx : x ∈ cluster ω a := mem_cluster_iff.mpr h
    simp [indC, configIndicator, h, hx]
  · have hx : x ∉ cluster ω a := fun hc => h (mem_cluster_iff.mp hc)
    simp [indC, configIndicator, h, hx]

/-- Connection indicators sum to the extended cluster volume. -/
theorem tsum_indC_eq_clusterVol (a : M.V) (ω : Config M.V) :
    (∑' x : M.V, indC a x ω) = clusterVol ω a := by
  rw [clusterVol_eq_tsum]
  apply tsum_congr
  intro x
  by_cases h : Connects ω a x
  · have hx : x ∈ cluster ω a := mem_cluster_iff.mpr h
    simp [indC, configIndicator, h, hx]
  · have hx : x ∉ cluster ω a := fun hc => h (mem_cluster_iff.mp hc)
    simp [indC, configIndicator, h, hx]

/-- A recentred second moment is at most twice the unshifted moment plus twice the
bridge-position square times the volume. -/
theorem tsum_indC_qWeight_sub_le (u : Fin M.d → ℝ) (y : M.V) (ω : Config M.V) :
    (∑' x : M.V, indC 0 x ω * qWeight u (x - y)) ≤
      2 * spatialMomentENN (fun x => dotR u x ^ 2) 0 ω +
        2 * qWeight u y * clusterVol ω 0 := by
  have hsq : ∀ x : M.V, dotR u (x - y) ^ 2 ≤ 2 * dotR u x ^ 2 + 2 * dotR u y ^ 2 := by
    intro x
    rw [dotR_sub]
    nlinarith [sq_nonneg (dotR u x), sq_nonneg (dotR u y),
      sq_nonneg (dotR u x - dotR u y), sq_nonneg (dotR u x + dotR u y)]
  calc
    (∑' x : M.V, indC 0 x ω * qWeight u (x - y)) ≤
        ∑' x : M.V, (2 * (indC 0 x ω * qWeight u x) +
          (2 * qWeight u y) * indC 0 x ω) := by
      apply ENNReal.tsum_le_tsum
      intro x
      have hreal := hsq x
      have hweight : qWeight u (x - y) ≤ 2 * qWeight u x + 2 * qWeight u y := by
        calc
          ENNReal.ofReal (dotR u (x - y) ^ 2) ≤
              ENNReal.ofReal (2 * dotR u x ^ 2 + 2 * dotR u y ^ 2) :=
            ENNReal.ofReal_le_ofReal hreal
          _ = 2 * ENNReal.ofReal (dotR u x ^ 2) + 2 * ENNReal.ofReal (dotR u y ^ 2) := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
              ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num
      calc
        indC 0 x ω * qWeight u (x - y) ≤
            indC 0 x ω * (2 * qWeight u x + 2 * qWeight u y) :=
          mul_le_mul_of_nonneg_left hweight zero_le
        _ = _ := by ring
    _ = (∑' x : M.V, 2 * (indC 0 x ω * qWeight u x)) +
        ∑' x : M.V, (2 * qWeight u y) * indC 0 x ω := ENNReal.tsum_add
    _ = 2 * spatialMomentENN (fun x => dotR u x ^ 2) 0 ω +
        2 * qWeight u y * clusterVol ω 0 := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
        spatialMomentENN_eq_tsum_indC, tsum_indC_eq_clusterVol]
      rfl

/-- Reflection turns the unshifted quadratic moment at `y` into the recentred moment at `0`. -/
theorem quadraticClusterMoment_reflConfig (u : Fin M.d → ℝ) (y : M.V)
    (ω : Config M.V) :
    quadraticClusterMoment u y (reflConfig y ω) = shiftedQuadraticClusterMoment u 0 y ω := by
  unfold quadraticClusterMoment shiftedQuadraticClusterMoment
  calc
    (∑' z : M.V, connR y z (reflConfig y ω) * dotR u z ^ 2) =
        ∑' z : M.V, connR 0 (reflSite y z) ω * dotR u z ^ 2 :=
      tsum_congr fun z => by rw [connR_reflConfig_apply]
    _ = ∑' z : M.V, connR 0 (reflSite y z) ω * dotR u (reflSite y z - y) ^ 2 := by
      apply tsum_congr
      intro z
      have hz : reflSite y z - y = -z := by simp only [reflSite_apply]; abel
      rw [hz, dotR_neg, neg_sq]
    _ = ∑' x : M.V, connR 0 x ω * dotR u (x - y) ^ 2 :=
      Equiv.tsum_eq (reflLat y) (fun x : M.V => connR 0 x ω * dotR u (x - y) ^ 2)

/-- Exact pointwise BC exchange under reflection, with no finiteness assumption. -/
theorem bcFirst_one_reflConfig (u : Fin M.d → ℝ) (y : M.V) (ω : Config M.V) :
    bcFirst (fun _ => 1) u y (reflConfig y ω) = bcSecond (fun _ => 1) u y ω := by
  have hN : discR y 0 (reflConfig y ω) = discR y 0 ω := by
    by_cases h : Connects (reflConfig y ω) y 0
    · have h0y : Connects ω 0 y := by
        have hh : Connects (reflConfig y ω) (reflSite y 0) (reflSite y y) := by
          simpa using h
        exact (connects_reflConfig_iff y ω 0 y).mp hh
      simp [discR, h, connects_symm h0y]
    · have h0y : ¬Connects ω 0 y := by
        intro hh
        have hc : Connects (reflConfig y ω) (reflSite y 0) (reflSite y y) :=
          (connects_reflConfig_iff y ω 0 y).mpr hh
        exact h (by simpa using hc)
      have hy0 : ¬Connects ω y 0 := fun hh => h0y (connects_symm hh)
      simp [discR, h, hy0]
  have hvol : clusterVol (reflConfig y ω) 0 = clusterVol ω y := by
    simpa using clusterVol_reflConfig y ω y
  unfold bcFirst bcSecond
  simp only [one_mul, hN, hvol]
  rw [quadraticClusterMoment_reflConfig]


/-- Exact extended shadow of the recentred unit-weight BC half on finite clusters. -/
theorem ofReal_bcSecond_one (u : Fin M.d → ℝ) (y : M.V) (ω : Config M.V)
    (h0fin : (cluster ω 0).Finite) (hyfin : clusterVol ω y ≠ ⊤) :
    ENNReal.ofReal (bcSecond (fun _ => 1) u y ω) =
      indN y 0 ω * (clusterVol ω y * ∑' x : M.V, indC 0 x ω * qWeight u (x - y)) := by
  unfold bcSecond
  simp only [one_mul]
  rw [ENNReal.ofReal_mul (discR_nonneg _), ofReal_discR,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hyfin,
    ofReal_shiftedQuadraticClusterMoment M u 0 y ω h0fin]

/-- Integrability of the recentred unit-weight BC half from one finite cutoff moment. -/
theorem integrable_bcSecond_one_of_one (u : Fin M.d → ℝ) {r C : ℝ} (hr : 0 ≤ r)
    (hC : 0 ≤ C) (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2)
    (h1 : M.cutMoment 1 r ≠ ⊤) (y : M.V) :
    Integrable (bcSecond (fun _ => 1) u y) (M.cutLaw r) := by
  let D : ℝ≥0∞ := ENNReal.ofReal (C * r ^ 2 + 1)
  let Q : ℝ≥0∞ := qWeight u y
  have hmeas : Measurable (bcSecond (fun _ => 1) u y) :=
    measurable_const.mul (measurable_discR y 0 |>.mul
      ((measurable_clusterVol y).ennreal_toReal.mul
        (measurable_shiftedQuadraticClusterMoment M u 0 y)))
  have hnn : ∀ ω, 0 ≤ bcSecond (fun _ => 1) u y ω := by
    intro ω
    exact mul_nonneg zero_le_one (mul_nonneg (discR_nonneg ω)
      (mul_nonneg ENNReal.toReal_nonneg (shiftedQuadraticClusterMoment_nonneg M u 0 y ω)))
  have hD0 : 2 * D ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (by simp [D])
  have hQ0 : 2 * Q ≠ ⊤ := ENNReal.mul_ne_top (by norm_num)
    (by change ENNReal.ofReal (dotR u y ^ 2) ≠ ⊤; exact ENNReal.ofReal_ne_top)
  have h40 : M.cutMoment 4 r + M.cutMoment 4 r ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨cutMoment_ne_top_of_one M r h1 4, cutMoment_ne_top_of_one M r h1 4⟩
  have h20 : M.cutMoment 2 r + M.cutMoment 2 r ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨cutMoment_ne_top_of_one M r h1 2, cutMoment_ne_top_of_one M r h1 2⟩
  have hmajor : 2 * D * (M.cutMoment 4 r + M.cutMoment 4 r) +
      2 * Q * (M.cutMoment 2 r + M.cutMoment 2 r) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hD0 h40, ENNReal.mul_ne_top hQ0 h20⟩
  have hle : (∫⁻ ω, ENNReal.ofReal (bcSecond (fun _ => 1) u y ω) ∂(M.cutLaw r)) ≤
      2 * D * (M.cutMoment 4 r + M.cutMoment 4 r) +
        2 * Q * (M.cutMoment 2 r + M.cutMoment 2 r) := by
    calc
      (∫⁻ ω, ENNReal.ofReal (bcSecond (fun _ => 1) u y ω) ∂(M.cutLaw r)) ≤
          ∫⁻ ω, (2 * D * (clusterVol ω y ^ 4 + clusterVol ω 0 ^ 4) +
            2 * Q * (clusterVol ω y ^ 2 + clusterVol ω 0 ^ 2)) ∂(M.cutLaw r) := by
        apply lintegral_mono_ae
        filter_upwards [PivotFlux.ae_forall_lt_top_clusterVol M r h1,
          M.ae_open_edge_dist_le r] with ω hω hedge
        have h0fin : (cluster ω 0).Finite := finite_cluster_of_ne_top (hω 0).ne
        have hyfin : clusterVol ω y ≠ ⊤ := (hω y).ne
        have hsp : spatialMomentENN (fun z => dotR u z ^ 2) 0 ω ≤ D * clusterVol ω 0 ^ 3 := by
          simpa only [D, PercLib.CriticalLRP.I58Covariance.SourceModelData.dotR_eq_M2_dot] using
            M.spatialMomentENN_second_le u hr hC hCle hedge
        have hshift := tsum_indC_qWeight_sub_le M u y ω
        have hind : indN y 0 ω ≤ 1 := by
          by_cases h : Connects ω y 0 <;> simp [indN, configIndicator, h]
        rw [ofReal_bcSecond_one M u y ω h0fin hyfin]
        calc
          indN y 0 ω * (clusterVol ω y * ∑' x : M.V, indC 0 x ω * qWeight u (x - y)) ≤
              clusterVol ω y * ∑' x : M.V, indC 0 x ω * qWeight u (x - y) := by
            calc
              _ ≤ 1 * (clusterVol ω y * ∑' x : M.V, indC 0 x ω * qWeight u (x - y)) :=
                mul_le_mul_of_nonneg_right hind zero_le
              _ = _ := one_mul _
          _ ≤ clusterVol ω y * (2 * spatialMomentENN (fun x => dotR u x ^ 2) 0 ω +
              2 * qWeight u y * clusterVol ω 0) :=
            mul_le_mul_of_nonneg_left hshift zero_le
          _ ≤ clusterVol ω y * (2 * (D * clusterVol ω 0 ^ 3) +
              2 * qWeight u y * clusterVol ω 0) := by
            apply mul_le_mul_of_nonneg_left _ zero_le
            exact add_le_add (mul_le_mul_of_nonneg_left hsp zero_le) (le_refl _)
          _ = 2 * D * (clusterVol ω y * clusterVol ω 0 ^ 3) +
              2 * Q * (clusterVol ω y * clusterVol ω 0) := by
            dsimp [Q]
            ring
          _ ≤ 2 * D * (clusterVol ω y ^ 4 + clusterVol ω 0 ^ 4) +
              2 * Q * (clusterVol ω y ^ 2 + clusterVol ω 0 ^ 2) := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left (mul_pow_three_le_pow_four_add_pow_four _ _) zero_le
            · exact mul_le_mul_of_nonneg_left (mul_le_sq_add_sq _ _) zero_le
      _ = 2 * D * ((∫⁻ ω, clusterVol ω y ^ 4 ∂(M.cutLaw r)) +
            ∫⁻ ω, clusterVol ω 0 ^ 4 ∂(M.cutLaw r)) +
          2 * Q * ((∫⁻ ω, clusterVol ω y ^ 2 ∂(M.cutLaw r)) +
            ∫⁻ ω, clusterVol ω 0 ^ 2 ∂(M.cutLaw r)) := by
        have hm4 : Measurable (fun ω : Config M.V =>
            clusterVol ω y ^ 4 + clusterVol ω 0 ^ 4) :=
          ((measurable_clusterVol y).pow_const 4).add ((measurable_clusterVol 0).pow_const 4)
        have hm2 : Measurable (fun ω : Config M.V =>
            clusterVol ω y ^ 2 + clusterVol ω 0 ^ 2) :=
          ((measurable_clusterVol y).pow_const 2).add ((measurable_clusterVol 0).pow_const 2)
        have hmleft : Measurable (fun ω : Config M.V =>
            2 * D * (clusterVol ω y ^ 4 + clusterVol ω 0 ^ 4)) := measurable_const.mul hm4
        rw [lintegral_add_left hmleft, lintegral_const_mul _ hm4,
          lintegral_const_mul _ hm2,
          lintegral_add_left ((measurable_clusterVol y).pow_const 4),
          lintegral_add_left ((measurable_clusterVol y).pow_const 2)]
      _ = 2 * D * (M.cutMoment 4 r + M.cutMoment 4 r) +
          2 * Q * (M.cutMoment 2 r + M.cutMoment 2 r) := by
        rw [lintegral_clusterVol_root, lintegral_clusterVol_root,
          lintegral_clusterVol_root, lintegral_clusterVol_root]
  exact integrable_of_ofReal_ne_top hmeas hnn (ne_top_of_le_ne_top hmajor hle)

/-- Reflection transfers integrability from the recentred BC half to the unshifted half. -/
theorem integrable_bcFirst_one_of_one (u : Fin M.d → ℝ) {r C : ℝ} (hr : 0 ≤ r)
    (hC : 0 ≤ C) (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2)
    (h1 : M.cutMoment 1 r ≠ ⊤) (y : M.V) :
    Integrable (bcFirst (fun _ => 1) u y) (M.cutLaw r) := by
  have hB := integrable_bcSecond_one_of_one M u hr hC hCle h1 y
  have hmp : MeasurePreserving (reflConfig y) (M.cutLaw r) (M.cutLaw r) :=
    ⟨measurable_reflConfig y, cutLaw_map_reflConfig M r y⟩
  have hcomp := (hmp.integrable_comp hB.aestronglyMeasurable).2 hB
  change Integrable (fun ω : Config M.V => bcSecond (fun _ => 1) u y (reflConfig y ω))
    (M.cutLaw r) at hcomp
  apply hcomp.congr
  filter_upwards [] with ω
  have h := bcFirst_one_reflConfig M u y (reflConfig y ω)
  rw [reflConfig_involutive y ω] at h
  exact h.symm

/-- The two per-site BC means are exactly equal on the genuine cutoff law. -/
theorem integral_bcFirst_one_eq_bcSecond_of_one (u : Fin M.d → ℝ) {r C : ℝ}
    (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2)
    (h1 : M.cutMoment 1 r ≠ ⊤) (y : M.V) :
    (∫ ω, bcFirst (fun _ => 1) u y ω ∂(M.cutLaw r)) =
      ∫ ω, bcSecond (fun _ => 1) u y ω ∂(M.cutLaw r) := by
  have hB := integrable_bcFirst_one_of_one M u hr hC hCle h1 y
  calc
    (∫ ω, bcFirst (fun _ => 1) u y ω ∂(M.cutLaw r)) =
        ∫ ω, bcFirst (fun _ => 1) u y (reflConfig y ω) ∂(M.cutLaw r) :=
      integral_comp_refl_real (M.cutLaw r) (fun t => cutLaw_map_reflConfig M r t) y
        hB.aestronglyMeasurable
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun ω => bcFirst_one_reflConfig M u y ω)

/-- The per-site BC defect therefore integrates to zero after, not before, finiteness is proved. -/
theorem integral_bcFirst_one_sub_bcSecond_of_one (u : Fin M.d → ℝ) {r C : ℝ}
    (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2)
    (h1 : M.cutMoment 1 r ≠ ⊤) (y : M.V) :
    (∫ ω, (bcFirst (fun _ => 1) u y ω - bcSecond (fun _ => 1) u y ω) ∂(M.cutLaw r)) = 0 := by
  rw [integral_sub (integrable_bcFirst_one_of_one M u hr hC hCle h1 y)
    (integrable_bcSecond_one_of_one M u hr hC hCle h1 y),
    integral_bcFirst_one_eq_bcSecond_of_one M u hr hC hCle h1 y, sub_self]


/-- **Bare four-term per-site identity for Lemma I.5.8.**  All six real integrals are
finite before the BC defect is removed, and the independent products are summable before
their zero values are used. -/
theorem integral_rawFluxTermB_one_eq_four_of_one {r : ℝ} (hr : 0 ≤ r)
    (h1 : M.cutMoment 1 r ≠ ⊤) (u : Fin M.d → ℝ) {y : M.V} (hy : y ∈ M.ball r) :
    (∫ ω, rawFluxTermB (fun _ => 1) u y ω ∂(M.cutLaw r)) =
      (∫ ω, sixTermA (fun _ => 1) u y ω ∂(M.cutLaw r)) +
        2 * (∫ ω, sixTermC (fun _ => 1) u y ω ∂(M.cutLaw r)) -
          2 * I58Covariance.SourceModelData.crossT3 M r u y -
          4 * I58Covariance.SourceModelData.crossT4 M r u y := by
  obtain ⟨C, hC, hCle⟩ := M.exists_directional_sq_le_srcNorm u
  have hA := integrable_sixTermA_one_of_one M u h1 y
  have hCint := integrable_sixTermC_one_of_one M u hr hC hCle h1 y
  have hE := integrable_sixTermE_one_of_one M hr h1 u hy
  have hF := integrable_dfTermF_one_of_one M hr h1 u hy
  have hbc1 := integrable_bcFirst_one_of_one M u hr hC hCle h1 y
  have hbc2 := integrable_bcSecond_one_of_one M u hr hC hCle h1 y
  have h := I58Canonical.Orchestration.SourceModelData.integral_rawFluxTermB_eq_four_add_exchange
    M h1 (fun _ => 1) u y hA hCint hE hF hbc1 hbc2
  rw [h, integral_bcFirst_one_eq_bcSecond_of_one M u hr hC hCle h1 y,
    sub_self, add_zero, integral_sixTermE_one_eq_crossT3_of_one M hr h1 u hy,
    integral_dfTermF_one_eq_crossT4_of_one M hr h1 u hy]


/-- Raw per-site integrability from the six verified component domains. -/
theorem integrable_rawFluxTermB_one_of_one {r : ℝ} (hr : 0 ≤ r)
    (h1 : M.cutMoment 1 r ≠ ⊤) (u : Fin M.d → ℝ) {y : M.V} (hy : y ∈ M.ball r) :
    Integrable (rawFluxTermB (fun _ => 1) u y) (M.cutLaw r) := by
  obtain ⟨C, hC, hCle⟩ := M.exists_directional_sq_le_srcNorm u
  have hA := integrable_sixTermA_one_of_one M u h1 y
  have hCint := integrable_sixTermC_one_of_one M u hr hC hCle h1 y
  have hE := integrable_sixTermE_one_of_one M hr h1 u hy
  have hF := integrable_dfTermF_one_of_one M hr h1 u hy
  have hbc1 := integrable_bcFirst_one_of_one M u hr hC hCle h1 y
  have hbc2 := integrable_bcSecond_one_of_one M u hr hC hCle h1 y
  have hpoint := I58Canonical.Orchestration.SourceModelData.ae_rawFluxTermB_eq_four_add_exchange
    M h1 (fun _ => 1) u y
  have hsum : Integrable (fun ω => sixTermA (fun _ => 1) u y ω +
      2 * sixTermC (fun _ => 1) u y ω - 2 * sixTermE (fun _ => 1) u y ω -
        4 * dfTermF (fun _ => 1) u y ω +
          (bcFirst (fun _ => 1) u y ω - bcSecond (fun _ => 1) u y ω)) (M.cutLaw r) :=
    (((hA.add (hCint.const_mul 2)).sub (hE.const_mul 2)).sub (hF.const_mul 4)).add
      (hbc1.sub hbc2)
  apply hsum.congr
  filter_upwards [hpoint] with ω hω
  exact hω.symm

/-- **Global source-ball bare four-term expectation identity.**  The source ball is finite
for normalized `SourceModelData`; no attained-radius derivative is asserted here. -/
theorem integral_sourceBall_rawFluxTermB_eq_four_of_one {r : ℝ} (hr : 0 ≤ r)
    (h1 : M.cutMoment 1 r ≠ ⊤) (u : Fin M.d → ℝ) :
    (∫ ω, ∑ y ∈ (M.finite_ball r).toFinset, rawFluxTermB (fun _ => 1) u y ω
      ∂(M.cutLaw r)) =
      (∑ y ∈ (M.finite_ball r).toFinset,
        ∫ ω, sixTermA (fun _ => 1) u y ω ∂(M.cutLaw r)) +
        2 * (∑ y ∈ (M.finite_ball r).toFinset,
          ∫ ω, sixTermC (fun _ => 1) u y ω ∂(M.cutLaw r)) -
        2 * (∑ y ∈ (M.finite_ball r).toFinset,
          I58Covariance.SourceModelData.crossT3 M r u y) -
        4 * (∑ y ∈ (M.finite_ball r).toFinset,
          I58Covariance.SourceModelData.crossT4 M r u y) := by
  let S := (M.finite_ball r).toFinset
  have hraw : ∀ y ∈ S, Integrable (rawFluxTermB (fun _ => 1) u y) (M.cutLaw r) := by
    intro y hy
    exact integrable_rawFluxTermB_one_of_one M hr h1 u ((M.finite_ball r).mem_toFinset.mp hy)
  calc
    (∫ ω, ∑ y ∈ (M.finite_ball r).toFinset, rawFluxTermB (fun _ => 1) u y ω
        ∂(M.cutLaw r)) =
        ∑ y ∈ S, ∫ ω, rawFluxTermB (fun _ => 1) u y ω ∂(M.cutLaw r) :=
      integral_finsetSum S hraw
    _ = ∑ y ∈ S, ((∫ ω, sixTermA (fun _ => 1) u y ω ∂(M.cutLaw r)) +
        2 * (∫ ω, sixTermC (fun _ => 1) u y ω ∂(M.cutLaw r)) -
          2 * I58Covariance.SourceModelData.crossT3 M r u y -
          4 * I58Covariance.SourceModelData.crossT4 M r u y) := by
      apply Finset.sum_congr rfl
      intro y hy
      exact integral_rawFluxTermB_one_eq_four_of_one M hr h1 u
        ((M.finite_ball r).mem_toFinset.mp hy)
    _ = _ := by
      dsimp [S]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]


theorem rawFluxTermB_one_nonneg (u : Fin M.d → ℝ) (y : M.V) (ω : Config M.V) :
    0 ≤ rawFluxTermB (fun _ => 1) u y ω := by
  unfold rawFluxTermB
  apply mul_nonneg zero_le_one
  apply mul_nonneg (discR_nonneg ω)
  apply tsum_nonneg
  intro x
  apply mul_nonneg (connR_nonneg M 0 x ω)
  apply tsum_nonneg
  intro z
  exact mul_nonneg (connR_nonneg M y z ω) (sq_nonneg _)

/-- The finite source-ball raw sum is almost surely exactly the `fluxB` observable. -/
theorem ae_ofReal_sourceBall_rawFluxTermB_eq_fluxB {r : ℝ}
    (h1 : M.cutMoment 1 r ≠ ⊤) (u : Fin M.d → ℝ) :
    ∀ᵐ ω ∂(M.cutLaw r),
      ENNReal.ofReal (∑ y ∈ (M.finite_ball r).toFinset, rawFluxTermB (fun _ => 1) u y ω) =
        fluxB (ballWeight M.S.ρ r) (qWeight u) ω := by
  let S := (M.finite_ball r).toFinset
  filter_upwards [PivotFlux.ae_forall_lt_top_clusterVol M r h1] with ω hω
  rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => rawFluxTermB_one_nonneg M u y ω)]
  unfold fluxB
  calc
    (∑ y ∈ S, ENNReal.ofReal (rawFluxTermB (fun _ => 1) u y ω)) =
        ∑' y : M.V, ballWeight M.S.ρ r y *
          (∑' x : M.V, ∑' z : M.V, termB (qWeight u) x y z ω) := by
      rw [tsum_eq_sum (s := S) ?_]
      · apply Finset.sum_congr rfl
        intro y hy
        have hyb : y ∈ M.ball r := (M.finite_ball r).mem_toFinset.mp hy
        have hyw : ballWeight M.S.ρ r y = 1 := by
          have hy' : M.S.ρ (toVec y) ≤ r := hyb
          change (if M.S.ρ (toVec y) ≤ r then (1 : ℝ≥0∞) else 0) = 1
          rw [ite_eq_left hy']
        rw [hyw, one_mul, ofReal_rawFluxTermB (fun _ => 1) u y ω (by norm_num)
          (finite_cluster_of_ne_top (hω 0).ne) (finite_cluster_of_ne_top (hω y).ne)]
        simp
      · intro y hy
        have hyb : y ∉ M.ball r := by
          intro hc
          exact hy ((M.finite_ball r).mem_toFinset.mpr hc)
        have hy' : ¬ M.S.ρ (toVec y) ≤ r := hyb
        have hyw : ballWeight M.S.ρ r y = 0 := by
          change (if M.S.ρ (toVec y) ≤ r then (1 : ℝ≥0∞) else 0) = 0
          rw [ite_eq_right hy']
        simp [hyw]
    _ = ∑' y : M.V, ∑' x : M.V, ∑' z : M.V,
        ballWeight M.S.ρ r y * termB (qWeight u) x y z ω := by
      apply tsum_congr
      intro y
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro x
      rw [← ENNReal.tsum_mul_left]
    _ = ∑' x : M.V, ∑' y : M.V, ∑' z : M.V,
        ballWeight M.S.ρ r y * termB (qWeight u) x y z ω := ENNReal.tsum_comm

/-- The source-ball raw sum is integrable as a finite sum of its per-site terms. -/
theorem integrable_sourceBall_rawFluxTermB_of_one {r : ℝ} (hr : 0 ≤ r)
    (h1 : M.cutMoment 1 r ≠ ⊤) (u : Fin M.d → ℝ) :
    Integrable (fun ω => ∑ y ∈ (M.finite_ball r).toFinset, rawFluxTermB (fun _ => 1) u y ω)
      (M.cutLaw r) := by
  apply integrable_finsetSum (M.finite_ball r).toFinset
  intro y hy
  exact integrable_rawFluxTermB_one_of_one M hr h1 u ((M.finite_ball r).mem_toFinset.mp hy)

/-- Finiteness of the actual `fluxB` mean follows from the raw component domains. -/
theorem lintegral_fluxB_ne_top_of_one {r : ℝ} (hr : 0 ≤ r)
    (h1 : M.cutMoment 1 r ≠ ⊤) (u : Fin M.d → ℝ) :
    (∫⁻ ω, fluxB (ballWeight M.S.ρ r) (qWeight u) ω ∂(M.cutLaw r)) ≠ ⊤ := by
  have hInt := integrable_sourceBall_rawFluxTermB_of_one M hr h1 u
  have hnn : 0 ≤ᵐ[M.cutLaw r] (fun ω =>
      ∑ y ∈ (M.finite_ball r).toFinset, rawFluxTermB (fun _ => 1) u y ω) :=
    Filter.Eventually.of_forall fun ω => Finset.sum_nonneg fun y _ => rawFluxTermB_one_nonneg M u y ω
  have hfin : (∫⁻ ω, ENNReal.ofReal
      (∑ y ∈ (M.finite_ball r).toFinset, rawFluxTermB (fun _ => 1) u y ω) ∂(M.cutLaw r)) ≠ ⊤ :=
    ne_of_lt ((hasFiniteIntegral_iff_ofReal hnn).mp hInt.hasFiniteIntegral)
  have heq : (∫⁻ ω, ENNReal.ofReal
      (∑ y ∈ (M.finite_ball r).toFinset, rawFluxTermB (fun _ => 1) u y ω) ∂(M.cutLaw r)) =
      ∫⁻ ω, fluxB (ballWeight M.S.ρ r) (qWeight u) ω ∂(M.cutLaw r) :=
    lintegral_congr_ae (ae_ofReal_sourceBall_rawFluxTermB_eq_fluxB M h1 u)
  rw [← heq]
  exact hfin

/-- The real source-ball integral is exactly the `toReal` of the accepted `fluxB` mean. -/
theorem integral_sourceBall_rawFluxTermB_eq_toReal_fluxB_of_one {r : ℝ} (hr : 0 ≤ r)
    (h1 : M.cutMoment 1 r ≠ ⊤) (u : Fin M.d → ℝ) :
    (∫ ω, ∑ y ∈ (M.finite_ball r).toFinset, rawFluxTermB (fun _ => 1) u y ω
      ∂(M.cutLaw r)) =
      (∫⁻ ω, fluxB (ballWeight M.S.ρ r) (qWeight u) ω ∂(M.cutLaw r)).toReal := by
  have hInt := integrable_sourceBall_rawFluxTermB_of_one M hr h1 u
  have hnn : 0 ≤ᵐ[M.cutLaw r] (fun ω =>
      ∑ y ∈ (M.finite_ball r).toFinset, rawFluxTermB (fun _ => 1) u y ω) :=
    Filter.Eventually.of_forall fun ω => Finset.sum_nonneg fun y _ => rawFluxTermB_one_nonneg M u y ω
  calc
    (∫ ω, ∑ y ∈ (M.finite_ball r).toFinset, rawFluxTermB (fun _ => 1) u y ω
        ∂(M.cutLaw r)) =
        (∫⁻ ω, ENNReal.ofReal (∑ y ∈ (M.finite_ball r).toFinset,
          rawFluxTermB (fun _ => 1) u y ω) ∂(M.cutLaw r)).toReal :=
      integral_eq_lintegral_of_nonneg_ae hnn hInt.aestronglyMeasurable
    _ = (∫⁻ ω, fluxB (ballWeight M.S.ρ r) (qWeight u) ω ∂(M.cutLaw r)).toReal :=
      congrArg ENNReal.toReal (lintegral_congr_ae (ae_ofReal_sourceBall_rawFluxTermB_eq_fluxB M h1 u))


/-- **Off-corner compact-window a.e. derivative in the bare four-term form.**
The coefficient is the source's exact `β_c |J'| = β_c (-J')`; the four source-ball
terms have coefficients `1,2,-2,-4`.  There is no attained-radius differentiability claim. -/
theorem exists_ae_hasDerivAt_secondDisplacementMoment_sourceBall_four_of_subcritical_first
    (M : SourceModelData) (hβ : 0 < M.betaCrit)
    (hsub : ∀ β : ℝ≥0, β < M.betaCrit →
      (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.law β)) ≠ ⊤) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {I : Set ℝ} {a b : ℝ}, (∀ r ∈ I, R ≤ r) → (∀ r ∈ I, r ≤ R + 1) →
      Set.uIcc a b ⊆ I → ∀ (A : ℕ → Finset M.V), Monotone A →
      (∀ x : M.V, ∃ n, x ∈ A n) →
      ∀ (S : ℕ → Finset (Sym2 M.V)), Monotone S → (∀ e : Sym2 M.V, ∃ n, e ∈ S n) →
      (∀ r ∈ I, r ∉ M.cornerRadii) →
      ∀ (u : Fin M.d → ℝ), a ≤ b →
      IntervalIntegrable (fun r => (spatialFluxLimitENN A
        (fun z : M.V => M2.dot (toVec z) u ^ 2) 0 M.cutProb M.cutEdgeDeriv r).toReal)
        volume a b ∧
      ((∫ r in a..b, (spatialFluxLimitENN A
        (fun z : M.V => M2.dot (toVec z) u ^ 2) 0 M.cutProb M.cutEdgeDeriv r).toReal)
        = (M2.displacementMoment M 1 b u).toReal
          - (M2.displacementMoment M 1 a u).toReal) ∧
      ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo a b →
        HasDerivAt (fun r => (M2.displacementMoment M 1 r u).toReal)
          ((M.betaCrit : ℝ) * (-(deriv M.K x)) *
            ((∑ y ∈ (M.finite_ball x).toFinset,
              ∫ ω, sixTermA (fun _ => 1) u y ω ∂(M.cutLaw x)) +
            2 * (∑ y ∈ (M.finite_ball x).toFinset,
              ∫ ω, sixTermC (fun _ => 1) u y ω ∂(M.cutLaw x)) -
            2 * (∑ y ∈ (M.finite_ball x).toFinset,
              I58Covariance.SourceModelData.crossT3 M x u y) -
            4 * (∑ y ∈ (M.finite_ball x).toFinset,
              I58Covariance.SourceModelData.crossT4 M x u y))) x := by
  obtain ⟨R, hR1, hR⟩ :=
    I58Canonical.Orchestration.SourceModelData.exists_ae_hasDerivAt_secondDisplacementMoment_fluxB_of_subcritical_first
      M hβ hsub
  refine ⟨R, hR1, ?_⟩
  intro I a b hRI hIR hsubI A hAmono hA S hSmono hS hcorner u hab
  rcases hR hRI hIR hsubI A hAmono hA S hSmono hS hcorner u hab with
    ⟨hInt, hIntegrated, hDer⟩
  refine ⟨hInt, hIntegrated, ?_⟩
  filter_upwards [hDer] with x hx
  intro hxab
  have hxI : x ∈ I := hsubI (Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hxab))
  have hxpos : 0 < x := by linarith [hRI x hxI]
  have h1x : M.cutMoment 1 x ≠ ⊤ := cutMoment_ne_top_of_subcritical_first M hβ hsub hxpos 1
  have hcoef : 0 ≤ (M.betaCrit : ℝ) * (-(deriv M.K x)) :=
    mul_nonneg M.betaCrit.coe_nonneg (M.neg_deriv_K_nonneg hxpos)
  have hderiv := hx hxab
  convert hderiv using 1
  rw [ENNReal.toReal_mul,
    ← integral_sourceBall_rawFluxTermB_eq_toReal_fluxB_of_one M hxpos.le h1x u,
    integral_sourceBall_rawFluxTermB_eq_four_of_one M hxpos.le h1x u,
    ENNReal.toReal_ofReal hcoef]

end Orchestration.SourceModelData
end PercLib.CriticalLRP.I58Aggregation

end
