/-
Integrated from member packet `smx9gn1vj/m2` after coordinator source review
and independent strict compilation. The full member-relative source mapping is
retained in this batch's integration documentation. This is PARTIAL support,
not a FULL numbered-row promotion.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I52CaseOne.Main
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I511Eventual.Main
public import PercLib.CriticalLRP.Analysis.GyrationMoments.NearMass
public import PercLib.CriticalLRP.Tightness.I215

/-!
# Case-1 lower mass concentration for Corollary I.5.4

This module proves the genuine Case-1 lower ball comparison from the completed
Proposition I.5.2 gyration asymptotic, first by deterministic weighted-sum
concentration and then at the actual uncut critical source law.  It also gives
an explicitly conditional upper/comparison using the named I.2.13 interface.

The supplied arXiv PDF prints the incompatible `r^{-2}` normalization;
`not_literal_squaredSourceBallAverage_upper` refutes that upper comparison when
`d - α > 2`.  `normalizedSourceBallAverage` instead uses the proof-consistent
`r^{-d}` repair.  The `d = 3α < 6` hydrodynamic boundary and a derivation of the
general I.2.13 upper input are not claimed.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology Set
open scoped ENNReal NNReal BigOperators

namespace PercLib.CriticalLRP.I54

open PercLib.CriticalLRP Orchestration
open PercLib.CriticalLRP.Orchestration.M2

/-- The uncut critical two-point mass in the source ball `B_R`. -/
def sourceBallMass (M : SourceModelData) (R : ℝ) : ℝ :=
  ∑ x ∈ (M.finite_ball R).toFinset, M.tau x

/-- The cutoff two-point mass in the source ball `B_R`. -/
def cutSourceBallMass (M : SourceModelData) (r R : ℝ) : ℝ :=
  ∑ x ∈ (M.finite_ball R).toFinset, M.cutTwoPoint r 0 x

/-- The corrected spatial ball average, normalized by `R^d`. -/
def normalizedSourceBallAverage (M : SourceModelData) (R : ℝ) : ℝ :=
  (R ^ (M.d : ℝ))⁻¹ * sourceBallMass M R

/-- If the second radial moment is less than half of `R²` times the mass,
then at least half of that mass lies in the Euclidean ball of radius `R`.
All sums are real sums of nonnegative summable functions. -/
theorem half_tsum_le_euclideanNear_of_weighted {ι : Type*} [Countable ι]
    (τ w : ι → ℝ) (χ G R : ℝ)
    (hτ : ∀ i, 0 ≤ τ i) (hw : ∀ i, 0 ≤ w i)
    (hτs : Summable τ) (hws : Summable (fun i => w i * τ i))
    (hχ : ∑' i, τ i = χ) (hG : ∑' i, w i * τ i = G)
    (hR : 0 < R) (hsmall : 2 * G ≤ R ^ 2 * χ) :
    χ / 2 ≤ ∑' i, if w i ≤ R ^ 2 then τ i else 0 := by
  let N : ι → ℝ := fun i => if w i ≤ R ^ 2 then τ i else 0
  let F : ι → ℝ := fun i => if R ^ 2 < w i then τ i else 0
  have hNs : Summable N := by
    change Summable ({i | w i ≤ R ^ 2}.indicator τ)
    exact hτs.indicator _
  have hFs : Summable F := by
    change Summable ({i | R ^ 2 < w i}.indicator τ)
    exact hτs.indicator _
  have hsum : ∑' i, τ i = (∑' i, N i) + ∑' i, F i := by
    rw [← hNs.tsum_add hFs]
    apply tsum_congr
    intro i
    by_cases hi : w i ≤ R ^ 2
    · have hi' : ¬ R ^ 2 < w i := not_lt_of_ge hi
      simp [N, F, hi, hi']
    · have hi' : R ^ 2 < w i := lt_of_not_ge hi
      simp [N, F, hi, hi']
  have hFsquare : Summable (fun i => R ^ 2 * F i) := hFs.mul_left (R ^ 2)
  have hpoint : ∀ i, R ^ 2 * F i ≤ w i * τ i := by
    intro i
    by_cases hi : R ^ 2 < w i
    · simp only [F, hi, ite_true]
      exact mul_le_mul_of_nonneg_right hi.le (hτ i)
    · simp only [F, hi, ite_false, mul_zero]
      exact mul_nonneg (hw i) (hτ i)
  have hbound : R ^ 2 * (∑' i, F i) ≤ G := by
    calc
      R ^ 2 * (∑' i, F i) = ∑' i, R ^ 2 * F i := by rw [tsum_mul_left]
      _ ≤ ∑' i, w i * τ i := hFsquare.tsum_le_tsum hpoint hws
      _ = G := hG
  have hFhalf : 2 * (∑' i, F i) ≤ χ := by
    have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
    nlinarith
  change χ / 2 ≤ ∑' i, N i
  rw [hsum] at hχ
  linarith


/-- Cutoff two-point mass on any source ball is dominated by the uncut source
critical mass on the same ball. -/
theorem cutSourceBallMass_le_sourceBallMass (M : SourceModelData) (r R : ℝ) :
    cutSourceBallMass M r R ≤ sourceBallMass M R := by
  apply Finset.sum_le_sum
  intro x _hx
  exact (M.cutTwoPoint_le_twoPoint r 0 x).trans_eq (M.tau_eq_twoPoint x).symm

/-- The real cutoff first moment as a sum of actual cutoff two-point values. -/
theorem tsum_cutTwoPoint_eq_cutMoment_toReal (M : SourceModelData) (r : ℝ) :
    ∑' y : M.V, M.cutTwoPoint r 0 y = (M.cutMoment 1 r).toReal := by
  rw [cutMoment_one_eq_tsum M r,
    ENNReal.tsum_toReal_eq (fun y => cutTwoPointE_ne_top M r y)]
  exact tsum_congr fun y => cutTwoPoint_eq_production M r y

/-- The real squared-Euclidean gyration numerator as a weighted sum of actual
cutoff two-point values. -/
theorem tsum_radial_cutTwoPoint_eq_gyrationMoment_toReal (M : SourceModelData) (r : ℝ) :
    ∑' y : M.V, dot (toVec y) (toVec y) * M.cutTwoPoint r 0 y =
      (gyrationMoment M r).toReal := by
  rw [gyrationMoment_toReal_eq_tsum M r]
  exact tsum_congr fun y => by rw [cutTwoPoint_eq_production]

/-- **Case-1 mass concentration behind Corollary I.5.4.**  The completed
I.5.2 gyration asymptotic gives a radius `C r` whose Euclidean ball eventually
contains at least half of the cutoff mass.  The finite source-ball mass is
taken at radius `2 * srcUpperConst * (C * r)`, with no suppression of the norm
comparison. -/
theorem exists_caseOne_cutSourceBallMass_ge_half (M : SourceModelData)
    (h3α : 3 * M.α < (M.d : ℝ)) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) (hα2 : M.α < 2) :
    ∃ C R₀ : ℝ, 0 < C ∧ 1 ≤ R₀ ∧ ∀ r : ℝ, R₀ ≤ r →
      (M.cutMoment 1 r).toReal / 2 ≤
        cutSourceBallMass M r
          (2 * (CriticalLRPConv.srcUpperConst M.S * (C * r))) := by
  classical
  obtain ⟨_, hP, _⟩ := PropositionI42Source.caseOne M h3α hsub htop
  obtain ⟨_, _, _, hxi, _, _⟩ :=
    I52CaseOne.SourceModelData.caseOne_lt_covariance_and_xi M h3α hsub htop hα2
  let A : ℝ := M.α / (2 - M.α) *
    M2.DirectionalCovariance.sourceBallRadialMoment M.S
  have hd : 0 < M.d := by have := M.hd; omega
  have hA : 0 < A := by
    dsimp [A]
    exact mul_pos (div_pos M.hα (by linarith))
      (M2.DirectionalCovariance.sourceBallRadialMoment_pos M.S hd)
  let C : ℝ := 2 * A + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hAC : A < C ^ 2 / 2 := by
    dsimp [C]
    nlinarith [sq_nonneg A]
  have hxilt : ∀ᶠ r : ℝ in atTop,
      (M2.xi2sq M r).toReal / r ^ (2 : ℝ) < C ^ 2 / 2 :=
    (tendsto_order.1 hxi).2 _ hAC
  have hxifin : ∀ᶠ r : ℝ in atTop, M2.xi2sq M r ≠ ⊤ := by
    simpa only [Real.rpow_two] using
      M2.DirectionalCovariance.eventually_ne_top_of_tendsto_toReal_div_pos hA
        (by simpa only [A, Real.rpow_two] using hxi)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1
    ((eventually_ge_atTop (1 : ℝ)).and (hxilt.and hxifin))
  refine ⟨C, max 1 R₀, hC, le_max_left _ _, fun r hr => ?_⟩
  have hr₁ : 1 ≤ r := (le_max_left _ _).trans hr
  have hrR : R₀ ≤ r := (le_max_right _ _).trans hr
  have hrbound := hR₀ r hrR
  have hr : 0 < r := by linarith
  have hχfin : M.cutMoment 1 r ≠ ⊤ := M.cutMoment_one_ne_top_of_asymptotic hP r
  have hχpos : 0 < (M.cutMoment 1 r).toReal :=
    zero_lt_one.trans_le (M.one_le_cutMoment_one_toReal r hχfin)
  have hGfin : gyrationMoment M r ≠ ⊤ := by
    intro hG
    apply hrbound.2.2
    rw [M2.xi2sq, hG]
    exact ENNReal.top_div_of_ne_top hχfin
  have hχs : Summable (fun y : M.V => M.cutTwoPoint r 0 y) := by
    have htop' : ∑' y : M.V, cutTwoPointE M r y ≠ ⊤ := by
      rw [← cutMoment_one_eq_tsum M r]
      exact hχfin
    change Summable (fun y : M.V => cutTwoPoint M r y)
    simpa only [cutTwoPoint] using
      (ENNReal.summable_toReal (f := fun y : M.V => cutTwoPointE M r y) htop')
  have hGs : Summable (fun y : M.V =>
      dot (toVec y) (toVec y) * M.cutTwoPoint r 0 y) := by
    have htop' : ∑' y : M.V,
        ENNReal.ofReal (dot (toVec y) (toVec y)) * cutTwoPointE M r y ≠ ⊤ := by
      rw [← gyrationMoment_eq_tsum M r]
      exact hGfin
    have hs := ENNReal.summable_toReal htop'
    change Summable (fun y : M.V => dot (toVec y) (toVec y) * cutTwoPoint M r y)
    simpa only [cutTwoPoint, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (dot_self_nonneg (toVec _))] using hs
  have hsmall : 2 * (gyrationMoment M r).toReal ≤
      (C * r) ^ 2 * (M.cutMoment 1 r).toReal := by
    have hlt := hrbound.2.1
    rw [Real.rpow_two, M2.xi2sq, ENNReal.toReal_div] at hlt
    have hlt₁ := (div_lt_iff₀ (sq_pos_of_pos hr)).1 hlt
    have hlt₂ := (div_lt_iff₀ hχpos).1 hlt₁
    nlinarith
  have hnear := half_tsum_le_euclideanNear_of_weighted
    (fun y : M.V => M.cutTwoPoint r 0 y) (fun y => dot (toVec y) (toVec y))
    ((M.cutMoment 1 r).toReal) ((gyrationMoment M r).toReal) (C * r)
    (fun y => M.cutTwoPoint_nonneg r 0 y) (fun y => dot_self_nonneg (toVec y))
    hχs hGs (tsum_cutTwoPoint_eq_cutMoment_toReal M r)
    (tsum_radial_cutTwoPoint_eq_gyrationMoment_toReal M r) (mul_pos hC hr) hsmall
  let N : M.V → ℝ := fun y => if dot (toVec y) (toVec y) ≤ (C * r) ^ 2 then
    M.cutTwoPoint r 0 y else 0
  let S : M.V → ℝ := fun y => if y ∈ M.ball
      (2 * (CriticalLRPConv.srcUpperConst M.S * (C * r))) then
    M.cutTwoPoint r 0 y else 0
  have hNs : Summable N := by
    change Summable ({y | dot (toVec y) (toVec y) ≤ (C * r) ^ 2}.indicator
      (fun y => M.cutTwoPoint r 0 y))
    exact hχs.indicator _
  have hSs : Summable S := by
    change Summable ((M.ball (2 * (CriticalLRPConv.srcUpperConst M.S * (C * r)))).indicator
      (fun y => M.cutTwoPoint r 0 y))
    exact hχs.indicator _
  have hNS : ∀ y, N y ≤ S y := by
    intro y
    by_cases hy : dot (toVec y) (toVec y) ≤ (C * r) ^ 2
    · have hyb := I511.euclideanBall_subset_scaled_sourceBall M
        (mul_nonneg hC.le hr.le) y hy
      simp [N, S, hy, hyb]
    · simp only [N, hy, ite_false, S]
      split_ifs with hyb
      · exact M.cutTwoPoint_nonneg r 0 y
      · exact le_rfl
  have hsumle : (∑' y, N y) ≤ ∑' y, S y := hNs.tsum_le_tsum hNS hSs
  have hSfin : (∑' y, S y) = cutSourceBallMass M r
      (2 * (CriticalLRPConv.srcUpperConst M.S * (C * r))) := by
    rw [tsum_eq_sum (s := (M.finite_ball
      (2 * (CriticalLRPConv.srcUpperConst M.S * (C * r)))).toFinset)]
    · simp only [cutSourceBallMass]
      apply Finset.sum_congr rfl
      intro y hy
      have hyb := (M.finite_ball _).mem_toFinset.mp hy
      simp [S, hyb]
    · intro y hy
      have hyb : y ∉ M.ball (2 * (CriticalLRPConv.srcUpperConst M.S * (C * r))) := by
        intro hmem
        exact hy ((M.finite_ball _).mem_toFinset.mpr hmem)
      simp [S, hyb]
  exact hnear.trans (hsumle.trans_eq hSfin)


/-- The diagonal probability gives a uniform lower bound on every nonempty
source-ball mass. -/
theorem one_le_sourceBallMass (M : SourceModelData) {R : ℝ} (hR : 0 ≤ R) :
    1 ≤ sourceBallMass M R := by
  classical
  have h0mem : (0 : M.V) ∈ (M.finite_ball R).toFinset := by
    rw [Set.Finite.mem_toFinset]
    change M.S.ρ (toVec (0 : M.V)) ≤ R
    have hz : toVec (0 : M.V) = 0 := by funext i; simp [Orchestration.toVec]
    rw [hz, M.S.ρ_zero]
    exact hR
  have htau0 : M.tau (0 : M.V) = 1 := by
    rw [M.tau_eq_twoPoint, M.twoPointFunction_toReal, twoPointFunction_self]
    simp
  rw [← htau0]
  exact Finset.single_le_sum (fun i _ => M.tau_nonneg i) h0mem

/-- Eventual cutoff first-moment lower bounds and Case-1 concentration give a
power lower bound at a fixed dilation of every source ball. -/
theorem exists_caseOne_scaled_sourceBallMass_lower (M : SourceModelData)
    (h3α : 3 * M.α < (M.d : ℝ)) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) (hα2 : M.α < 2) :
    ∃ a D R₀ : ℝ, 0 < a ∧ 0 < D ∧ 1 ≤ R₀ ∧ ∀ r : ℝ, R₀ ≤ r →
      a * r ^ M.α ≤ sourceBallMass M (D * r) := by
  obtain ⟨_, hP, _⟩ := PropositionI42Source.caseOne M h3α hsub htop
  obtain ⟨a, rχ, ha, hrχ, hχ⟩ :=
    I511.exists_cutMoment_one_lower_data_of_tendsto M hP
  obtain ⟨C, r₀, hC, hr₀, hnear⟩ :=
    exists_caseOne_cutSourceBallMass_ge_half M h3α hsub htop hα2
  let D : ℝ := 2 * (CriticalLRPConv.srcUpperConst M.S * C)
  have hU : 0 < CriticalLRPConv.srcUpperConst M.S :=
    CriticalLRPConv.srcUpperConst_pos M.S
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨a / 2, D, max rχ r₀, by positivity, hD, hrχ.trans (le_max_left _ _), fun r hr => ?_⟩
  have hrχr : rχ ≤ r := (le_max_left _ _).trans hr
  have hr₀r : r₀ ≤ r := (le_max_right _ _).trans hr
  have hr1 : 1 ≤ r := hrχ.trans hrχr
  have hr0 : 0 < r := by linarith
  have hfin : M.cutMoment 1 r ≠ ⊤ := M.cutMoment_one_ne_top_of_asymptotic hP r
  have hlowE := hχ r hrχr
  have hlow : a * r ^ M.α ≤ (M.cutMoment 1 r).toReal := by
    have ht := ENNReal.toReal_mono hfin hlowE
    rwa [ENNReal.toReal_ofReal
      (mul_nonneg ha.le (Real.rpow_nonneg hr0.le _))] at ht
  have hnear' := hnear r hr₀r
  calc
    (a / 2) * r ^ M.α ≤ (M.cutMoment 1 r).toReal / 2 := by linarith
    _ ≤ cutSourceBallMass M r
        (2 * (CriticalLRPConv.srcUpperConst M.S * (C * r))) := hnear'
    _ = cutSourceBallMass M r (D * r) := by
      rw [show D * r = 2 * (CriticalLRPConv.srcUpperConst M.S * (C * r)) by
        dsimp [D]
        ring]
    _ ≤ sourceBallMass M (D * r) := cutSourceBallMass_le_sourceBallMass M r (D * r)

/-- **Unconditional Case-1 lower half at the actual uncut source law.**
For some `a > 0`, `a r^α ≤ ∑_{x∈B_r} P_{β_c}(0↔x)` for every `r ≥ 1`.
The radius dilation from mass concentration is released by monotonicity and
`Real.div_rpow`; the diagonal handles the remaining bounded radii. -/
theorem exists_caseOne_sourceBallMass_lower (M : SourceModelData)
    (h3α : 3 * M.α < (M.d : ℝ)) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) (hα2 : M.α < 2) :
    ∃ a : ℝ, 0 < a ∧ ∀ r : ℝ, 1 ≤ r → a * r ^ M.α ≤ sourceBallMass M r := by
  classical
  obtain ⟨a, D, R₀, ha, hD, hR₀, hlarge⟩ :=
    exists_caseOne_scaled_sourceBallMass_lower M h3α hsub htop hα2
  let A : ℝ := min (a * (D ^ M.α)⁻¹) (((D * R₀) ^ M.α)⁻¹)
  have hDpow : 0 < D ^ M.α := Real.rpow_pos_of_pos hD _
  have hA : 0 < A := by
    dsimp [A]
    positivity
  refine ⟨A, hA, fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  by_cases hrD : D * R₀ ≤ r
  · have hDr : D ≤ r := by
      calc
        D = D * 1 := by ring
        _ ≤ D * R₀ := mul_le_mul_of_nonneg_left hR₀ hD.le
        _ ≤ r := hrD
    let s : ℝ := r / D
    have hs1 : 1 ≤ s := by
      dsimp [s]
      exact (one_le_div hD).2 hDr
    have hsR : R₀ ≤ s := by
      exact (le_div_iff₀ hD).2 (by rwa [mul_comm R₀ D])
    have hbase := hlarge s hsR
    have hDs : D * s = r := by dsimp [s]; field_simp
    have hscale : a * (D ^ M.α)⁻¹ * r ^ M.α = a * s ^ M.α := by
      dsimp [s]
      rw [Real.div_rpow hr0.le hD.le]
      field_simp [hDpow.ne']
    calc
      A * r ^ M.α ≤ (a * (D ^ M.α)⁻¹) * r ^ M.α :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hr0.le _)
      _ = a * s ^ M.α := hscale
      _ ≤ sourceBallMass M (D * s) := hbase
      _ = sourceBallMass M r := by rw [hDs]
  · have hrle : r ≤ D * R₀ := le_of_not_ge hrD
    have hTpos : 0 < D * R₀ := mul_pos hD (by linarith)
    have hrpow : r ^ M.α ≤ (D * R₀) ^ M.α :=
      Real.rpow_le_rpow hr0.le hrle M.hα.le
    have hsmall : A * r ^ M.α ≤ 1 := by
      calc
        A * r ^ M.α ≤ ((D * R₀) ^ M.α)⁻¹ * r ^ M.α :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hr0.le _)
        _ ≤ ((D * R₀) ^ M.α)⁻¹ * (D * R₀) ^ M.α :=
          mul_le_mul_of_nonneg_left hrpow
            (inv_nonneg.mpr (Real.rpow_nonneg hTpos.le _))
        _ = 1 := inv_mul_cancel₀ (Real.rpow_pos_of_pos hTpos _).ne'
    exact hsmall.trans (one_le_sourceBallMass M hr0.le)


/-- The corrected `r^{-d}` normalization of the Case-1 lower bound. -/
theorem exists_caseOne_normalizedSourceBallAverage_lower (M : SourceModelData)
    (h3α : 3 * M.α < (M.d : ℝ)) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) (hα2 : M.α < 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 1 ≤ r →
      c * r ^ (-(M.d : ℝ) + M.α) ≤ normalizedSourceBallAverage M r := by
  obtain ⟨c, hc, hlow⟩ := exists_caseOne_sourceBallMass_lower M h3α hsub htop hα2
  refine ⟨c, hc, fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  change c * r ^ (-(M.d : ℝ) + M.α) ≤ (r ^ (M.d : ℝ))⁻¹ * sourceBallMass M r
  calc
    c * r ^ (-(M.d : ℝ) + M.α) = (r ^ (M.d : ℝ))⁻¹ * (c * r ^ M.α) := by
      rw [← Real.rpow_neg hr0.le (M.d : ℝ), Real.rpow_add hr0]
      ring
    _ ≤ (r ^ (M.d : ℝ))⁻¹ * sourceBallMass M r :=
      mul_le_mul_of_nonneg_left (hlow r hr) (inv_nonneg.mpr (Real.rpow_nonneg hr0.le _))

/-- The upper half has exactly the named Theorem I.2.13 interface as its
input.  No pointwise two-point bound is introduced. -/
theorem exists_normalizedSourceBallAverage_upper_of_spatialTwoPointAverage
    (M : SourceModelData) (hupper : M2I215.SpatialTwoPointAverage M) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
      normalizedSourceBallAverage M r ≤ C * r ^ (-(M.d : ℝ) + M.α) := by
  obtain ⟨C, hC, hupper⟩ := hupper
  refine ⟨C, hC, fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  change (r ^ (M.d : ℝ))⁻¹ * sourceBallMass M r ≤ C * r ^ (-(M.d : ℝ) + M.α)
  calc
    (r ^ (M.d : ℝ))⁻¹ * sourceBallMass M r ≤
        (r ^ (M.d : ℝ))⁻¹ * (C * r ^ M.α) :=
      mul_le_mul_of_nonneg_left (hupper r hr) (inv_nonneg.mpr (Real.rpow_nonneg hr0.le _))
    _ = C * r ^ (-(M.d : ℝ) + M.α) := by
      rw [← Real.rpow_neg hr0.le (M.d : ℝ), Real.rpow_add hr0]
      ring

/-- Conditional corrected comparison.  The lower side needs no spatial-average
premise; the upper side consumes exactly Theorem I.2.13. -/
theorem exists_caseOne_normalizedSourceBallAverage_comparison_of_spatialTwoPointAverage
    (M : SourceModelData) (h3α : 3 * M.α < (M.d : ℝ))
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hα2 : M.α < 2) (hupper : M2I215.SpatialTwoPointAverage M) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
      c * r ^ (-(M.d : ℝ) + M.α) ≤ normalizedSourceBallAverage M r ∧
        normalizedSourceBallAverage M r ≤ C * r ^ (-(M.d : ℝ) + M.α) := by
  obtain ⟨c, hc, hlow⟩ :=
    exists_caseOne_normalizedSourceBallAverage_lower M h3α hsub htop hα2
  obtain ⟨C, hC, hupp⟩ := exists_normalizedSourceBallAverage_upper_of_spatialTwoPointAverage
    M hupper
  exact ⟨c, C, hc, hC, fun r hr => ⟨hlow r hr, hupp r hr⟩⟩

/-- The literal arXiv/PDF normalization `r^{-2}` cannot have the asserted
upper comparison when `d - α > 2`.  The only probability fact needed is the
diagonal `tau(0) = 1`. -/
theorem not_literal_squaredSourceBallAverage_upper (M : SourceModelData)
    (h2d : 2 < (M.d : ℝ) - M.α) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
      (r ^ (2 : ℝ))⁻¹ * sourceBallMass M r ≤ C * r ^ (-(M.d : ℝ) + M.α) := by
  rintro ⟨C, hC, hbound⟩
  let e : ℝ := 2 - (M.d : ℝ) + M.α
  have hlim : Tendsto (fun r : ℝ => r ^ e) atTop (𝓝 0) := by
    have hy : 0 < (M.d : ℝ) - M.α - 2 := by linarith
    have hee : e = -((M.d : ℝ) - M.α - 2) := by dsimp [e]; ring
    rw [hee]
    exact tendsto_rpow_neg_atTop hy
  have hlimC : Tendsto (fun r : ℝ => C * r ^ e) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul C
  have hev : ∀ᶠ r : ℝ in atTop, C * r ^ e < 1 :=
    (tendsto_order.1 hlimC).2 1 zero_lt_one
  obtain ⟨r, hrsmall, hr1⟩ := (hev.and (eventually_ge_atTop (1 : ℝ))).exists
  have hr0 : 0 < r := by linarith
  have hm := hbound r hr1
  have hdiag : (r ^ (2 : ℝ))⁻¹ ≤ C * r ^ (-(M.d : ℝ) + M.α) := by
    calc
      (r ^ (2 : ℝ))⁻¹ = (r ^ (2 : ℝ))⁻¹ * 1 := by ring
      _ ≤ (r ^ (2 : ℝ))⁻¹ * sourceBallMass M r :=
        mul_le_mul_of_nonneg_left (one_le_sourceBallMass M hr0.le)
          (inv_nonneg.mpr (Real.rpow_nonneg hr0.le _))
      _ ≤ C * r ^ (-(M.d : ℝ) + M.α) := hm
  have hlarge : 1 ≤ C * r ^ e := by
    have hone := mul_le_mul_of_nonneg_right hdiag (Real.rpow_nonneg hr0.le (2 : ℝ))
    calc
      1 = (r ^ (2 : ℝ))⁻¹ * r ^ (2 : ℝ) :=
        (inv_mul_cancel₀ (Real.rpow_pos_of_pos hr0 (2 : ℝ)).ne').symm
      _ ≤ (C * r ^ (-(M.d : ℝ) + M.α)) * r ^ (2 : ℝ) := hone
      _ = C * r ^ e := by
        calc
          (C * r ^ (-(M.d : ℝ) + M.α)) * r ^ (2 : ℝ) =
              C * (r ^ (-(M.d : ℝ) + M.α) * r ^ (2 : ℝ)) := by ring
          _ = C * r ^ ((-(M.d : ℝ) + M.α) + 2) := by rw [← Real.rpow_add hr0]
          _ = C * r ^ e := by
            congr 2
            dsimp [e]
            ring
  exact (not_lt_of_ge hlarge) hrsmall

end PercLib.CriticalLRP.I54



set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.I54.half_tsum_le_euclideanNear_of_weighted
#print axioms PercLib.CriticalLRP.I54.cutSourceBallMass_le_sourceBallMass
#print axioms PercLib.CriticalLRP.I54.tsum_cutTwoPoint_eq_cutMoment_toReal
#print axioms PercLib.CriticalLRP.I54.tsum_radial_cutTwoPoint_eq_gyrationMoment_toReal
#print axioms PercLib.CriticalLRP.I54.exists_caseOne_cutSourceBallMass_ge_half
#print axioms PercLib.CriticalLRP.I54.one_le_sourceBallMass
#print axioms PercLib.CriticalLRP.I54.exists_caseOne_scaled_sourceBallMass_lower
#print axioms PercLib.CriticalLRP.I54.exists_caseOne_sourceBallMass_lower
#print axioms PercLib.CriticalLRP.I54.exists_caseOne_normalizedSourceBallAverage_lower
#print axioms PercLib.CriticalLRP.I54.exists_normalizedSourceBallAverage_upper_of_spatialTwoPointAverage
#print axioms PercLib.CriticalLRP.I54.exists_caseOne_normalizedSourceBallAverage_comparison_of_spatialTwoPointAverage
#print axioms PercLib.CriticalLRP.I54.not_literal_squaredSourceBallAverage_upper
