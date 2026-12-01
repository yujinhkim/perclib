/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Literal Case-2/Case-3 radius calibration for Hutchcroft Lemma I.5.11.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.NearMass
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Radius calibration for Lemma I.5.11

This file does not assume the first-moment asymptotics from Proposition I.4.2.
Its theorems take the precise lower comparison which that proposition supplies,
and derive the source proof's radius choice on an explicit large-radius range.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.Orchestration.I511

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.Orchestration.M2

/-- Convert a finite real near-mass upper bound and a first-moment lower
comparison into the exact `2 * near ≤ χ` premise used by `NearFar`. -/
theorem two_radialNear_le_cutMoment_of_real_bounds (M : SourceModelData)
    (r R A B : ℝ) (hA : 0 ≤ A)
    (hnear : (∑' y : M.V, if dot (toVec y) (toVec y) ≤ R ^ 2 then
      cutTwoPointE M r y else 0) ≤ ENNReal.ofReal A)
    (hAB : 2 * A ≤ B)
    (hχ : ENNReal.ofReal B ≤ M.cutMoment 1 r) :
    (∑' y : M.V, if dot (toVec y) (toVec y) ≤ R ^ 2 then
        cutTwoPointE M r y else 0) +
      (∑' y : M.V, if dot (toVec y) (toVec y) ≤ R ^ 2 then
        cutTwoPointE M r y else 0) ≤ M.cutMoment 1 r := by
  calc
    (∑' y : M.V, if dot (toVec y) (toVec y) ≤ R ^ 2 then
        cutTwoPointE M r y else 0) +
        (∑' y : M.V, if dot (toVec y) (toVec y) ≤ R ^ 2 then
          cutTwoPointE M r y else 0)
        ≤ ENNReal.ofReal A + ENNReal.ofReal A := add_le_add hnear hnear
    _ = ENNReal.ofReal (2 * A) := by
      rw [← ENNReal.ofReal_add hA hA]
      ring_nf
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal hAB
    _ ≤ M.cutMoment 1 r := hχ

/-- **Case 2 radius calibration.**  From a positive lower comparison
`a * r^α ≤ χ(r)` and the proved HD+ near-mass estimate, there are `c > 0` and
`r₀ ≥ 1` such that the literal source radius `R = c*r^(α/2)` satisfies both
the near-mass theorem's norm cutoff and `2 * N_R ≤ χ` for every `r ≥ r₀`.
No assertion is made here about the bounded interval `1 ≤ r < r₀`. -/
theorem exists_case2_two_radialNear_le_cutMoment (M : SourceModelData)
    (hd : 6 < M.d) (C : ℝ) (hC : 0 < C)
    (hb : ∀ x y : M.V, x ≠ y → M.twoPoint M.betaCrit x y
      ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (a : ℝ) (ha : 0 < a)
    (hχ : ∀ r : ℝ, 1 ≤ r →
      ENNReal.ofReal (a * r ^ M.α) ≤ M.cutMoment 1 r) :
    ∃ c r₀ : ℝ, 0 < c ∧ 1 ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
      2 ≤ CriticalLRPConv.srcUpperConst M.S * (c * r ^ (M.α / 2)) ∧
      (∑' y : M.V, if dot (toVec y) (toVec y) ≤
          (c * r ^ (M.α / 2)) ^ 2 then cutTwoPointE M r y else 0) +
        (∑' y : M.V, if dot (toVec y) (toVec y) ≤
          (c * r ^ (M.α / 2)) ^ 2 then cutTwoPointE M r y else 0) ≤
        M.cutMoment 1 r := by
  obtain ⟨K, hK, hnear⟩ := exists_radialNear_le_ofReal_case2 M hd C hC hb
  let U : ℝ := CriticalLRPConv.srcUpperConst M.S
  have hU : 0 < U := CriticalLRPConv.srcUpperConst_pos M.S
  let D : ℝ := 2 * K * U ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  let c : ℝ := min 1 (a / (2 * D))
  have hc : 0 < c := lt_min one_pos (div_pos ha (by positivity))
  have hc1 : c ≤ 1 := min_le_left _ _
  have hca : c ≤ a / (2 * D) := min_le_right _ _
  have hcD : D * c ≤ a / 2 := by
    calc
      D * c ≤ D * (a / (2 * D)) := mul_le_mul_of_nonneg_left hca hD.le
      _ = a / 2 := by field_simp [ne_of_gt hD]
  have hcsq : c ^ 2 ≤ c := by nlinarith
  have hc_small : 2 * K * (U * c) ^ 2 ≤ a := by
    have hmul : D * c ^ 2 ≤ D * c := mul_le_mul_of_nonneg_left hcsq hD.le
    dsimp [D] at hmul
    nlinarith
  have ht : Tendsto (fun r : ℝ => c * r ^ (M.α / 2)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc (_root_.tendsto_rpow_atTop (half_pos M.hα))
  have hev : ∀ᶠ r : ℝ in atTop,
      1 ≤ r ∧ 2 ≤ U * (c * r ^ (M.α / 2)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      ht.eventually (eventually_ge_atTop (2 / U))] with r hr hR
    exact ⟨hr, by simpa [mul_comm] using (div_le_iff₀ hU).mp hR⟩
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 hev
  have hr₀1 : 1 ≤ r₀ := (hr₀ r₀ le_rfl).1
  refine ⟨c, r₀, hc, hr₀1, fun r hr => ?_⟩
  have hr1 : 1 ≤ r := hr₀1.trans hr
  have hUr : 2 ≤ U * (c * r ^ (M.α / 2)) := (hr₀ r hr).2
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hR0 : 0 ≤ c * r ^ (M.α / 2) := mul_nonneg hc.le (Real.rpow_nonneg hr0 _)
  have hN := hnear r (c * r ^ (M.α / 2)) hR0 (by simpa [U] using hUr)
  have hpow_sq : (r ^ (M.α / 2)) ^ (2 : ℕ) = r ^ M.α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0]
    congr 1
    ring
  have hreal : 2 * (K * (U * (c * r ^ (M.α / 2))) ^ 2) ≤ a * r ^ M.α := by
    calc
      2 * (K * (U * (c * r ^ (M.α / 2))) ^ 2) =
          (2 * K * (U * c) ^ 2) * r ^ M.α := by
        rw [mul_pow, mul_pow, hpow_sq]
        ring
      _ ≤ a * r ^ M.α :=
        mul_le_mul_of_nonneg_right hc_small (Real.rpow_nonneg hr0 _)
  exact ⟨by simpa [U] using hUr,
    two_radialNear_le_cutMoment_of_real_bounds M r (c * r ^ (M.α / 2))
      (K * (U * (c * r ^ (M.α / 2))) ^ 2) (a * r ^ M.α) (by positivity)
      (by simpa [U] using hN) hreal (hχ r hr1)⟩

/-- **Literal Case 3 radius calibration.**  The source radius is kept exactly
as `R = c*r*sqrt(log r)`.  The explicit threshold `r₀ > 1` is essential: at
`r = 1` this formula gives `R = 0`, outside the domain of the logarithmic
near-mass bound.  For every `r ≥ r₀`, this proof also has `sqrt r ≤ R`, hence
`log r ≤ 2*log R`; this cancels the extra logarithm in `R^2/log R`. -/
theorem exists_case3_two_radialNear_le_cutMoment (M : SourceModelData)
    (h : M.Case3HD) (a : ℝ) (ha : 0 < a)
    (hχ : ∀ r : ℝ, 1 ≤ r →
      ENNReal.ofReal (a * r ^ (2 : ℕ)) ≤ M.cutMoment 1 r) :
    ∃ c r₀ : ℝ, 0 < c ∧ 1 < r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
      1 < c * r * Real.sqrt (Real.log r) ∧
      Real.sqrt r ≤ c * r * Real.sqrt (Real.log r) ∧
      2 ≤ CriticalLRPConv.srcUpperConst M.S *
        (c * r * Real.sqrt (Real.log r)) ∧
      (∑' y : M.V, if dot (toVec y) (toVec y) ≤
          (c * r * Real.sqrt (Real.log r)) ^ 2 then cutTwoPointE M r y else 0) +
        (∑' y : M.V, if dot (toVec y) (toVec y) ≤
          (c * r * Real.sqrt (Real.log r)) ^ 2 then cutTwoPointE M r y else 0) ≤
        M.cutMoment 1 r := by
  obtain ⟨K, hK, hnear⟩ := exists_radialNear_le_ofReal_logRadius_case3 M h
  let U : ℝ := CriticalLRPConv.srcUpperConst M.S
  have hU : 0 < U := CriticalLRPConv.srcUpperConst_pos M.S
  let D : ℝ := 4 * K
  have hD : 0 < D := by dsimp [D]; positivity
  let c : ℝ := min 1 (a / (2 * D))
  have hc : 0 < c := lt_min one_pos (div_pos ha (by positivity))
  have hc1 : c ≤ 1 := min_le_left _ _
  have hca : c ≤ a / (2 * D) := min_le_right _ _
  have hcD : D * c ≤ a / 2 := by
    calc
      D * c ≤ D * (a / (2 * D)) := mul_le_mul_of_nonneg_left hca hD.le
      _ = a / 2 := by field_simp [ne_of_gt hD]
  have hcsq : c ^ 2 ≤ c := by nlinarith
  have hc_small : 4 * K * c ^ 2 ≤ a := by
    have hmul : D * c ^ 2 ≤ D * c := mul_le_mul_of_nonneg_left hcsq hD.le
    dsimp [D] at hmul
    nlinarith
  let A : ℝ := max (1 / c) (2 / U) + 2
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hA2 : 2 ≤ A := by
    have hmax : 0 ≤ max (1 / c) (2 / U) :=
      (by positivity : 0 ≤ 1 / c).trans (le_max_left _ _)
    dsimp [A]
    linarith
  have hcA : 1 / c ≤ A := by
    dsimp [A]
    have := le_max_left (1 / c) (2 / U)
    linarith
  have hUA : 2 / U ≤ A := by
    dsimp [A]
    have := le_max_right (1 / c) (2 / U)
    linarith
  let r₀ : ℝ := max (Real.exp 1) (A ^ 2)
  have hr₀1 : 1 < r₀ := by
    exact (Real.one_lt_exp_iff.mpr one_pos).trans_le (le_max_left _ _)
  refine ⟨c, r₀, hc, hr₀1, fun r hr => ?_⟩
  have hrExp : Real.exp 1 ≤ r := (le_max_left _ _).trans hr
  have hr1 : 1 ≤ r := by
    have := Real.one_lt_exp_iff.mpr one_pos
    linarith
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hrpos : 0 < r := by linarith
  have hA_le : A ≤ Real.sqrt r := by
    rw [← Real.sqrt_sq hA0]
    exact Real.sqrt_le_sqrt ((le_max_right (Real.exp 1) (A ^ 2)).trans hr)
  have hlog1 : 1 ≤ Real.log r := (Real.le_log_iff_exp_le hrpos).2 hrExp
  have hsqrtlog1 : 1 ≤ Real.sqrt (Real.log r) := by
    have hs := Real.sqrt_le_sqrt hlog1
    simpa using hs
  have hcsqrt : 1 ≤ c * Real.sqrt r := by
    have hcA' : 1 ≤ c * A := by
      have hmul := (div_le_iff₀ hc).mp hcA
      simpa [mul_comm] using hmul
    exact hcA'.trans (mul_le_mul_of_nonneg_left hA_le hc.le)
  have hcr : Real.sqrt r ≤ c * r := by
    have hmul := mul_le_mul_of_nonneg_right hcsqrt (Real.sqrt_nonneg r)
    calc
      Real.sqrt r ≤ (c * Real.sqrt r) * Real.sqrt r := by simpa using hmul
      _ = c * r := by rw [mul_assoc, Real.mul_self_sqrt hr0]
  have hsR : Real.sqrt r ≤ c * r * Real.sqrt (Real.log r) := by
    calc
      Real.sqrt r ≤ c * r := hcr
      _ ≤ c * r * Real.sqrt (Real.log r) := by
        have hmul := mul_le_mul_of_nonneg_left hsqrtlog1
          (mul_nonneg hc.le hr0)
        simpa using hmul
  have hsqrt2 : 2 ≤ Real.sqrt r := hA2.trans hA_le
  have hR1 : 1 < c * r * Real.sqrt (Real.log r) := by linarith
  have hUR : 2 ≤ U * (c * r * Real.sqrt (Real.log r)) := by
    have hUA' : 2 ≤ U * A := by
      have hmul := (div_le_iff₀ hU).mp hUA
      simpa [mul_comm] using hmul
    calc
      2 ≤ U * A := hUA'
      _ ≤ U * Real.sqrt r := mul_le_mul_of_nonneg_left hA_le hU.le
      _ ≤ U * (c * r * Real.sqrt (Real.log r)) :=
        mul_le_mul_of_nonneg_left hsR hU.le
  have hN := hnear r (c * r * Real.sqrt (Real.log r)) hR1 (by simpa [U] using hUR)
  have hlogr0 : 0 ≤ Real.log r := by linarith
  have hlogR0 : 0 < Real.log (c * r * Real.sqrt (Real.log r)) := Real.log_pos hR1
  have hlog : Real.log r ≤ 2 * Real.log (c * r * Real.sqrt (Real.log r)) := by
    have hmono := Real.log_le_log (Real.sqrt_pos.2 hrpos) hsR
    rw [Real.log_sqrt hr0] at hmono
    linarith
  have hratio : Real.log r * (Real.log (c * r * Real.sqrt (Real.log r)))⁻¹ ≤ 2 := by
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hlogR0).2 hlog
  have hRsq : (c * r * Real.sqrt (Real.log r)) ^ (2 : ℕ) =
      c ^ 2 * r ^ (2 : ℕ) * Real.log r := by
    calc
      (c * r * Real.sqrt (Real.log r)) ^ (2 : ℕ) =
          c ^ 2 * r ^ (2 : ℕ) * (Real.sqrt (Real.log r)) ^ (2 : ℕ) := by ring
      _ = c ^ 2 * r ^ (2 : ℕ) * Real.log r := by rw [Real.sq_sqrt hlogr0]
  have hreal : 2 * (K * (c * r * Real.sqrt (Real.log r)) ^ (2 : ℕ) *
      (Real.log (c * r * Real.sqrt (Real.log r)))⁻¹) ≤ a * r ^ (2 : ℕ) := by
    calc
      2 * (K * (c * r * Real.sqrt (Real.log r)) ^ (2 : ℕ) *
          (Real.log (c * r * Real.sqrt (Real.log r)))⁻¹) =
          (2 * K * c ^ 2 * r ^ (2 : ℕ)) *
            (Real.log r * (Real.log (c * r * Real.sqrt (Real.log r)))⁻¹) := by
        rw [hRsq]
        ring
      _ ≤ (2 * K * c ^ 2 * r ^ (2 : ℕ)) * 2 :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (4 * K * c ^ 2) * r ^ (2 : ℕ) := by ring
      _ ≤ a * r ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_right hc_small (sq_nonneg r)
  exact ⟨hR1, hsR, by simpa [U] using hUR,
    two_radialNear_le_cutMoment_of_real_bounds M r
      (c * r * Real.sqrt (Real.log r))
      (K * (c * r * Real.sqrt (Real.log r)) ^ (2 : ℕ) *
        (Real.log (c * r * Real.sqrt (Real.log r)))⁻¹)
      (a * r ^ (2 : ℕ)) (by positivity) (by simpa [U] using hN) hreal (hχ r hr1)⟩

/-- Combine the near/far step with a real first-moment lower comparison.
The left side keeps the exact factor `1/2` coming from `NearFar`. -/
theorem radial_moment_expectation_lower_of_firstMoment (M : SourceModelData)
    (p : ℕ) (r R B : ℝ) (hR : 0 ≤ R)
    (hnear : (∑' y : M.V, if dot (toVec y) (toVec y) ≤ R ^ 2 then
      cutTwoPointE M r y else 0) ≠ ⊤)
    (hsmall : (∑' y : M.V, if dot (toVec y) (toVec y) ≤ R ^ 2 then
        cutTwoPointE M r y else 0) +
      (∑' y : M.V, if dot (toVec y) (toVec y) ≤ R ^ 2 then
        cutTwoPointE M r y else 0) ≤ M.cutMoment 1 r)
    (hχ : ENNReal.ofReal B ≤ M.cutMoment 1 r) :
    ENNReal.ofReal (R ^ (2 * p) * B / 2) ≤
      ∫⁻ ω, ∑' y : M.V,
        (PercLib.Percolation.Bond.cluster ω (0 : M.V)).indicator
          (fun z => ENNReal.ofReal ((dot (toVec z) (toVec z)) ^ p)) y
        ∂(M.cutLaw r) := by
  calc
    ENNReal.ofReal (R ^ (2 * p) * B / 2) =
        ENNReal.ofReal (R ^ (2 * p)) * (ENNReal.ofReal B / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
        ENNReal.ofReal_mul (pow_nonneg hR _)]
      norm_num [mul_div_assoc]
    _ ≤ ENNReal.ofReal (R ^ (2 * p)) * (M.cutMoment 1 r / 2) := by gcongr
    _ ≤ _ := M8.radial_moment_expectation_lower M p r R hnear hsmall

/-- **Case 2 of Lemma I.5.11 on an explicit large-radius range.**  Assuming
only the stated lower comparison from Proposition I.4.2, the actual cutoff
cluster expectation is at least a positive constant times `r^((p+1)α)`.
The proof uses the source radius `c*r^(α/2)` literally. -/
theorem exists_case2_radial_moment_expectation_lower (M : SourceModelData)
    (hd : 6 < M.d) (C : ℝ) (hC : 0 < C)
    (hb : ∀ x y : M.V, x ≠ y → M.twoPoint M.betaCrit x y
      ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (a : ℝ) (ha : 0 < a)
    (hχ : ∀ r : ℝ, 1 ≤ r →
      ENNReal.ofReal (a * r ^ M.α) ≤ M.cutMoment 1 r) (p : ℕ) :
    ∃ b r₀ : ℝ, 0 < b ∧ 1 ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
      ENNReal.ofReal (b * r ^ (((p : ℝ) + 1) * M.α)) ≤
        ∫⁻ ω, ∑' y : M.V,
          (PercLib.Percolation.Bond.cluster ω (0 : M.V)).indicator
            (fun z => ENNReal.ofReal ((dot (toVec z) (toVec z)) ^ p)) y
          ∂(M.cutLaw r) := by
  obtain ⟨K, hK, hnear⟩ := exists_radialNear_le_ofReal_case2 M hd C hC hb
  obtain ⟨c, r₀, hc, hr₀1, hcal⟩ :=
    exists_case2_two_radialNear_le_cutMoment M hd C hC hb a ha hχ
  refine ⟨a * c ^ (2 * p) / 2, r₀, by positivity, hr₀1, fun r hr => ?_⟩
  have hr1 : 1 ≤ r := hr₀1.trans hr
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hrpos : 0 < r := by linarith
  have hR0 : 0 ≤ c * r ^ (M.α / 2) :=
    mul_nonneg hc.le (Real.rpow_nonneg hr0 _)
  have hUr : 2 ≤ CriticalLRPConv.srcUpperConst M.S *
    (c * r ^ (M.α / 2)) := (hcal r hr).1
  have hsmall := (hcal r hr).2
  have hN := hnear r (c * r ^ (M.α / 2)) hR0 hUr
  have hfin : (∑' y : M.V, if dot (toVec y) (toVec y) ≤
      (c * r ^ (M.α / 2)) ^ 2 then cutTwoPointE M r y else 0) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hN
  have hbase := radial_moment_expectation_lower_of_firstMoment M p r
    (c * r ^ (M.α / 2)) (a * r ^ M.α) hR0 hfin hsmall (hχ r hr1)
  have hpow2p : (r ^ (M.α / 2)) ^ (2 * p) = r ^ ((p : ℝ) * M.α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0]
    congr 1
    push_cast
    ring
  have hpowadd : r ^ ((p : ℝ) * M.α) * r ^ M.α =
      r ^ (((p : ℝ) + 1) * M.α) := by
    rw [← Real.rpow_add hrpos]
    congr 1
    ring
  have heq : (a * c ^ (2 * p) / 2) * r ^ (((p : ℝ) + 1) * M.α) =
      (c * r ^ (M.α / 2)) ^ (2 * p) * (a * r ^ M.α) / 2 := by
    rw [mul_pow, hpow2p, ← hpowadd]
    ring
  rw [heq]
  exact hbase

/-- **Case 3 of Lemma I.5.11 on an explicit large-radius range.**  The
conclusion has the literal source normalization `r^(2*(p+1))*(log r)^p`,
and is proved for the actual cutoff cluster expectation.  The initial interval
`1 ≤ r < r₀` is deliberately not asserted. -/
theorem exists_case3_radial_moment_expectation_lower (M : SourceModelData)
    (h : M.Case3HD) (a : ℝ) (ha : 0 < a)
    (hχ : ∀ r : ℝ, 1 ≤ r →
      ENNReal.ofReal (a * r ^ (2 : ℕ)) ≤ M.cutMoment 1 r) (p : ℕ) :
    ∃ b r₀ : ℝ, 0 < b ∧ 1 < r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
      ENNReal.ofReal (b * r ^ (((p : ℝ) + 1) * 2) * (Real.log r) ^ p) ≤
        ∫⁻ ω, ∑' y : M.V,
          (PercLib.Percolation.Bond.cluster ω (0 : M.V)).indicator
            (fun z => ENNReal.ofReal ((dot (toVec z) (toVec z)) ^ p)) y
          ∂(M.cutLaw r) := by
  obtain ⟨K, hK, hnear⟩ := exists_radialNear_le_ofReal_logRadius_case3 M h
  obtain ⟨c, r₀, hc, hr₀1, hcal⟩ :=
    exists_case3_two_radialNear_le_cutMoment M h a ha hχ
  refine ⟨a * c ^ (2 * p) / 2, r₀, by positivity, hr₀1, fun r hr => ?_⟩
  have hr1 : 1 ≤ r := hr₀1.le.trans hr
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hR1 : 1 < c * r * Real.sqrt (Real.log r) := (hcal r hr).1
  have hR0 : 0 ≤ c * r * Real.sqrt (Real.log r) := by linarith
  have hUr : 2 ≤ CriticalLRPConv.srcUpperConst M.S *
    (c * r * Real.sqrt (Real.log r)) := (hcal r hr).2.2.1
  have hsmall := (hcal r hr).2.2.2
  have hN := hnear r (c * r * Real.sqrt (Real.log r)) hR1 hUr
  have hfin : (∑' y : M.V, if dot (toVec y) (toVec y) ≤
      (c * r * Real.sqrt (Real.log r)) ^ 2 then cutTwoPointE M r y else 0) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hN
  have hbase := radial_moment_expectation_lower_of_firstMoment M p r
    (c * r * Real.sqrt (Real.log r)) (a * r ^ (2 : ℕ)) hR0 hfin hsmall (hχ r hr1)
  have hlogr0 : 0 ≤ Real.log r := Real.log_nonneg hr1
  have hsqrtpow : (Real.sqrt (Real.log r)) ^ (2 * p) = (Real.log r) ^ p := by
    rw [pow_mul, Real.sq_sqrt hlogr0]
  have hRpow : (c * r * Real.sqrt (Real.log r)) ^ (2 * p) =
      c ^ (2 * p) * r ^ (2 * p) * (Real.log r) ^ p := by
    simp only [mul_pow, hsqrtpow]
  have hrpow : r ^ (((p : ℝ) + 1) * 2) = r ^ (2 * p + 2 : ℕ) := by
    rw [← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have heq : (a * c ^ (2 * p) / 2) * r ^ (((p : ℝ) + 1) * 2) *
      (Real.log r) ^ p =
      (c * r * Real.sqrt (Real.log r)) ^ (2 * p) * (a * r ^ (2 : ℕ)) / 2 := by
    rw [hrpow, hRpow, pow_add]
    ring
  rw [heq]
  exact hbase


/-- An eventual positive first-moment comparison can be made global by
reducing its constant.  On the bounded remaining interval this uses only the
model-independent fact `1 ≤ χ(r)`, not any nondegeneracy of spatial moments. -/
theorem exists_cutMoment_one_rpow_lower_of_eventual (M : SourceModelData)
    (q a rχ : ℝ) (ha : 0 < a) (hq : 0 ≤ q) (hrχ : 1 ≤ rχ)
    (hχ : ∀ r : ℝ, rχ ≤ r →
      ENNReal.ofReal (a * r ^ q) ≤ M.cutMoment 1 r) :
    ∃ a' : ℝ, 0 < a' ∧ ∀ r : ℝ, 1 ≤ r →
      ENNReal.ofReal (a' * r ^ q) ≤ M.cutMoment 1 r := by
  let D : ℝ := max 1 (rχ ^ q)
  have hD : 0 < D := one_pos.trans_le (le_max_left _ _)
  let a' : ℝ := min a (1 / D)
  have ha' : 0 < a' := lt_min ha (div_pos one_pos hD)
  refine ⟨a', ha', fun r hr1 => ?_⟩
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hrχ0 : (0 : ℝ) ≤ rχ := by linarith
  rcases le_total rχ r with hr | hr
  · have hreal : a' * r ^ q ≤ a * r ^ q :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hr0 _)
    exact (ENNReal.ofReal_le_ofReal hreal).trans (hχ r hr)
  · have hrpow : r ^ q ≤ rχ ^ q := Real.rpow_le_rpow hr0 hr hq
    have hreal : a' * r ^ q ≤ 1 := by
      calc
        a' * r ^ q ≤ (1 / D) * r ^ q :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hr0 _)
        _ ≤ (1 / D) * D := mul_le_mul_of_nonneg_left
          (hrpow.trans (le_max_right _ _)) (div_nonneg zero_le_one hD.le)
        _ = 1 := one_div_mul_cancel (ne_of_gt hD)
    calc
      ENNReal.ofReal (a' * r ^ q) ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hreal
      _ = 1 := ENNReal.ofReal_one
      _ ≤ M.cutMoment 1 r := M.one_le_cutMoment_one r

/-- Eventual-comparison form of `exists_case2_two_radialNear_le_cutMoment`. -/
theorem exists_case2_two_radialNear_le_cutMoment_of_eventual (M : SourceModelData)
    (hd : 6 < M.d) (C : ℝ) (hC : 0 < C)
    (hb : ∀ x y : M.V, x ≠ y → M.twoPoint M.betaCrit x y
      ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (a rχ : ℝ) (ha : 0 < a) (hrχ : 1 ≤ rχ)
    (hχ : ∀ r : ℝ, rχ ≤ r →
      ENNReal.ofReal (a * r ^ M.α) ≤ M.cutMoment 1 r) :
    ∃ c r₀ : ℝ, 0 < c ∧ 1 ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
      2 ≤ CriticalLRPConv.srcUpperConst M.S * (c * r ^ (M.α / 2)) ∧
      (∑' y : M.V, if dot (toVec y) (toVec y) ≤
          (c * r ^ (M.α / 2)) ^ 2 then cutTwoPointE M r y else 0) +
        (∑' y : M.V, if dot (toVec y) (toVec y) ≤
          (c * r ^ (M.α / 2)) ^ 2 then cutTwoPointE M r y else 0) ≤
        M.cutMoment 1 r := by
  obtain ⟨a', ha', hχ'⟩ := exists_cutMoment_one_rpow_lower_of_eventual
    M M.α a rχ ha M.hα.le hrχ hχ
  exact exists_case2_two_radialNear_le_cutMoment M hd C hC hb a' ha' hχ'

/-- Eventual-comparison form of `exists_case3_two_radialNear_le_cutMoment`. -/
theorem exists_case3_two_radialNear_le_cutMoment_of_eventual (M : SourceModelData)
    (h : M.Case3HD) (a rχ : ℝ) (ha : 0 < a) (hrχ : 1 ≤ rχ)
    (hχ : ∀ r : ℝ, rχ ≤ r →
      ENNReal.ofReal (a * r ^ (2 : ℕ)) ≤ M.cutMoment 1 r) :
    ∃ c r₀ : ℝ, 0 < c ∧ 1 < r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
      1 < c * r * Real.sqrt (Real.log r) ∧
      Real.sqrt r ≤ c * r * Real.sqrt (Real.log r) ∧
      2 ≤ CriticalLRPConv.srcUpperConst M.S *
        (c * r * Real.sqrt (Real.log r)) ∧
      (∑' y : M.V, if dot (toVec y) (toVec y) ≤
          (c * r * Real.sqrt (Real.log r)) ^ 2 then cutTwoPointE M r y else 0) +
        (∑' y : M.V, if dot (toVec y) (toVec y) ≤
          (c * r * Real.sqrt (Real.log r)) ^ 2 then cutTwoPointE M r y else 0) ≤
        M.cutMoment 1 r := by
  have hχpow : ∀ r : ℝ, rχ ≤ r →
      ENNReal.ofReal (a * r ^ (2 : ℝ)) ≤ M.cutMoment 1 r := by
    intro r hr
    rw [Real.rpow_two]
    exact hχ r hr
  obtain ⟨a', ha', hχ'⟩ := exists_cutMoment_one_rpow_lower_of_eventual
    M 2 a rχ ha (by norm_num) hrχ hχpow
  have hχ2 : ∀ r : ℝ, 1 ≤ r →
      ENNReal.ofReal (a' * r ^ (2 : ℕ)) ≤ M.cutMoment 1 r := by
    intro r hr
    rw [← Real.rpow_two]
    exact hχ' r hr
  exact exists_case3_two_radialNear_le_cutMoment M h a' ha' hχ2

/-- Eventual-comparison form of the Case 2 spatial-moment bound. -/
theorem exists_case2_radial_moment_expectation_lower_of_eventual
    (M : SourceModelData) (hd : 6 < M.d) (C : ℝ) (hC : 0 < C)
    (hb : ∀ x y : M.V, x ≠ y → M.twoPoint M.betaCrit x y
      ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (a rχ : ℝ) (ha : 0 < a) (hrχ : 1 ≤ rχ)
    (hχ : ∀ r : ℝ, rχ ≤ r →
      ENNReal.ofReal (a * r ^ M.α) ≤ M.cutMoment 1 r) (p : ℕ) :
    ∃ b r₀ : ℝ, 0 < b ∧ 1 ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
      ENNReal.ofReal (b * r ^ (((p : ℝ) + 1) * M.α)) ≤
        ∫⁻ ω, ∑' y : M.V,
          (PercLib.Percolation.Bond.cluster ω (0 : M.V)).indicator
            (fun z => ENNReal.ofReal ((dot (toVec z) (toVec z)) ^ p)) y
          ∂(M.cutLaw r) := by
  obtain ⟨a', ha', hχ'⟩ := exists_cutMoment_one_rpow_lower_of_eventual
    M M.α a rχ ha M.hα.le hrχ hχ
  exact exists_case2_radial_moment_expectation_lower M hd C hC hb a' ha' hχ' p

/-- Eventual-comparison form of the Case 3 spatial-moment bound. -/
theorem exists_case3_radial_moment_expectation_lower_of_eventual
    (M : SourceModelData) (h : M.Case3HD) (a rχ : ℝ) (ha : 0 < a) (hrχ : 1 ≤ rχ)
    (hχ : ∀ r : ℝ, rχ ≤ r →
      ENNReal.ofReal (a * r ^ (2 : ℕ)) ≤ M.cutMoment 1 r) (p : ℕ) :
    ∃ b r₀ : ℝ, 0 < b ∧ 1 < r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
      ENNReal.ofReal (b * r ^ (((p : ℝ) + 1) * 2) * (Real.log r) ^ p) ≤
        ∫⁻ ω, ∑' y : M.V,
          (PercLib.Percolation.Bond.cluster ω (0 : M.V)).indicator
            (fun z => ENNReal.ofReal ((dot (toVec z) (toVec z)) ^ p)) y
          ∂(M.cutLaw r) := by
  have hχpow : ∀ r : ℝ, rχ ≤ r →
      ENNReal.ofReal (a * r ^ (2 : ℝ)) ≤ M.cutMoment 1 r := by
    intro r hr
    rw [Real.rpow_two]
    exact hχ r hr
  obtain ⟨a', ha', hχ'⟩ := exists_cutMoment_one_rpow_lower_of_eventual
    M 2 a rχ ha (by norm_num) hrχ hχpow
  have hχ2 : ∀ r : ℝ, 1 ≤ r →
      ENNReal.ofReal (a' * r ^ (2 : ℕ)) ≤ M.cutMoment 1 r := by
    intro r hr
    rw [← Real.rpow_two]
    exact hχ' r hr
  exact exists_case3_radial_moment_expectation_lower M h a' ha' hχ2 p

end PercLib.CriticalLRP.Orchestration.I511

#print axioms PercLib.CriticalLRP.Orchestration.I511.two_radialNear_le_cutMoment_of_real_bounds
#print axioms PercLib.CriticalLRP.Orchestration.I511.exists_case2_two_radialNear_le_cutMoment
#print axioms PercLib.CriticalLRP.Orchestration.I511.exists_case3_two_radialNear_le_cutMoment
#print axioms PercLib.CriticalLRP.Orchestration.I511.radial_moment_expectation_lower_of_firstMoment
#print axioms PercLib.CriticalLRP.Orchestration.I511.exists_case2_radial_moment_expectation_lower
#print axioms PercLib.CriticalLRP.Orchestration.I511.exists_case3_radial_moment_expectation_lower
#print axioms PercLib.CriticalLRP.Orchestration.I511.exists_cutMoment_one_rpow_lower_of_eventual
#print axioms PercLib.CriticalLRP.Orchestration.I511.exists_case2_two_radialNear_le_cutMoment_of_eventual
#print axioms PercLib.CriticalLRP.Orchestration.I511.exists_case3_two_radialNear_le_cutMoment_of_eventual
#print axioms PercLib.CriticalLRP.Orchestration.I511.exists_case2_radial_moment_expectation_lower_of_eventual
#print axioms PercLib.CriticalLRP.Orchestration.I511.exists_case3_radial_moment_expectation_lower_of_eventual
