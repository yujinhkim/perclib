/-
Integrated from member packet `smx9fpg1a/m6` after coordinator source review
and independent strict compilation. The full member-relative source mapping is
retained in this batch's integration documentation. This is PARTIAL support,
not a FULL numbered-row promotion.
-/
/-
# Quantitative coefficient-rate audit for Lemma I.5.13

New work in Ultramath `smx9fpg1a`, member `m6`, direction 6.
Read-only production base `02feb43807cc159ad3ae2fb37bae8b8dfab7a480`.

This module separates the proved five-arm remainder from the two normalization
rates still needed for the printed squared-logarithm error.  It also gives
machine-checked scalar obstructions to deriving those rates from logarithmic
integrability, or to discarding the factor `r^(2-α)` when `α < 2`.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I513.CoefficientAssembly.Main
public import PercLib.CriticalLRP.Analysis.LogTailCore

/-! Exact rate prerequisites and scalar obstructions for the I.5.13 coefficient step. -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

open MeasureTheory Finset Filter
open scoped ENNReal NNReal Topology BigOperators Asymptotics

namespace PercLib.CriticalLRP.Orchestration.I513.LogRate

open PercLib.CriticalLRP Orchestration
open PercLib.CriticalLRP.Analysis

/-- The logarithmically integrable profile `(log r)^(-3/2)` is an error
function in the exact source sense.  This is deliberately slower than the
squared-logarithm profile required by the printed I.5.13 remainder. -/
theorem isLogErrorFunction_log_rpow_neg_three_halves :
    Analysis.IsLogErrorFunction (fun r : ℝ => (Real.log r) ^ (-(3 / 2) : ℝ)) := by
  have hp : (1 : ℝ) < 3 / 2 := by norm_num
  refine ⟨?_, ?_⟩
  · refine ⟨by fun_prop, 2, by norm_num, ?_⟩
    have hint := Analysis.integrableOn_log_rpow_neg_div_id hp
    refine hint.congr_fun (fun r hr => ?_) measurableSet_Ioi
    have hlog : 0 < Real.log r := Real.log_pos (lt_trans (by norm_num) hr)
    rw [abs_of_pos (Real.rpow_pos_of_pos hlog _)]
  · simpa only [Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
        Real.tendsto_log_atTop

/-- Logarithmic integrability does not imply an `O((log r)^(-2))` bound.
The ratio of this example to the squared-logarithm profile is
`(log r)^(1/2)`, which diverges. -/
theorem not_isBigO_log_rpow_neg_three_halves_log_sq :
    ¬ (fun r : ℝ => (Real.log r) ^ (-(3 / 2) : ℝ)) =O[atTop]
      (fun r : ℝ => (Real.log r) ^ (-2 : ℝ)) := by
  intro hO
  obtain ⟨C, hC⟩ := hO.bound
  have htop : Tendsto (fun r : ℝ => (Real.log r) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp Real.tendsto_log_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_atTop.1 htop (C + 1)).and (hC.and (eventually_gt_atTop (1 : ℝ))))
  obtain ⟨hCN, hbound, hr1⟩ := hN (max N 2) (le_max_left _ _)
  have hlog : 0 < Real.log (max N 2) := Real.log_pos hr1
  have hf : 0 < (Real.log (max N 2)) ^ (-(3 / 2) : ℝ) :=
    Real.rpow_pos_of_pos hlog _
  have hg : 0 < (Real.log (max N 2)) ^ (-2 : ℝ) :=
    Real.rpow_pos_of_pos hlog _
  have hfac : (Real.log (max N 2)) ^ (-(3 / 2) : ℝ) =
      (Real.log (max N 2)) ^ (1 / 2 : ℝ) * (Real.log (max N 2)) ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hlog]
    congr 1
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hf, abs_of_pos hg, hfac] at hbound
  have hle : (Real.log (max N 2)) ^ (1 / 2 : ℝ) ≤ C :=
    le_of_mul_le_mul_right hbound hg
  linarith

/-- A genuine `IsLogErrorFunction` need not satisfy the coefficient-rate
premise used by the squared-logarithm closure theorem below. -/
theorem exists_isLogErrorFunction_not_isBigO_log_sq :
    ∃ δ : ℝ → ℝ, Analysis.IsLogErrorFunction δ ∧
      ¬ δ =O[atTop] (fun r : ℝ => (Real.log r) ^ (-2 : ℝ)) :=
  ⟨fun r => (Real.log r) ^ (-(3 / 2) : ℝ),
    isLogErrorFunction_log_rpow_neg_three_halves,
    not_isBigO_log_rpow_neg_three_halves_log_sq⟩

/-- When `α < 2`, even the exact squared-logarithm error cannot be multiplied
by the residual phase factor `r^(2-α)` while retaining the same order. -/
theorem not_isBigO_rpow_two_sub_alpha_mul_log_sq_of_alpha_lt_two
    {α : ℝ} (hα : α < 2) :
    ¬ (fun r : ℝ => r ^ (2 - α) * (Real.log r) ^ (-2 : ℝ)) =O[atTop]
      (fun r : ℝ => (Real.log r) ^ (-2 : ℝ)) := by
  intro hO
  obtain ⟨C, hC⟩ := hO.bound
  have htop : Tendsto (fun r : ℝ => r ^ (2 - α)) atTop atTop :=
    tendsto_rpow_atTop (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_atTop.1 htop (C + 1)).and (hC.and (eventually_gt_atTop (1 : ℝ))))
  obtain ⟨hCN, hbound, hr⟩ := hN (max N 2) (le_max_left _ _)
  have hr1 : 1 < max N 2 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr0 : 0 < max N 2 := zero_lt_one.trans hr1
  have hlog : 0 < Real.log (max N 2) := Real.log_pos hr1
  have hp : 0 < (max N 2) ^ (2 - α) := Real.rpow_pos_of_pos hr0 _
  have hg : 0 < (Real.log (max N 2)) ^ (-2 : ℝ) := Real.rpow_pos_of_pos hlog _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (mul_pos hp hg), abs_of_pos hg] at hbound
  have hle : (max N 2) ^ (2 - α) ≤ C := le_of_mul_le_mul_right hbound hg
  linarith

open PercLib.CriticalLRP.Orchestration.I513.CoefficientAssembly

/-- In the nonlong-range phase `2 ≤ α`, multiplication by `r^(2-α)` preserves
every eventual big-O estimate.  This is the phase distinction that cannot be
removed when `α < 2`. -/
theorem isBigO_rpow_two_sub_alpha_mul_of_two_le_alpha
    {α : ℝ} (hα : 2 ≤ α) {E L : ℝ → ℝ} (hE : E =O[atTop] L) :
    (fun r : ℝ => r ^ (2 - α) * E r) =O[atTop] L := by
  have hphase : (fun r : ℝ => r ^ (2 - α)) =O[atTop] (fun _ => (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hr) _), norm_one, one_mul]
    simpa using Real.rpow_le_rpow_of_exponent_le hr (show 2 - α ≤ 0 by linarith)
  simpa using hphase.mul hE

namespace SourceModelData

variable (M : SourceModelData)

/-- Exact closure of the three-channel `sourceError` under the two rates that
remain after the proved five-arm estimate.  The second rate is on the scaled
error `r^(2-α) * secondCoefficientError`; no absorption of that phase factor is
silently assumed. -/
theorem exists_sourceError_le_log_sq_of_rates
    (C D : ℝ) (hC : 0 < C) (hD : 0 ≤ D) (u : Fin M.d → ℝ)
    (hE1 : firstCoefficientError M =O[atTop]
      (fun r : ℝ => (Real.log r) ^ (-2 : ℝ)))
    (hE2 : (fun r : ℝ => r ^ (2 - M.α) * secondCoefficientError M u r) =O[atTop]
      (fun r : ℝ => (Real.log r) ^ (-2 : ℝ))) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ r : ℝ in atTop,
      sourceError C D M u r ≤ C' * I58.uNormSq u *
        ((M2.gyrationMoment M r).toReal *
          (r ^ (-1 : ℝ) * (Real.log r) ^ (-2 : ℝ))) := by
  obtain ⟨c₁, h₁⟩ := hE1.bound
  obtain ⟨c₂, h₂⟩ := hE2.bound
  let c₁' : ℝ := max c₁ 0
  let c₂' : ℝ := max c₂ 0
  have hc₁' : 0 ≤ c₁' := le_max_right _ _
  have hc₂' : 0 ≤ c₂' := le_max_right _ _
  have hterm1 : 0 ≤ 2 * M.α * c₁' :=
    mul_nonneg (mul_nonneg (by norm_num) M.hα.le) hc₁'
  have hterm2 : 0 ≤ D * c₂' := mul_nonneg hD hc₂'
  refine ⟨C + 2 * M.α * c₁' + D * c₂', by linarith, ?_⟩
  filter_upwards [h₁, h₂, eventually_ge_atTop (Real.exp 1)] with r h₁r h₂r hr
  have hlog1 : 1 ≤ Real.log r := by
    have h := Real.log_le_log (Real.exp_pos 1) hr
    simpa using h
  have hlog0 : 0 < Real.log r := lt_of_lt_of_le zero_lt_one hlog1
  have hr0 : 0 < r := by
    have hexp := Real.exp_pos 1
    linarith
  have hL0 : 0 ≤ (Real.log r) ^ (-2 : ℝ) := Real.rpow_nonneg hlog0.le _
  have hrpow : 0 ≤ r ^ (-1 : ℝ) := Real.rpow_nonneg hr0.le _
  have hu : 0 ≤ I58.uNormSq u := I58.uNormSq_nonneg u
  have hG : 0 ≤ (M2.gyrationMoment M r).toReal := ENNReal.toReal_nonneg
  have h₁' : |firstCoefficientError M r| ≤ c₁ * (Real.log r) ^ (-2 : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hL0] using h₁r
  have h₁'' : |firstCoefficientError M r| ≤ c₁' * (Real.log r) ^ (-2 : ℝ) :=
    h₁'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0)
  have h₂' : |r ^ (2 - M.α) * secondCoefficientError M u r| ≤
      c₂ * (Real.log r) ^ (-2 : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hL0] using h₂r
  have h₂'' : |r ^ (2 - M.α) * secondCoefficientError M u r| ≤
      c₂' * (Real.log r) ^ (-2 : ℝ) :=
    h₂'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0)
  have hpow : r ^ (-1 : ℝ) * r ^ (2 - M.α) = r ^ (1 - M.α) := by
    rw [← Real.rpow_add hr0]
    congr 1
    ring
  have hfirst :
      ((2 * M.α / r) * (I58.uNormSq u * (M2.gyrationMoment M r).toReal)) *
          |firstCoefficientError M r| ≤
        (2 * M.α * c₁') * I58.uNormSq u *
          ((M2.gyrationMoment M r).toReal *
            (r ^ (-1 : ℝ) * (Real.log r) ^ (-2 : ℝ))) := by
    calc
      _ = (2 * M.α) * (I58.uNormSq u *
            ((M2.gyrationMoment M r).toReal * r ^ (-1 : ℝ))) *
          |firstCoefficientError M r| := by
        rw [Real.rpow_neg_one, div_eq_mul_inv]
        ring
      _ ≤ (2 * M.α) * (I58.uNormSq u *
            ((M2.gyrationMoment M r).toReal * r ^ (-1 : ℝ))) *
          (c₁' * (Real.log r) ^ (-2 : ℝ)) :=
        mul_le_mul_of_nonneg_left h₁''
          (mul_nonneg (mul_nonneg (by norm_num) M.hα.le)
            (mul_nonneg hu (mul_nonneg hG hrpow)))
      _ = (2 * M.α * c₁') * I58.uNormSq u *
          ((M2.gyrationMoment M r).toReal *
            (r ^ (-1 : ℝ) * (Real.log r) ^ (-2 : ℝ))) := by ring
  have hsecond :
      (D * I58.uNormSq u *
          ((M2.gyrationMoment M r).toReal * r ^ (1 - M.α))) *
          |secondCoefficientError M u r| ≤
        (D * c₂') * I58.uNormSq u *
          ((M2.gyrationMoment M r).toReal *
            (r ^ (-1 : ℝ) * (Real.log r) ^ (-2 : ℝ))) := by
    calc
      _ = D * I58.uNormSq u *
            ((M2.gyrationMoment M r).toReal * r ^ (-1 : ℝ)) *
          |r ^ (2 - M.α) * secondCoefficientError M u r| := by
        rw [← hpow, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
        ring
      _ ≤ D * I58.uNormSq u *
            ((M2.gyrationMoment M r).toReal * r ^ (-1 : ℝ)) *
          (c₂' * (Real.log r) ^ (-2 : ℝ)) :=
        mul_le_mul_of_nonneg_left h₂''
          (mul_nonneg (mul_nonneg hD hu) (mul_nonneg hG hrpow))
      _ = (D * c₂') * I58.uNormSq u *
          ((M2.gyrationMoment M r).toReal *
            (r ^ (-1 : ℝ) * (Real.log r) ^ (-2 : ℝ))) := by ring
  unfold sourceError
  calc
    _ ≤ C * I58.uNormSq u *
          ((M2.gyrationMoment M r).toReal *
            (r ^ (-1 : ℝ) * (Real.log r) ^ (-2 : ℝ))) +
        (2 * M.α * c₁') * I58.uNormSq u *
          ((M2.gyrationMoment M r).toReal *
            (r ^ (-1 : ℝ) * (Real.log r) ^ (-2 : ℝ))) +
        (D * c₂') * I58.uNormSq u *
          ((M2.gyrationMoment M r).toReal *
            (r ^ (-1 : ℝ) * (Real.log r) ^ (-2 : ℝ))) :=
      add_le_add (add_le_add le_rfl hfirst) hsecond
    _ = (C + 2 * M.α * c₁' + D * c₂') * I58.uNormSq u *
        ((M2.gyrationMoment M r).toReal *
          (r ^ (-1 : ℝ) * (Real.log r) ^ (-2 : ℝ))) := by ring

/-- Conditional printed-scale source-leading estimate.  Its inputs are exactly
`E1 = O((log r)^(-2))` and `r^(2-α) E2 = O((log r)^(-2))`; the already proved
five-arm rate is supplied internally from Case 2/3 HD and sharpness. -/
theorem exists_sourceLeading_log_sq_of_rates
    (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (u : Fin M.d → ℝ)
    (hE1 : firstCoefficientError M =O[atTop]
      (fun r : ℝ => (Real.log r) ^ (-2 : ℝ)))
    (hE2 : (fun r : ℝ => r ^ (2 - M.α) * secondCoefficientError M u r) =O[atTop]
      (fun r : ℝ => (Real.log r) ^ (-2 : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
      |(M.betaCrit : ℝ) * |deriv M.K r| * fourTermBracket M u r -
        sourceLeading M u r| ≤ C * I58.uNormSq u *
          ((M2.gyrationMoment M r).toReal *
            (r ^ (-1 : ℝ) * (Real.log r) ^ (-2 : ℝ))) := by
  obtain ⟨C, D, hC, hD, hbound⟩ :=
    CoefficientAssembly.SourceModelData.exists_sourceLeading_explicit_error
      M hreg hsub htop u
  obtain ⟨C', hC', herr⟩ := exists_sourceError_le_log_sq_of_rates
    M C D hC hD u hE1 hE2
  refine ⟨C', hC', ?_⟩
  filter_upwards [hbound, herr] with r hb he
  exact hb.trans he

/-- Ordinary-rate specialization in the phase `2 ≤ α`: the residual phase
factor is bounded, so only the two unscaled coefficient errors are needed. -/
theorem exists_sourceLeading_log_sq_of_rates_of_two_le_alpha
    (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hα : 2 ≤ M.α) (u : Fin M.d → ℝ)
    (hE1 : firstCoefficientError M =O[atTop]
      (fun r : ℝ => (Real.log r) ^ (-2 : ℝ)))
    (hE2 : secondCoefficientError M u =O[atTop]
      (fun r : ℝ => (Real.log r) ^ (-2 : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
      |(M.betaCrit : ℝ) * |deriv M.K r| * fourTermBracket M u r -
        sourceLeading M u r| ≤ C * I58.uNormSq u *
          ((M2.gyrationMoment M r).toReal *
            (r ^ (-1 : ℝ) * (Real.log r) ^ (-2 : ℝ))) :=
  exists_sourceLeading_log_sq_of_rates M hreg hsub htop u hE1
    (isBigO_rpow_two_sub_alpha_mul_of_two_le_alpha hα hE2)

/-- Compact-tail a.e. derivative form of the conditional printed error.
All differentiability and absolute-continuity qualifications are inherited
from the reviewed I.5.8 package; this theorem adds only the two coefficient
rate inputs and performs no attained-corner derivative assertion. -/
theorem exists_compact_tail_ae_hasDerivAt_log_sq_of_rates
    (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (A : ℕ → Finset M.V) (hAmono : Monotone A) (hA : ∀ x : M.V, ∃ n, x ∈ A n)
    (S : ℕ → Finset (Sym2 M.V)) (hSmono : Monotone S)
    (hS : ∀ e : Sym2 M.V, ∃ n, e ∈ S n) (u : Fin M.d → ℝ)
    (hE1 : firstCoefficientError M =O[atTop]
      (fun r : ℝ => (Real.log r) ^ (-2 : ℝ)))
    (hE2 : (fun r : ℝ => r ^ (2 - M.α) * secondCoefficientError M u r) =O[atTop]
      (fun r : ℝ => (Real.log r) ^ (-2 : ℝ))) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 < C ∧
      ∀ {I : Set ℝ} {a b c : ℝ}, (∀ r ∈ I, R ≤ r) →
      (∀ r ∈ I, r ≤ c) → Set.uIcc a b ⊆ I → a ≤ b → b < c →
      ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo a b →
        HasDerivAt (fun r => (M2.displacementMoment M 1 r u).toReal)
          ((M.betaCrit : ℝ) * |deriv M.K x| * fourTermBracket M u x) x ∧
        |deriv (fun r => (M2.displacementMoment M 1 r u).toReal) x -
          sourceLeading M u x| ≤ C * I58.uNormSq u *
            ((M2.gyrationMoment M x).toReal *
              (x ^ (-1 : ℝ) * (Real.log x) ^ (-2 : ℝ))) := by
  obtain ⟨R₀, C, D, hR₀, hC, hD, hreview⟩ :=
    CoefficientAssembly.SourceModelData.exists_compact_tail_ae_hasDerivAt_sourceError
      M hreg hsub htop A hAmono hA S hSmono hS u
  obtain ⟨C', hC', herr⟩ := exists_sourceError_le_log_sq_of_rates
    M C D hC hD u hE1 hE2
  obtain ⟨N, hN⟩ := eventually_atTop.1 herr
  let R : ℝ := max R₀ N
  have hR : 1 ≤ R := le_trans hR₀ (le_max_left _ _)
  refine ⟨R, C', hR, hC', ?_⟩
  intro I a b c hRI hIc hsubI hab hbc
  have hRI₀ : ∀ r ∈ I, R₀ ≤ r := by
    intro r hr
    exact le_trans (le_max_left _ _) (hRI r hr)
  filter_upwards [hreview hRI₀ hIc hsubI hab hbc] with x hx
  intro hxab
  have hxI : x ∈ I := hsubI (Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hxab))
  have hxN : N ≤ x := le_trans (le_max_right _ _) (hRI x hxI)
  exact ⟨(hx hxab).1, (hx hxab).2.trans (hN x hxN)⟩

end SourceModelData

end PercLib.CriticalLRP.Orchestration.I513.LogRate

end
