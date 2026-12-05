/-
New work in Ultramath `smx7u053k`, member `m4`, Direction D.
Read-only production base `02feb43807cc159ad3ae2fb37bae8b8dfab7a480`.
Source: Hutchcroft, arXiv:2508.18807v1, Lemma I.5.11, PDF p. 64.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I511Eventual.Basic

/-!
# Eventual source-facing assembly of Lemma I.5.11

The printed `r ≥ 1` assertion is not repeated: the exact power-law source
witness has zero cutoff kernel on an initial interval.  These theorems prove
the valid large-radius statement at the actual `M.cutLaw`, for every natural
`p` (hence in particular for every source exponent `p ≥ 1`).  The only
probabilistic phase inputs in the final wrappers are the named subcritical
finite-mean condition and divergence of the uncut critical mean.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.Orchestration.I511

open PercLib.CriticalLRP Orchestration M2

/-- A normalized first-moment limit gives a positive eventual power lower
comparison at the actual cutoff first moment.  This is kept upstream of
I.5.13, whose earlier `p = 1` consumer contains the same scalar argument. -/
theorem exists_cutMoment_one_lower_data_of_tendsto (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) :
    ∃ a rχ : ℝ, 0 < a ∧ 1 ≤ rχ ∧ ∀ r : ℝ, rχ ≤ r →
      ENNReal.ofReal (a * r ^ M.α) ≤ M.cutMoment 1 r := by
  have hβ : (M.betaCrit : ℝ) ≠ 0 := M.betaCrit_coe_ne_zero_of_hP hP
  let κ : ℝ := M.α / (M.betaCrit : ℝ)
  have hκ : 0 < κ := div_pos M.hα (M.betaCrit_coe_pos hβ)
  have hlt : ∀ᶠ r : ℝ in atTop,
      (1 / 2 : ℝ) < (M.cutMassAt r 0).toReal / (κ * r ^ M.α) :=
    (tendsto_order.1 hP).1 (1 / 2) (by norm_num)
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hlt.and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨κ / 2, max 1 R, by positivity, le_max_left _ _, fun r hr => ?_⟩
  have hrR : R ≤ r := (le_max_right _ _).trans hr
  have hrr := (hR r hrR).1
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hr0 : 0 < r := by linarith
  have hκr : 0 < κ * r ^ M.α := mul_pos hκ (Real.rpow_pos_of_pos hr0 _)
  rw [SourceModelData.cutMassAt_zero_eq_cutMoment, lt_div_iff₀ hκr] at hrr
  have hreal : (κ / 2) * r ^ M.α ≤ (M.cutMoment 1 r).toReal := by
    nlinarith
  calc
    ENNReal.ofReal ((κ / 2) * r ^ M.α) ≤
        ENNReal.ofReal (M.cutMoment 1 r).toReal := ENNReal.ofReal_le_ofReal hreal
    _ = M.cutMoment 1 r := ENNReal.ofReal_toReal (M.cutMoment_one_ne_top_of_asymptotic hP r)

/-- **Lemma I.5.11, Case 2, all exponents.**  The normalized first-moment
limit is an input here; its HD/phase derivation is supplied by the next
wrapper.  Both the Euclidean `2p`-moment and the law are the actual model
objects, and the conclusion is eventual with a positive radius-independent
constant. -/
theorem exists_case2_radial_moment_expectation_lower_of_asymptotic
    (M : SourceModelData) (h2 : M.Case2HD)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) (p : ℕ) :
    ∃ b r₀ : ℝ, 0 < b ∧ 1 ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
      ENNReal.ofReal (b * r ^ (((p : ℝ) + 1) * M.α)) ≤
        ∫⁻ ω, ∑' y : M.V,
          (PercLib.Percolation.Bond.cluster ω (0 : M.V)).indicator
            (fun z => ENNReal.ofReal ((dot (toVec z) (toVec z)) ^ p)) y
          ∂(M.cutLaw r) := by
  obtain ⟨a, rχ, ha, hrχ, hχ⟩ := exists_cutMoment_one_lower_data_of_tendsto M hP
  obtain ⟨C, hC, hHD⟩ := M.exists_one_le_twoPoint_bound_of_case2HD h2
  exact exists_case2_radial_moment_expectation_lower_of_eventual
    M h2.1 C (zero_lt_one.trans_le hC) hHD a rχ ha hrχ hχ p

/-- **Lemma I.5.11, Case 3, all exponents.**  The source logarithmic power
`p` is retained exactly; `Case3HD` supplies `d = 6` and `α = 2`. -/
theorem exists_case3_radial_moment_expectation_lower_of_asymptotic
    (M : SourceModelData) (h3 : M.Case3HD)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) (p : ℕ) :
    ∃ b r₀ : ℝ, 0 < b ∧ 1 < r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
      ENNReal.ofReal (b * r ^ (((p : ℝ) + 1) * 2) * (Real.log r) ^ p) ≤
        ∫⁻ ω, ∑' y : M.V,
          (PercLib.Percolation.Bond.cluster ω (0 : M.V)).indicator
            (fun z => ENNReal.ofReal ((dot (toVec z) (toVec z)) ^ p)) y
          ∂(M.cutLaw r) := by
  obtain ⟨a, rχ, ha, hrχ, hχ⟩ := exists_cutMoment_one_lower_data_of_tendsto M hP
  have hχ2 : ∀ r : ℝ, rχ ≤ r →
      ENNReal.ofReal (a * r ^ (2 : ℕ)) ≤ M.cutMoment 1 r := by
    intro r hr
    simpa only [h3.2.1, Real.rpow_two] using hχ r hr
  exact exists_case3_radial_moment_expectation_lower_of_eventual
    M h3 a rχ ha hrχ hχ2 p

/-- **Case-2 source wrapper with no first-moment-rate premise.**  Literal
HD(2) and the two named phase-transition inputs derive the normalized first
moment limit, which in turn proves the eventual radial lower bound. -/
theorem exists_case2_radial_moment_expectation_lower_of_case2HD
    (M : SourceModelData) (h2 : M.Case2HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤) (p : ℕ) :
    ∃ b r₀ : ℝ, 0 < b ∧ 1 ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
      ENNReal.ofReal (b * r ^ (((p : ℝ) + 1) * M.α)) ≤
        ∫⁻ ω, ∑' y : M.V,
          (PercLib.Percolation.Bond.cluster ω (0 : M.V)).indicator
            (fun z => ENNReal.ofReal ((dot (toVec z) (toVec z)) ^ p)) y
          ∂(M.cutLaw r) := by
  have hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) := by
    simpa only [SourceModelData.cutMassReal] using
      I512.tendsto_cutMassReal_ratio_of_HD23 M (Or.inl h2) hsub htop
  exact exists_case2_radial_moment_expectation_lower_of_asymptotic M h2 hP p

/-- **Case-3 source wrapper with no first-moment-rate premise.**  The
subcritical finite-mean condition is not confused with the explicitly retained
uncut critical-mean divergence. -/
theorem exists_case3_radial_moment_expectation_lower_of_case3HD
    (M : SourceModelData) (h3 : M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤) (p : ℕ) :
    ∃ b r₀ : ℝ, 0 < b ∧ 1 < r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
      ENNReal.ofReal (b * r ^ (((p : ℝ) + 1) * 2) * (Real.log r) ^ p) ≤
        ∫⁻ ω, ∑' y : M.V,
          (PercLib.Percolation.Bond.cluster ω (0 : M.V)).indicator
            (fun z => ENNReal.ofReal ((dot (toVec z) (toVec z)) ^ p)) y
          ∂(M.cutLaw r) := by
  have hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) := by
    simpa only [SourceModelData.cutMassReal] using
      I512.tendsto_cutMassReal_ratio_of_HD23 M (Or.inr h3) hsub htop
  exact exists_case3_radial_moment_expectation_lower_of_asymptotic M h3 hP p

/-- **Corrected eventual form of Lemma I.5.11 under its literal two regimes.**
The conclusion is the appropriate Case-2 or Case-3 bound, at the genuine
cutoff cluster law and for every natural `p`.  No assertion is made on the
obstructed bounded initial radius interval. -/
theorem lemma_I_5_11_eventual (M : SourceModelData)
    (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤) (p : ℕ) :
    (∃ b r₀ : ℝ, 0 < b ∧ 1 ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
      ENNReal.ofReal (b * r ^ (((p : ℝ) + 1) * M.α)) ≤
        ∫⁻ ω, ∑' y : M.V,
          (PercLib.Percolation.Bond.cluster ω (0 : M.V)).indicator
            (fun z => ENNReal.ofReal ((dot (toVec z) (toVec z)) ^ p)) y
          ∂(M.cutLaw r)) ∨
    (∃ b r₀ : ℝ, 0 < b ∧ 1 < r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
      ENNReal.ofReal (b * r ^ (((p : ℝ) + 1) * 2) * (Real.log r) ^ p) ≤
        ∫⁻ ω, ∑' y : M.V,
          (PercLib.Percolation.Bond.cluster ω (0 : M.V)).indicator
            (fun z => ENNReal.ofReal ((dot (toVec z) (toVec z)) ^ p)) y
          ∂(M.cutLaw r)) := by
  rcases hreg with h2 | h3
  · exact Or.inl (exists_case2_radial_moment_expectation_lower_of_case2HD
      M h2 hsub htop p)
  · exact Or.inr (exists_case3_radial_moment_expectation_lower_of_case3HD
      M h3 hsub htop p)

end PercLib.CriticalLRP.Orchestration.I511
