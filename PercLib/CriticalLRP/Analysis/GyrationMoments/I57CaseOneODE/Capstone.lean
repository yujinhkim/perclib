module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57CaseOneODE.Core

/-!
# Case-1 capstone for the second directional-moment ODE
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public section

noncomputable section

open MeasureTheory Measure Finset Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I57CaseOneODE

open PercLib.CriticalLRP Orchestration
open I513.CoefficientAssembly
open PercLib.CriticalLRP.I58FluxTransport I58Covariance

namespace SourceModelData

variable (M : SourceModelData)

/-- Case 1 (`d > 3α`) of Lemma I.5.7 in compact-tail almost-everywhere form.

For every nonzero direction, the actual second directional displacement moment has
its genuine four-term derivative almost everywhere, and its difference from the
literal source leading sum is bounded by that leading sum times one explicit
logarithmically integrable error tending to zero.  The directional comparison
constant and its comparison inequality are retained. -/
theorem exists_caseOne_normalized_secondDisplacementMoment_ode
    (h3α : 3 * M.α < (M.d : ℝ)) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) {u : Fin M.d → ℝ} (hu : u ≠ 0) :
    ∃ R : ℝ, 1 ≤ R ∧
      ∀ {I : Set ℝ} {a b c : ℝ}, (∀ r ∈ I, R ≤ r) →
      (∀ r ∈ I, r ≤ c) → Set.uIcc a b ⊆ I →
      ∀ (A : ℕ → Finset M.V), Monotone A → (∀ x : M.V, ∃ n, x ∈ A n) →
      ∀ (S : ℕ → Finset (Sym2 M.V)), Monotone S → (∀ e : Sym2 M.V, ∃ n, e ∈ S n) →
      a ≤ b → b < c →
      ∃ C : ℝ, 0 ≤ C ∧ (∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2) ∧
      Analysis.IsLogErrorFunction (i57CaseOneODEError M C u) ∧
      ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo a b →
        HasDerivAt (fun r => (M2.displacementMoment M 1 r u).toReal)
          ((M.betaCrit : ℝ) * |deriv M.K x| * fourTermBracket M u x) x ∧
        |deriv (fun r => (M2.displacementMoment M 1 r u).toReal) x - sourceLeading M u x| ≤
          i57CaseOneODEError M C u x * sourceLeading M u x := by
  have hβR : 0 < (M.betaCrit : ℝ) := PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hβ : 0 < M.betaCrit := by exact_mod_cast hβR
  obtain ⟨C, hC, hCle⟩ := M.exists_directional_sq_le_srcNorm u
  obtain ⟨R₀, hR₀1, hKneg, hreview⟩ :=
    I58FinalReview.Orchestration.SourceModelData.exists_ac_and_ae_normalized_secondDisplacementMoment_i58_of_subcritical_first
      M hβ hsub
  have hQ := I513.NormalizedAssembly.SourceModelData.tendsto_finiteBall_dotR_div_pow_mul_sourceBallMoment M hu
  have hQlow : ∀ᶠ r : ℝ in atTop, 1 / 2 <
      (∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2) /
        (r ^ (M.d + 2) * M2.DirectionalCovariance.sourceBallMoment M.S u) :=
    (tendsto_order.1 hQ).1 (1 / 2) (by norm_num)
  have hQhigh : ∀ᶠ r : ℝ in atTop,
      (∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2) /
        (r ^ (M.d + 2) * M2.DirectionalCovariance.sourceBallMoment M.S u) < 2 :=
    (tendsto_order.1 hQ).2 2 (by norm_num)
  have hE1 : ∀ᶠ r : ℝ in atTop, |firstCoefficientError M r| < 1 := by
    have ht := (I57CaseOne.SourceModelData.firstCoefficientError_isLogErrorFunction_caseOne
      M h3α hsub htop).2
    exact (tendsto_order.1 ((tendsto_zero_iff_abs_tendsto_zero (firstCoefficientError M)).1 ht)).2
      1 zero_lt_one
  have hE2 : ∀ᶠ r : ℝ in atTop, |secondCoefficientError M u r| < 1 := by
    have ht := (I57CaseOne.SourceModelData.secondCoefficientError_isLogErrorFunction_caseOne
      M h3α hsub htop hu).2
    exact (tendsto_order.1 ((tendsto_zero_iff_abs_tendsto_zero (secondCoefficientError M u)).1 ht)).2
      1 zero_lt_one
  have hprep := hQlow.and (hQhigh.and
    ((TriangleAverage.eventually_pow_div_ncard_le M).and (hE1.and hE2)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hprep
  let R := max R₀ N
  refine ⟨R, le_trans hR₀1 (le_max_left _ _), ?_⟩
  intro I a b c hRI hIc hsubI A hAmono hA S hSmono hS hab hbc
  have hRI₀ : ∀ r ∈ I, R₀ ≤ r := fun r hr => le_trans (le_max_left _ _) (hRI r hr)
  rcases hreview hRI₀ hIc hsubI A hAmono hA S hSmono hS u hab hbc with
    ⟨hAC, hInt, hFTC, C₀, hC₀, hCle₀, hDer⟩
  refine ⟨C, hC, hCle, i57CaseOneODEError_isLogErrorFunction M C u h3α hsub htop hu, ?_⟩
  filter_upwards [hDer] with x hx
  intro hxab
  have hxI : x ∈ I := hsubI (Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hxab))
  have hprepX := hN x (le_trans (le_max_right _ _) (hRI x hxI))
  have hx1 : 1 ≤ x := le_trans (le_trans hR₀1 (le_max_left _ _)) (hRI x hxI)
  have hxpos : 0 < x := zero_lt_one.trans_le hx1
  have hκ := (hx hxab).1
  have hraw := (hx hxab).2.1
  have hsharp := (hx hxab).2.2.2.1
  have h1x : M.cutMoment 1 x ≠ ⊤ :=
    cutMoment_ne_top_of_subcritical_first M hβ hsub hxpos 1
  have hconn : (E1Sign.connMass M x).toReal =
      (∫⁻ ω, clusterVol ω (0 : M.V) ^ 2 * clusterVolIn ω (0 : M.V) (M.ball x)
        ∂(M.cutLaw x)).toReal := by
    rw [LemmaI410Model.connMass_eq_jointMoment_one]
    rfl
  have hrem : |deriv (fun r => (M2.displacementMoment M 1 r u).toReal) x /
      ((M.betaCrit : ℝ) * |deriv M.K x|) - rawLeading M u x| ≤
      3 * (C * x ^ 2) * (E1Sign.connMass M x).toReal +
        6 * (∫⁻ ω, clusterVol ω (0 : M.V) * clusterVolIn ω (0 : M.V) (M.ball x) *
          spatialMomentENN (fun y => dotR u y ^ 2) 0 ω ∂(M.cutLaw x)).toReal := by
    have hHfin := (M.i58_remainders_ne_top_of_one u hxpos.le h1x).1
    have hqenn := I58Factoring.SourceModelData.firstConnectedError_le_ofReal_mul_cubeWindow M u (r := x)
      hC hCle
    have hqreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hHfin) hqenn
    rw [I58Factoring.SourceModelData.firstConnectedError_eq_lintegral] at hqreal
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hC (sq_nonneg x))] at hqreal
    rw [← hconn] at hqreal
    apply hsharp.trans
    apply add_le_add ?_ le_rfl
    have hmul := mul_le_mul_of_nonneg_left hqreal (by norm_num : (0 : ℝ) ≤ 3)
    convert hmul using 1
    ring
  have hbound := normalized_derivative_error_bound_aux M hβR hC hxpos hu h1x hκ hraw
    (by simpa only [I58Covariance.SourceModelData.dotR_eq_M2_dot] using hrem)
    hprepX.1 hprepX.2.1 hprepX.2.2.1
    hprepX.2.2.2.1 hprepX.2.2.2.2
  exact ⟨by simpa only [fourTermBracket] using hraw, hbound⟩

end SourceModelData
end PercLib.CriticalLRP.I57CaseOneODE
