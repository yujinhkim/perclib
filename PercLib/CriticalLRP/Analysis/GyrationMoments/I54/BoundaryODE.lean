/-
Integrated from member packet `smx9hs04l/m2` after coordinator source review
and independent strict compilation. Detailed source mappings are retained in
the batch documentation. This is PARTIAL support, not a FULL promotion.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I54.BoundaryBasic
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I52CaseOne.ShortRange
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57HydroMixed.Conditional
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57HydroVolume.Main

/-! # The marginal-Hydro ODE input needed by Corollary I.5.4

For `d = 3α` plus `Hydro`, the accepted mixed-moment reduction leaves the
second-window limit.  This module proves the actual second directional-moment
ODE from that limit, without asserting logarithmic integrability.  Consequently
the `α < 2` analysis needs no power-saving error rate.  The sharper form starts
only from the pairwise-distinct sum left by the accepted diagonal decomposition.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public section

noncomputable section

open MeasureTheory Measure Finset Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I54Boundary

open PercLib.CriticalLRP Orchestration
open PercLib.CriticalLRP.Orchestration.M2
open MeasureTheory PercLib.Probability PercLib.Percolation.Bond
open PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS
open I513.CoefficientAssembly
open PercLib.CriticalLRP.I58FluxTransport I58Covariance
open I57CaseOneODE

/-- The distinct off-diagonal limit implies the full second-window limit and
hence convergence of the actual mixed spatial ratio. -/
theorem mixedSpatialRatio_tendsto_zero_of_distinct (M : SourceModelData)
    (u : Fin M.d → ℝ) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M)
    (hDistinct : DistinctSecondWindowLimit M u) :
    Tendsto (I57Case1Mixed.Orchestration.SourceModelData.mixedSpatialRatio M u)
      atTop (𝓝 0) := by
  obtain ⟨_, _, hP⟩ := PropositionI42Source.caseTwo M hsub htop hd hH
  obtain ⟨C₀, hC₀, hCle⟩ := M.exists_directional_sq_le_srcNorm u
  have hSecond : SecondWindowLimit M u := by
    exact I57CaseFour.secondWindow_tendsto_zero_of_distinct
      M u hP hd hC₀ hCle hDistinct
  exact I57CaseFour.mixedSpatialRatio_tendsto_zero_of_secondWindow
    M u hP hd hH hSecond

/-- The explicit I.5.7 error tends to zero in the marginal-Hydro regime once
its second window is controlled.  No logarithmic-integrability assertion is
made: it is unnecessary in the source's `α < 2` regime. -/
theorem i57CaseOneODEError_tendsto_zero_of_secondWindow (M : SourceModelData)
    (C : ℝ) {u : Fin M.d → ℝ} (hu : u ≠ 0) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M)
    (hSecond : SecondWindowLimit M u) :
    Tendsto (i57CaseOneODEError M C u) atTop (𝓝 0) := by
  obtain ⟨_, _, hP⟩ := PropositionI42Source.caseTwo M hsub htop hd hH
  have hV := I57HydroVolume.i57FirstVolumeWindowError_tendsto_zero_of_sharpness
    M hsub htop hd hH
  have hG := I57CaseFour.mixedSpatialRatio_tendsto_zero_of_secondWindow
    M u hP hd hH hSecond
  have hE1 := I513.CoefficientAssembly.SourceModelData.tendsto_firstCoefficientError M hP
  have hE2 := I513.CoefficientAssembly.SourceModelData.tendsto_secondCoefficientError M hP hu
  have hE1a := (tendsto_zero_iff_abs_tendsto_zero (firstCoefficientError M)).1 hE1
  have hE2a := (tendsto_zero_iff_abs_tendsto_zero (secondCoefficientError M u)).1 hE2
  have hsum := ((((hV.const_mul (3 * C *
      (4 / M2.DirectionalCovariance.sourceBallMoment M.S u))).add
    (hG.const_mul (6 * (2 : ℝ) ^ (M.d + 1)))).add
    (hG.const_mul (6 * (4 / M2.DirectionalCovariance.sourceBallMoment M.S u)))).add
    hE1a).add hE2a
  change Tendsto (fun r : ℝ =>
    (3 * C * (4 / M2.DirectionalCovariance.sourceBallMoment M.S u)) *
        M.i57FirstVolumeWindowError r +
      (6 * (2 : ℝ) ^ (M.d + 1)) *
        I57Case1Mixed.Orchestration.SourceModelData.mixedSpatialRatio M u r +
      (6 * (4 / M2.DirectionalCovariance.sourceBallMoment M.S u)) *
        I57Case1Mixed.Orchestration.SourceModelData.mixedSpatialRatio M u r +
      |firstCoefficientError M r| + |secondCoefficientError M u r|) atTop (𝓝 0)
  simpa only [mul_zero, add_zero, Function.comp_apply] using hsum

/-- Compact absolute continuity and the actual ODE error bound on a positive
tail.  This is the marginal-Hydro analogue of the Case-1 compact capstone, but
its conclusion intentionally carries no logarithmic error package. -/
theorem exists_boundary_normalized_compact_fixed (M : SourceModelData)
    {u : Fin M.d → ℝ} (C : ℝ) (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) (hu : u ≠ 0) :
    ∃ R : ℝ, 1 ≤ R ∧
      ∀ {I : Set ℝ} {a b c : ℝ}, (∀ r ∈ I, R ≤ r) →
      (∀ r ∈ I, r ≤ c) → Set.uIcc a b ⊆ I →
      ∀ (A : ℕ → Finset M.V), Monotone A → (∀ x : M.V, ∃ n, x ∈ A n) →
      ∀ (S : ℕ → Finset (Sym2 M.V)), Monotone S → (∀ e : Sym2 M.V, ∃ n, e ∈ S n) →
      a ≤ b → b < c →
      AbsolutelyContinuousOnInterval
        (fun r => (M2.displacementMoment M 1 r u).toReal) a b ∧
      ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo a b →
        HasDerivAt (fun r => (M2.displacementMoment M 1 r u).toReal)
          ((M.betaCrit : ℝ) * |deriv M.K x| * fourTermBracket M u x) x ∧
        |deriv (fun r => (M2.displacementMoment M 1 r u).toReal) x - sourceLeading M u x| ≤
          i57CaseOneODEError M C u x * sourceLeading M u x := by
  have hβR : 0 < (M.betaCrit : ℝ) := PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hβ : 0 < M.betaCrit := by exact_mod_cast hβR
  obtain ⟨_, _, hP⟩ := PropositionI42Source.caseTwo M hsub htop hd hH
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
    have ht := I513.CoefficientAssembly.SourceModelData.tendsto_firstCoefficientError M hP
    exact (tendsto_order.1 ((tendsto_zero_iff_abs_tendsto_zero
      (firstCoefficientError M)).1 ht)).2 1 zero_lt_one
  have hE2 : ∀ᶠ r : ℝ in atTop, |secondCoefficientError M u r| < 1 := by
    have ht := I513.CoefficientAssembly.SourceModelData.tendsto_secondCoefficientError M hP hu
    exact (tendsto_order.1 ((tendsto_zero_iff_abs_tendsto_zero
      (secondCoefficientError M u)).1 ht)).2 1 zero_lt_one
  have hprep := hQlow.and (hQhigh.and
    ((TriangleAverage.eventually_pow_div_ncard_le M).and (hE1.and hE2)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hprep
  let R := max R₀ N
  refine ⟨R, le_trans hR₀1 (le_max_left _ _), ?_⟩
  intro I a b c hRI hIc hsubI A hAmono hA S hSmono hS hab hbc
  have hRI₀ : ∀ r ∈ I, R₀ ≤ r := fun r hr => le_trans (le_max_left _ _) (hRI r hr)
  rcases hreview hRI₀ hIc hsubI A hAmono hA S hSmono hS u hab hbc with
    ⟨hAC, hInt, hFTC, C₀, hC₀, hCle₀, hDer⟩
  refine ⟨hAC, ?_⟩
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
    have hqenn := I58Factoring.SourceModelData.firstConnectedError_le_ofReal_mul_cubeWindow
      M u (r := x) hC hCle
    have hqreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hHfin) hqenn
    rw [I58Factoring.SourceModelData.firstConnectedError_eq_lintegral] at hqreal
    simp only [ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg hC (sq_nonneg x))] at hqreal
    rw [← hconn] at hqreal
    apply hsharp.trans
    apply add_le_add ?_ le_rfl
    have hmul := mul_le_mul_of_nonneg_left hqreal (by norm_num : (0 : ℝ) ≤ 3)
    convert hmul using 1
    ring
  have hbound := I57CaseOneODE.SourceModelData.normalized_derivative_error_bound_aux
    M hβR hC hxpos hu h1x hκ hraw
    (by simpa only [I58Covariance.SourceModelData.dotR_eq_M2_dot] using hrem)
    hprepX.1 hprepX.2.1 hprepX.2.2.1
    hprepX.2.2.2.1 hprepX.2.2.2.2
  exact ⟨by simpa only [fourTermBracket] using hraw, hbound⟩

/-- One positive tail carrying the actual derivative, compact absolute
continuity, and a vanishing (not necessarily logarithmically integrable) error. -/
theorem exists_boundary_normalized_tail (M : SourceModelData)
    {u : Fin M.d → ℝ} (hu : u ≠ 0) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M)
    (hSecond : SecondWindowLimit M u) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧
      (∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2) ∧
      Tendsto (i57CaseOneODEError M C u) atTop (𝓝 0) ∧
      (∀ b : ℝ, R ≤ b → AbsolutelyContinuousOnInterval
        (fun r => (M2.displacementMoment M 1 r u).toReal) R b) ∧
      ∀ᵐ x ∂(volume.restrict (Set.Ici R)),
        HasDerivAt (fun r => (M2.displacementMoment M 1 r u).toReal)
          ((M.betaCrit : ℝ) * |deriv M.K x| * fourTermBracket M u x) x ∧
        |deriv (fun r => (M2.displacementMoment M 1 r u).toReal) x - sourceLeading M u x| ≤
          i57CaseOneODEError M C u x * sourceLeading M u x := by
  obtain ⟨C, hC, hCle⟩ := M.exists_directional_sq_le_srcNorm u
  obtain ⟨R, hR, hcompact⟩ := exists_boundary_normalized_compact_fixed
    M C hC hCle hsub htop hd hH hu
  obtain ⟨A, hAmono, hA⟩ := M.exists_vertex_exhaustion
  obtain ⟨S, hSmono, hS⟩ := M.exists_edge_exhaustion
  have hwindow (a b : ℝ) (ha : R ≤ a) (hab : a ≤ b) :
      AbsolutelyContinuousOnInterval
        (fun r => (M2.displacementMoment M 1 r u).toReal) a b ∧
      ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo a b →
        HasDerivAt (fun r => (M2.displacementMoment M 1 r u).toReal)
          ((M.betaCrit : ℝ) * |deriv M.K x| * fourTermBracket M u x) x ∧
        |deriv (fun r => (M2.displacementMoment M 1 r u).toReal) x - sourceLeading M u x| ≤
          i57CaseOneODEError M C u x * sourceLeading M u x := by
    apply hcompact (I := Set.Icc R (b + 1)) (c := b + 1)
    · intro r hr
      exact hr.1
    · intro r hr
      exact le_trans hr.2 (by linarith)
    · rw [Set.uIcc_of_le hab]
      exact Set.Icc_subset_Icc ha (by linarith)
    · exact hAmono
    · exact hA
    · exact hSmono
    · exact hS
    · exact hab
    · linarith
  refine ⟨R, C, hR, hC, hCle,
    i57CaseOneODEError_tendsto_zero_of_secondWindow M C hu hsub htop hd hH hSecond,
    ?_, ?_⟩
  · intro b hb
    exact (hwindow R b le_rfl hb).1
  · rw [ae_restrict_iff' measurableSet_Ici]
    have hall : ∀ n : ℕ, ∀ᵐ x ∂volume, x ∈ Set.Ioo R (R + (n : ℝ)) →
        HasDerivAt (fun r => (M2.displacementMoment M 1 r u).toReal)
          ((M.betaCrit : ℝ) * |deriv M.K x| * fourTermBracket M u x) x ∧
        |deriv (fun r => (M2.displacementMoment M 1 r u).toReal) x - sourceLeading M u x| ≤
          i57CaseOneODEError M C u x * sourceLeading M u x := by
      intro n
      exact (hwindow R (R + (n : ℝ)) le_rfl (by
        have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith)).2
    have hne : ∀ᵐ x : ℝ, x ≠ R := by rw [ae_iff]; simp
    filter_upwards [MeasureTheory.ae_all_iff.mpr hall, hne] with x hx hxR hxI
    have hlt : R < x := lt_of_le_of_ne hxI (Ne.symm hxR)
    obtain ⟨n, hn⟩ := exists_nat_gt (x - R)
    exact hx n ⟨hlt, by linarith⟩

/-- A measurable exact-error interface.  Unlike the Case-1 interface, `δ` is
only proved to converge to zero; this is exactly what the `α < 2` driving lemma
needs, and avoids an unsupported marginal logarithmic-rate claim. -/
theorem exists_boundary_exact_error_interface (M : SourceModelData)
    {u : Fin M.d → ℝ} (hu : u ≠ 0) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M)
    (hSecond : SecondWindowLimit M u) :
    ∃ (R : ℝ) (δ f' : ℝ → ℝ), 0 < R ∧
      Measurable (fun r => (M2.displacementMoment M 1 r u).toReal) ∧
      Measurable δ ∧ Tendsto δ atTop (𝓝 0) ∧ Measurable f' ∧
      (∀ b : ℝ, R ≤ b → AbsolutelyContinuousOnInterval
        (fun r => (M2.displacementMoment M 1 r u).toReal) R b) ∧
      (∀ᵐ x ∂(volume.restrict (Set.Ici R)),
        HasDerivAt (fun r => (M2.displacementMoment M 1 r u).toReal) (f' x) x) ∧
      (∀ r : ℝ, f' r = (1 - δ r) * sourceLeading M u r) ∧
      Tendsto (fun r => f' r / sourceLeading M u r) atTop (𝓝 1) := by
  have hβR : 0 < (M.betaCrit : ℝ) := PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hβ : 0 < M.betaCrit := by exact_mod_cast hβR
  obtain ⟨R, C, hR, hC, hCle, hε, hAC, hgood⟩ :=
    exists_boundary_normalized_tail M hu hsub htop hd hH hSecond
  obtain ⟨_, _, hP⟩ := PropositionI42Source.caseTwo M hsub htop hd hH
  let F : ℝ → ℝ := fun r => (M2.displacementMoment M 1 r u).toReal
  let L : ℝ → ℝ := sourceLeading M u
  let ε : ℝ → ℝ := i57CaseOneODEError M C u
  let δ : ℝ → ℝ := fun r =>
    if |1 - deriv F r / L r| ≤ |ε r| then 1 - deriv F r / L r else 0
  let f' : ℝ → ℝ := fun r => (1 - δ r) * L r
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hFm : Measurable F :=
    I52CaseOne.SourceModelData.measurable_displacementMoment_one_toReal M hβ hsub u
  have hVm : Measurable M.i57FirstVolumeWindowError :=
    M.measurable_i57FirstVolumeWindowError
  have hGm : Measurable (I57Case1Mixed.Orchestration.SourceModelData.mixedSpatialRatio M u) :=
    I57Case1Mixed.Orchestration.SourceModelData.measurable_mixedSpatialRatio M u
  have h1glob : ∀ r : ℝ, M.cutMoment 1 r ≠ ⊤ := M.cutMoment_one_ne_top_of_asymptotic hP
  have hHm : Measurable M.p2H := M.measurable_p2H M.hα h1glob
  have hE0m : Measurable (PivotFlux.cutE0 M) := I420Case3.measurable_cutE0 M
  have hEm : Measurable (kernelError M) :=
    (I513.CoefficientAssembly.SourceModelData.kernelError_isLogErrorFunction M).1.1
  have hRm : Measurable (riemannRatioError M u) :=
    I57CaseOne.SourceModelData.measurable_riemannRatioError M u
  have hE1m : Measurable (firstCoefficientError M) := by
    unfold firstCoefficientError
    exact ((measurable_const.sub hE0m).mul (measurable_const.add hHm)).sub measurable_const
  have hE2m : Measurable (secondCoefficientError M u) := by
    unfold secondCoefficientError
    exact (((measurable_const.add hEm).mul ((measurable_const.add hHm).pow_const 2)).mul
      (measurable_const.add hRm)).sub measurable_const
  have hεm : Measurable ε := by
    dsimp [ε]
    unfold i57CaseOneODEError
    exact ((((hVm.const_mul _).add (hGm.const_mul _)).add (hGm.const_mul _)).add
      hE1m.abs).add hE2m.abs
  have hpow : Measurable (fun r : ℝ => r ^ (M.α + 1)) :=
    (Real.continuous_rpow_const (by linarith [M.hα])).measurable
  have hLm : Measurable L := by
    have hA : Measurable (fun r : ℝ => (2 * M.α / r) *
        (M2.displacementMoment M 1 r u).toReal) :=
      (measurable_const.div measurable_id).mul hFm
    have hB : Measurable (fun r : ℝ =>
        (M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) *
          M2.DirectionalCovariance.sourceBallMoment M.S u) :=
      (measurable_const.mul hpow).mul measurable_const
    exact hA.add hB
  have hqm : Measurable (fun r => 1 - deriv F r / L r) :=
    measurable_const.sub ((measurable_deriv F).div hLm)
  have hset : MeasurableSet {r | |1 - deriv F r / L r| ≤ |ε r|} :=
    measurableSet_le hqm.abs hεm.abs
  have hδm : Measurable δ := by
    dsimp [δ]
    exact Measurable.ite hset hqm measurable_const
  have hδle (r : ℝ) : |δ r| ≤ |ε r| := by
    dsimp [δ]
    split_ifs with h
    · exact h
    · simp
  have hεabs : Tendsto (fun r => |ε r|) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero ε).1 hε
  have hδzero : Tendsto δ atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero δ).2
    exact squeeze_zero' (Eventually.of_forall (fun r => abs_nonneg (δ r)))
      (Eventually.of_forall hδle) hεabs
  have hf'm : Measurable f' := (measurable_const.sub hδm).mul hLm
  have hode (r : ℝ) : f' r = (1 - δ r) * sourceLeading M u r := rfl
  have hLpos {r : ℝ} (hr : 0 < r) : 0 < L r :=
    I57CaseOneODE.SourceModelData.sourceLeading_pos M hβR hr hu
  have hasym : Tendsto (fun r => f' r / L r) atTop (𝓝 1) := by
    have hone : Tendsto (fun r => 1 - δ r) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hδzero
    apply hone.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    dsimp [f']
    field_simp [(hLpos hr).ne']
  refine ⟨R, δ, f', hRpos, hFm, hδm, hδzero, hf'm, hAC, ?_, hode, hasym⟩
  filter_upwards [hgood, ae_restrict_mem measurableSet_Ici] with x hx hxR
  have hxpos : 0 < x := hRpos.trans_le hxR
  have hraw := hx.1
  have hbnd := hx.2
  have hcond : |1 - deriv F x / L x| ≤ |ε x| := by
    have hb : |deriv F x - L x| ≤ |ε x| * L x := by
      apply hbnd.trans
      exact mul_le_mul_of_nonneg_right (le_abs_self (ε x)) (hLpos hxpos).le
    have hid : 1 - deriv F x / L x = -(deriv F x - L x) / L x := by
      field_simp [(hLpos hxpos).ne']
      ring
    rw [hid, abs_div, abs_neg, abs_of_pos (hLpos hxpos)]
    exact (div_le_iff₀ (hLpos hxpos)).2 hb
  have hfx : f' x = deriv F x := by
    dsimp [f', δ]
    rw [ite_eq_left hcond]
    field_simp [(hLpos hxpos).ne']
    ring
  have hder : HasDerivAt F (deriv F x) x := by
    simpa only [F, hraw.deriv] using hraw
  simpa only [hfx] using hder

open Analysis Analysis.Gyration

/-- The `α < 2` directional asymptotic in the marginal-Hydro boundary, from
its sole remaining second-window input. -/
theorem boundary_directional_lt_of_secondWindow (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M)
    {u : Fin M.d → ℝ} (hu : u ≠ 0) (hα2 : M.α < 2)
    (hSecond : SecondWindowLimit M u) :
    Analysis.RegularlyVaryingAtTop
        (fun r => (M2.displacementMoment M 1 r u).toReal) (max (2 * M.α) (2 + M.α)) ∧
      Tendsto (fun r => (M2.displacementMoment M 1 r u).toReal / r ^ (2 + M.α)) atTop
        (𝓝 ((M.α ^ 2 / (M.betaCrit : ℝ)) *
          M2.DirectionalCovariance.sourceBallMoment M.S u / (2 - M.α))) ∧
      Tendsto (fun r => (M2.displacementMoment M 1 r u).toReal /
        (r ^ (2 : ℝ) * (M.cutMoment 1 r).toReal)) atTop
        (𝓝 (M.α / (2 - M.α) * M2.DirectionalCovariance.sourceBallMoment M.S u)) := by
  have hβR : 0 < (M.betaCrit : ℝ) := PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hβ : 0 < M.betaCrit := by exact_mod_cast hβR
  obtain ⟨R, δ, f', hR, hFm, hδm, hδzero, hf'm, hAC, hae, hode, hasym⟩ :=
    exists_boundary_exact_error_interface M hu hsub htop hd hH hSecond
  obtain ⟨Rp, hRp, hpos⟩ :=
    I52CaseOne.exists_displacementMoment_one_pos_tail M hsub htop hu
  let F : ℝ → ℝ := fun r => (M2.displacementMoment M 1 r u).toReal
  let Q : ℝ := M2.DirectionalCovariance.sourceBallMoment M.S u
  let c : ℝ := M.α ^ 2 / (M.betaCrit : ℝ)
  let H : ℝ → ℝ := Gyration.driver M.α c Q
  let r₀ : ℝ := max R Rp
  let F₀ : ℝ → ℝ := fun r => if r₀ ≤ r then F r else F r₀
  have hRr₀ : R ≤ r₀ := le_max_left _ _
  have hRpr₀ : Rp ≤ r₀ := le_max_right _ _
  have hr₀ : 0 < r₀ := lt_of_lt_of_le hR hRr₀
  have hFpos (r : ℝ) (hr : r₀ ≤ r) : 0 < F r := hpos r (hRpr₀.trans hr)
  have hF₀pos : ∀ x : ℝ, 0 < x → 0 < F₀ x := by
    intro x hx
    by_cases hxr : r₀ ≤ x
    · simpa [F₀, hxr] using hFpos x hxr
    · simpa [F₀, hxr] using hFpos r₀ le_rfl
  have hF₀m : Measurable F₀ := by
    dsimp [F₀]
    exact Measurable.ite measurableSet_Ici hFm measurable_const
  have hAC₀ : ∀ b : ℝ, r₀ ≤ b → AbsolutelyContinuousOnInterval F₀ r₀ b := by
    intro b hb
    have hrebase : AbsolutelyContinuousOnInterval F r₀ b := by
      apply (hAC b (hRr₀.trans hb)).mono
      rw [Set.uIcc_of_le (hRr₀.trans hb), Set.uIcc_of_le hb]
      exact Set.Icc_subset_Icc hRr₀ le_rfl
    apply hrebase.congr
    intro x hx
    rw [Set.uIcc_of_le hb] at hx
    simp [F₀, hx.1]
  have hae₀ : ∀ᵐ x ∂(volume.restrict (Set.Ici r₀)), HasDerivAt F₀ (f' x) x := by
    have hbase : ∀ᵐ x ∂(volume.restrict (Set.Ici r₀)), HasDerivAt F (f' x) x :=
      ae_mono (Measure.restrict_mono (fun _ hx => hRr₀.trans hx) le_rfl) hae
    rw [ae_restrict_iff' measurableSet_Ici] at hbase ⊢
    have hne : ∀ᵐ x : ℝ, x ≠ r₀ := by rw [ae_iff]; simp
    filter_upwards [hbase, hne] with x hx hxne hxmem
    have hgt : r₀ < x := lt_of_le_of_ne hxmem (Ne.symm hxne)
    apply (hx hxmem).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hgt] with y hy
    simp [F₀, hy.le]
  have hQ : 0 < Q := M2.DirectionalCovariance.sourceBallMoment_pos M.S (by
    have hd' := M.hd
    omega) hu
  have hc : 0 < c := by
    dsimp [c]
    exact div_pos (sq_pos_of_pos M.hα) hβR
  have hcQ : 0 < c * Q := mul_pos hc hQ
  have hHm : Measurable H := Gyration.measurable_driver (by linarith [M.hα])
  have hHpos : ∀ x : ℝ, 0 < x → 0 < H x := Gyration.driver_pos hcQ
  have hHrv : Analysis.RegularlyVaryingAtTop H (2 + M.α) := Gyration.driver_rv hcQ.ne'
  have hD : Analysis.RVPosData H (2 + M.α) :=
    Analysis.RVPosData.of (by linarith [M.hα]) hHm hHrv
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; exact hHpos x hx)
  have hL (r : ℝ) (hr : 0 < r) : sourceLeading M u r = (2 * M.α * F r + H r) / r := by
    have hdiv : r ^ (2 + M.α) / r = r ^ (M.α + 1) := by
      calc
        r ^ (2 + M.α) / r = r ^ (2 + M.α) / r ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = r ^ ((2 + M.α) - 1) := by rw [Real.rpow_sub hr]
        _ = r ^ (M.α + 1) := by congr 1; ring
    dsimp [H, F, Q, c, Gyration.driver, sourceLeading]
    rw [add_div, show (M.α ^ 2 / (M.betaCrit : ℝ)) *
      M2.DirectionalCovariance.sourceBallMoment M.S u * r ^ (2 + M.α) / r =
      (M.α ^ 2 / (M.betaCrit : ℝ)) * M2.DirectionalCovariance.sourceBallMoment M.S u *
        (r ^ (2 + M.α) / r) by ring, hdiv]
    ring
  have hasym₀ : Tendsto (fun r => f' r / ((2 * M.α * F₀ r + H r) / r)) atTop (𝓝 1) := by
    apply hasym.congr'
    filter_upwards [eventually_ge_atTop r₀, eventually_gt_atTop (0 : ℝ)] with r hr hrpos
    rw [show F₀ r = F r by simp [F₀, hr], ← hL r hrpos]
  have hlim₀ := Analysis.AEDriving.lemma_I_4_21_tendsto_of_ae hD
    (a := 2 * M.α) (by linarith [M.hα]) (by linarith) hHpos hF₀pos hF₀m hf'm hAC₀ hae₀ hasym₀
  have hrv₀ := Analysis.AEDriving.lemma_I_4_21_regularlyVarying_of_ae hD
    (a := 2 * M.α) (by linarith [M.hα]) (by linarith) hHpos hF₀pos hF₀m hf'm hAC₀ hae₀ hasym₀
  have hFlim₀ : Tendsto (fun r => F₀ r / r ^ (2 + M.α)) atTop (𝓝 (c * Q / (2 - M.α))) := by
    have hscaled := hlim₀.const_mul (c * Q / (2 - M.α))
    rw [mul_one] at hscaled
    apply hscaled.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hrpow : 0 < r ^ (2 + M.α) := Real.rpow_pos_of_pos hr _
    have hba : 2 + M.α - 2 * M.α = 2 - M.α := by ring
    rw [hba]
    dsimp [H, Gyration.driver]
    field_simp [hc.ne', hQ.ne', hrpow.ne']
  have hFlim : Tendsto (fun r => F r / r ^ (2 + M.α)) atTop (𝓝 (c * Q / (2 - M.α))) := by
    apply hFlim₀.congr'
    filter_upwards [eventually_ge_atTop r₀] with r hr
    simp [F₀, hr]
  have hFrv : Analysis.RegularlyVaryingAtTop F (2 + M.α) :=
    hrv₀.congr_of_eventuallyEq (by
      filter_upwards [eventually_ge_atTop r₀] with r hr
      simp [F₀, hr])
  have hrv : Analysis.RegularlyVaryingAtTop F (max (2 * M.α) (2 + M.α)) := by
    rw [max_eq_right (by linarith : 2 * M.α ≤ 2 + M.α)]
    exact hFrv
  obtain ⟨_, _, hP⟩ := PropositionI42Source.caseTwo M hsub htop hd hH
  have hG : Tendsto (fun r => (M.cutMoment 1 r).toReal / r ^ M.α) atTop
      (𝓝 (M.α / (M.betaCrit : ℝ))) := by
    have hscaled := hP.const_mul (M.α / (M.betaCrit : ℝ))
    rw [mul_one] at hscaled
    apply hscaled.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hrpow : 0 < r ^ M.α := Real.rpow_pos_of_pos hr _
    simp only [SourceModelData.cutMassReal, SourceModelData.cutMassAt_zero_eq_cutMoment]
    field_simp [M.hα.ne', hβR.ne', hrpow.ne']
  have hnorm := Gyration.tendsto_xi2sq_of_lt hβR hα2 hQ M.hα hFlim hG
  exact ⟨hrv, hFlim, hnorm⟩

/-- The accepted distinct/diagonal decomposition supplies the full second
window once the distinct sum is controlled. -/
theorem secondWindowLimit_of_distinct (M : SourceModelData)
    (u : Fin M.d → ℝ) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M)
    (hDistinct : DistinctSecondWindowLimit M u) : SecondWindowLimit M u := by
  obtain ⟨_, _, hP⟩ := PropositionI42Source.caseTwo M hsub htop hd hH
  obtain ⟨C₀, hC₀, hCle⟩ := M.exists_directional_sq_le_srcNorm u
  exact I57CaseFour.secondWindow_tendsto_zero_of_distinct M u hP hd hC₀ hCle hDistinct

/-- Radial gyration at the hydrodynamic boundary.  Only nonzero directions
need the second-window input; the zero direction is evaluated separately. -/
theorem boundary_xi2sq_of_secondWindows (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) (hα2 : M.α < 2)
    (hSeconds : ∀ {u : Fin M.d → ℝ}, u ≠ 0 → SecondWindowLimit M u) :
    Tendsto (fun r => (M2.xi2sq M r).toReal / r ^ (2 : ℝ)) atTop
        (𝓝 (M.α / (2 - M.α) * M2.DirectionalCovariance.sourceBallRadialMoment M.S)) ∧
      Analysis.RegularlyVaryingAtTop (fun r => (M2.xi2sq M r).toReal) 2 ∧
      Analysis.RegularlyVaryingAtTop (fun r => Real.sqrt (M2.xi2sq M r).toReal) 1 := by
  classical
  have hβR : 0 < (M.betaCrit : ℝ) := PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hF : ∀ u : Fin M.d → ℝ, Tendsto
      (fun r => (M2.displacementMoment M 1 r u).toReal / r ^ (2 + M.α)) atTop
      (𝓝 ((M.α ^ 2 / (M.betaCrit : ℝ)) *
        M2.DirectionalCovariance.sourceBallMoment M.S u / (2 - M.α))) := by
    intro u
    by_cases hu : u = 0
    · subst u
      simp only [I52CaseOne.displacementMoment_one_zero, ENNReal.toReal_zero,
        I52CaseOne.sourceBallMoment_zero, mul_zero, zero_div]
      exact tendsto_const_nhds
    · exact (boundary_directional_lt_of_secondWindow M hsub htop hd hH hu hα2
        (hSeconds hu)).2.1
  obtain ⟨_, _, hP⟩ := PropositionI42Source.caseTwo M hsub htop hd hH
  have hfirst : Tendsto (fun r => (M.cutMoment 1 r).toReal / r ^ M.α) atTop
      (𝓝 (M.α / (M.betaCrit : ℝ))) := by
    have hscaled := hP.const_mul (M.α / (M.betaCrit : ℝ))
    rw [mul_one] at hscaled
    apply hscaled.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hrpow : 0 < r ^ M.α := Real.rpow_pos_of_pos hr _
    simp only [SourceModelData.cutMassReal, SourceModelData.cutMassAt_zero_eq_cutMoment]
    field_simp [M.hα.ne', hβR.ne', hrpow.ne']
  have hxi := M2.DirectionalCovariance.tendsto_xi2sq_of_directional_asymptotic_lt
    M hβR M.hα hα2 hF hfirst
  have hdpos : 0 < M.d := by have hd' := M.hd; omega
  have hA : 0 < M.α / (2 - M.α) * M2.DirectionalCovariance.sourceBallRadialMoment M.S :=
    mul_pos (div_pos M.hα (by linarith))
      (M2.DirectionalCovariance.sourceBallRadialMoment_pos M.S hdpos)
  have hrvxi := Analysis.regularlyVaryingAtTop_of_tendsto_div_rpow hA hxi
  have hpos : ∀ᶠ r : ℝ in atTop, 0 < (M2.xi2sq M r).toReal := by
    have hne := hxi.eventually (eventually_ne_nhds hA.ne')
    filter_upwards [hne] with r hr
    have hz : (M2.xi2sq M r).toReal ≠ 0 := by
      intro hz
      apply hr
      rw [hz, zero_div]
    exact lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz)
  have hsqrt := hrvxi.rpow hpos (a := (2 : ℝ)⁻¹)
  norm_num at hsqrt
  refine ⟨hxi, hrvxi, ?_⟩
  simpa only [Real.sqrt_eq_rpow] using hsqrt

/-- The sharper radial capstone: every remaining hypothesis is an actual
pairwise-distinct four-point window limit, not a packaged gyration conclusion. -/
theorem boundary_xi2sq_of_distinctWindows (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) (hα2 : M.α < 2)
    (hDistinct : ∀ {u : Fin M.d → ℝ}, u ≠ 0 → DistinctSecondWindowLimit M u) :
    Tendsto (fun r => (M2.xi2sq M r).toReal / r ^ (2 : ℝ)) atTop
        (𝓝 (M.α / (2 - M.α) * M2.DirectionalCovariance.sourceBallRadialMoment M.S)) ∧
      Analysis.RegularlyVaryingAtTop (fun r => (M2.xi2sq M r).toReal) 2 ∧
      Analysis.RegularlyVaryingAtTop (fun r => Real.sqrt (M2.xi2sq M r).toReal) 1 := by
  apply boundary_xi2sq_of_secondWindows M hsub htop hd hH hα2
  intro u hu
  exact secondWindowLimit_of_distinct M u hsub htop hd hH (hDistinct hu)

/-- For the radial statement alone, second-window control is needed only in
the coordinate-basis directions. -/
theorem boundary_xi2sq_of_basisSecondWindows (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) (hα2 : M.α < 2)
    (hSeconds : ∀ i : Fin M.d, SecondWindowLimit M (Pi.single i (1 : ℝ))) :
    Tendsto (fun r => (M2.xi2sq M r).toReal / r ^ (2 : ℝ)) atTop
      (𝓝 (M.α / (2 - M.α) * M2.DirectionalCovariance.sourceBallRadialMoment M.S)) := by
  classical
  have hβR : 0 < (M.betaCrit : ℝ) := PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hdpos : 0 < M.d := by have hd' := M.hd; omega
  let c : ℝ := M.α ^ 2 / (M.betaCrit : ℝ)
  have hc : 0 < c := div_pos (sq_pos_of_pos M.hα) hβR
  have hF : ∀ i : Fin M.d, Tendsto
      (fun r => (M2.displacementMoment M 1 r (Pi.single i (1 : ℝ))).toReal /
        r ^ (2 + M.α)) atTop
      (𝓝 ((c / (2 - M.α)) *
        M2.DirectionalCovariance.sourceBallMoment M.S (Pi.single i (1 : ℝ)))) := by
    intro i
    have hu : (Pi.single i (1 : ℝ) : Fin M.d → ℝ) ≠ 0 := by
      intro hzero
      have hi := congrFun hzero i
      simp at hi
    have h := (boundary_directional_lt_of_secondWindow M hsub htop hd hH hu hα2
      (hSeconds i)).2.1
    simpa only [div_mul_eq_mul_div, c] using h
  have hrad₀ := M2.DirectionalCovariance.tendsto_gyrationMoment_div_of_coordinate_moments
    M (W := fun r : ℝ => r ^ (2 + M.α)) (a := c / (2 - M.α))
      (div_pos hc (by linarith)) hF
  have hrad : Tendsto (fun r => (M2.gyrationMoment M r).toReal / r ^ (2 + M.α)) atTop
      (𝓝 (c * M2.DirectionalCovariance.sourceBallRadialMoment M.S / (2 - M.α))) := by
    simpa only [div_mul_eq_mul_div] using hrad₀
  obtain ⟨_, _, hP⟩ := PropositionI42Source.caseTwo M hsub htop hd hH
  have hfirst : Tendsto (fun r => (M.cutMoment 1 r).toReal / r ^ M.α) atTop
      (𝓝 (M.α / (M.betaCrit : ℝ))) := by
    have hscaled := hP.const_mul (M.α / (M.betaCrit : ℝ))
    rw [mul_one] at hscaled
    apply hscaled.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hrpow : 0 < r ^ M.α := Real.rpow_pos_of_pos hr _
    simp only [SourceModelData.cutMassReal, SourceModelData.cutMassAt_zero_eq_cutMoment]
    field_simp [M.hα.ne', hβR.ne', hrpow.ne']
  have hmain := Gyration.tendsto_xi2sq_of_lt hβR hα2
    (M2.DirectionalCovariance.sourceBallRadialMoment_pos M.S hdpos) M.hα hrad hfirst
  have hfun : (fun r => (M2.xi2sq M r).toReal / r ^ (2 : ℝ)) =
      (fun r => (M2.gyrationMoment M r).toReal /
        (r ^ (2 : ℝ) * (M.cutMoment 1 r).toReal)) := by
    funext r
    simp only [M2.xi2sq, ENNReal.toReal_div]
    ring
  rw [hfun]
  exact hmain

/-- Coordinate-basis form of the distinct-window radial capstone. -/
theorem boundary_xi2sq_of_basisDistinctWindows (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) (hα2 : M.α < 2)
    (hDistinct : ∀ i : Fin M.d, DistinctSecondWindowLimit M (Pi.single i (1 : ℝ))) :
    Tendsto (fun r => (M2.xi2sq M r).toReal / r ^ (2 : ℝ)) atTop
      (𝓝 (M.α / (2 - M.α) * M2.DirectionalCovariance.sourceBallRadialMoment M.S)) := by
  apply boundary_xi2sq_of_basisSecondWindows M hsub htop hd hH hα2
  intro i
  exact secondWindowLimit_of_distinct M (Pi.single i (1 : ℝ)) hsub htop hd hH (hDistinct i)

end PercLib.CriticalLRP.I54Boundary
