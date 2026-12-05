module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57Uniform.HD

/-! # Tail-wide forms of the HD and uniform I.5.7 assemblies -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public section

noncomputable section

open MeasureTheory Measure Finset Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I57Uniform

open PercLib.CriticalLRP Orchestration
open I513.CoefficientAssembly
open PercLib.CriticalLRP.I58FluxTransport I58Covariance
open I57CaseOneODE

/-- One positive tail carrying compact absolute continuity, the genuine
four-term derivative almost everywhere, and the HD logarithmic-error bound. -/
theorem exists_hd_normalized_tail (M : SourceModelData)
    (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    {u : Fin M.d → ℝ} (hu : u ≠ 0) (hLower : DirectionalGyrationLower M u) :
    ∃ R K : ℝ, 1 ≤ R ∧ 0 ≤ K ∧
      Analysis.IsLogErrorFunction (fun r =>
        |firstCoefficientError M r| + |secondCoefficientError M u r| +
          K * (Real.log r) ^ (-2 : ℝ)) ∧
      (∀ b : ℝ, R ≤ b → AbsolutelyContinuousOnInterval
        (fun r => (M2.displacementMoment M 1 r u).toReal) R b) ∧
      ∀ᵐ x ∂(volume.restrict (Set.Ici R)),
        HasDerivAt (fun r => (M2.displacementMoment M 1 r u).toReal)
          ((M.betaCrit : ℝ) * |deriv M.K x| * fourTermBracket M u x) x ∧
        |deriv (fun r => (M2.displacementMoment M 1 r u).toReal) x - sourceLeading M u x| ≤
          (|firstCoefficientError M x| + |secondCoefficientError M u x| +
            K * (Real.log x) ^ (-2 : ℝ)) * sourceLeading M u x := by
  have hβR : 0 < (M.betaCrit : ℝ) := PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hβ : 0 < M.betaCrit := by exact_mod_cast hβR
  obtain ⟨K, hK, hε, hbound⟩ := exists_hd_sourceLeading_log_bound M hreg hsub htop hu hLower
  obtain ⟨N, hN⟩ := eventually_atTop.1 hbound
  obtain ⟨R₀, hR₀1, _hKneg, hreview⟩ :=
    I58FinalReview.Orchestration.SourceModelData.exists_ac_and_ae_normalized_secondDisplacementMoment_i58_of_subcritical_first
      M hβ hsub
  let R := max R₀ N
  have hR1 : 1 ≤ R := hR₀1.trans (le_max_left _ _)
  obtain ⟨A, hAmono, hA⟩ := M.exists_vertex_exhaustion
  obtain ⟨S, hSmono, hS⟩ := M.exists_edge_exhaustion
  have hwindow (a b : ℝ) (ha : R ≤ a) (hab : a ≤ b) :
      AbsolutelyContinuousOnInterval
        (fun r => (M2.displacementMoment M 1 r u).toReal) a b ∧
      ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo a b →
        HasDerivAt (fun r => (M2.displacementMoment M 1 r u).toReal)
          ((M.betaCrit : ℝ) * |deriv M.K x| * fourTermBracket M u x) x ∧
        |deriv (fun r => (M2.displacementMoment M 1 r u).toReal) x - sourceLeading M u x| ≤
          (|firstCoefficientError M x| + |secondCoefficientError M u x| +
            K * (Real.log x) ^ (-2 : ℝ)) * sourceLeading M u x := by
    have hRI₀ : ∀ r ∈ Set.Icc R (b + 1), R₀ ≤ r := by
      intro r hr
      exact (le_max_left R₀ N).trans hr.1
    have hIc : ∀ r ∈ Set.Icc R (b + 1), r ≤ b + 1 := fun _ hr => hr.2
    have hsubI : Set.uIcc a b ⊆ Set.Icc R (b + 1) := by
      rw [Set.uIcc_of_le hab]
      exact Set.Icc_subset_Icc ha (by linarith)
    rcases hreview hRI₀ hIc hsubI A hAmono hA S hSmono hS u hab (by linarith) with
      ⟨hAC, _hInt, _hFTC, C₀, hC₀, hCle₀, hDer⟩
    refine ⟨hAC, ?_⟩
    filter_upwards [hDer] with x hx
    intro hxab
    have hxI : x ∈ Set.Icc R (b + 1) :=
      hsubI (Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hxab))
    have hxN : N ≤ x := (le_max_right R₀ N).trans hxI.1
    have hder : HasDerivAt (fun r => (M2.displacementMoment M 1 r u).toReal)
        ((M.betaCrit : ℝ) * |deriv M.K x| * fourTermBracket M u x) x := by
      simpa only [fourTermBracket] using (hx hxab).2.1
    refine ⟨hder, ?_⟩
    rw [hder.deriv]
    exact hN x hxN
  refine ⟨R, K, hR1, hK, hε, ?_, ?_⟩
  · intro b hb
    exact (hwindow R b le_rfl hb).1
  · rw [ae_restrict_iff' measurableSet_Ici]
    have hall : ∀ n : ℕ, ∀ᵐ x ∂volume, x ∈ Set.Ioo R (R + (n : ℝ)) →
        HasDerivAt (fun r => (M2.displacementMoment M 1 r u).toReal)
          ((M.betaCrit : ℝ) * |deriv M.K x| * fourTermBracket M u x) x ∧
        |deriv (fun r => (M2.displacementMoment M 1 r u).toReal) x - sourceLeading M u x| ≤
          (|firstCoefficientError M x| + |secondCoefficientError M u x| +
            K * (Real.log x) ^ (-2 : ℝ)) * sourceLeading M u x := by
      intro n
      exact (hwindow R (R + (n : ℝ)) le_rfl (by
        have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith)).2
    have hne : ∀ᵐ x : ℝ, x ≠ R := by rw [ae_iff]; simp
    filter_upwards [MeasureTheory.ae_all_iff.mpr hall, hne] with x hx hxR hxI
    have hlt : R < x := lt_of_le_of_ne hxI (Ne.symm hxR)
    obtain ⟨n, hn⟩ := exists_nat_gt (x - R)
    exact hx n ⟨hlt, by linarith⟩

/-- HD(2)/HD(3) supplies the same measurable exact-error interface as Case 1.
The displayed derivative is everywhere defined and measurable; it agrees with
the genuine derivative almost everywhere on one positive tail. -/
theorem exists_hd_exact_error_interface (M : SourceModelData)
    (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    {u : Fin M.d → ℝ} (hu : u ≠ 0) (hLower : DirectionalGyrationLower M u) :
    ∃ (R : ℝ) (δ f' : ℝ → ℝ), 0 < R ∧
      Measurable (fun r => (M2.displacementMoment M 1 r u).toReal) ∧
      Analysis.IsLogErrorFunction δ ∧ Measurable f' ∧
      (∀ b : ℝ, R ≤ b → AbsolutelyContinuousOnInterval
        (fun r => (M2.displacementMoment M 1 r u).toReal) R b) ∧
      (∀ᵐ x ∂(volume.restrict (Set.Ici R)),
        HasDerivAt (fun r => (M2.displacementMoment M 1 r u).toReal) (f' x) x) ∧
      (∀ r : ℝ, f' r = (1 - δ r) * sourceLeading M u r) ∧
      Tendsto (fun r => f' r / sourceLeading M u r) atTop (𝓝 1) := by
  have hβR : 0 < (M.betaCrit : ℝ) := PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hβ : 0 < M.betaCrit := by exact_mod_cast hβR
  obtain ⟨R, K, hR, _hK, hε, hAC, hgood⟩ :=
    exists_hd_normalized_tail M hreg hsub htop hu hLower
  let F : ℝ → ℝ := fun r => (M2.displacementMoment M 1 r u).toReal
  let L : ℝ → ℝ := sourceLeading M u
  let ε : ℝ → ℝ := fun r =>
    |firstCoefficientError M r| + |secondCoefficientError M u r| +
      K * (Real.log r) ^ (-2 : ℝ)
  let δ : ℝ → ℝ := fun r =>
    if |1 - deriv F r / L r| ≤ |ε r| then 1 - deriv F r / L r else 0
  let f' : ℝ → ℝ := fun r => (1 - δ r) * L r
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hFm : Measurable F :=
    I52CaseOne.SourceModelData.measurable_displacementMoment_one_toReal M hβ hsub u
  have hεm : Measurable ε := hε.1.1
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
  have hεabs : Analysis.IsLogErrorFunction (fun r => |ε r|) :=
    isLogErrorFunction_abs hε
  have hδlog : Analysis.LogarithmicallyIntegrable δ :=
    Analysis.LogarithmicallyIntegrable.of_eventually_abs_le hδm hε.1
      (Eventually.of_forall hδle)
  have hδzero : Tendsto δ atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero δ).2
    exact squeeze_zero' (Eventually.of_forall (fun r => abs_nonneg (δ r)))
      (Eventually.of_forall hδle) hεabs.2
  have hδerr : Analysis.IsLogErrorFunction δ := ⟨hδlog, hδzero⟩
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
  refine ⟨R, δ, f', hRpos, hFm, hδerr, hf'm, hAC, ?_, hode, hasym⟩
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

end PercLib.CriticalLRP.I57Uniform
