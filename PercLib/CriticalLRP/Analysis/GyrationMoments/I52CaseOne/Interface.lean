module
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I52CaseOne.Regularity
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.Russo.AE
public import PercLib.CriticalLRP.Analysis.SecondMomentRV

/-! A measurable exact-error interface from the compact-tail Case-1 capstone. -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public section

noncomputable section

open MeasureTheory Measure Finset Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I52CaseOne

open PercLib.CriticalLRP Orchestration
open I513.CoefficientAssembly
open PercLib.CriticalLRP.I58FluxTransport I58Covariance
open I57CaseOneODE

namespace SourceModelData

variable (M : SourceModelData)

/-- The real second directional moment is measurable: cutoff monotonicity and
actual finiteness give monotonicity of its real shadow. -/
theorem measurable_displacementMoment_one_toReal
    (hβ : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean) (u : Fin M.d → ℝ) :
    Measurable (fun r => (M2.displacementMoment M 1 r u).toReal) := by
  have hfinOne : M2.displacementMoment M 1 1 u ≠ ⊤ :=
    M.displacementMoment_one_ne_top_of_subcritical_first hβ hsub one_pos u
  have hfin (r : ℝ) : M2.displacementMoment M 1 r u ≠ ⊤ := by
    rcases lt_or_ge 0 r with hr | hr
    · exact M.displacementMoment_one_ne_top_of_subcritical_first hβ hsub hr u
    · exact ne_top_of_le_ne_top hfinOne (M2.displacementMoment_mono M 1 u (by linarith))
  apply Monotone.measurable
  intro r s hrs
  exact ENNReal.toReal_mono (hfin s) (M2.displacementMoment_mono M 1 u hrs)

/-- The Case-1 capstone gives an everywhere-defined measurable displayed
derivative `f' = (1-δ)L`.  Almost everywhere it is the genuine derivative, the
same error controls its ratio to `L`, and `δ` is itself a logarithmic error. -/
theorem exists_caseOne_exact_error_interface
    (h3α : 3 * M.α < (M.d : ℝ)) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) {u : Fin M.d → ℝ} (hu : u ≠ 0) :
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
  obtain ⟨R, C, hR, hC, hε, hAC, hgood⟩ :=
    PercLib.CriticalLRP.I52CaseOne.SourceModelData.exists_caseOne_normalized_tail
      M h3α hsub htop hu
  let F : ℝ → ℝ := fun r => (M2.displacementMoment M 1 r u).toReal
  let L : ℝ → ℝ := sourceLeading M u
  let ε : ℝ → ℝ := i57CaseOneODEError M C u
  let δ : ℝ → ℝ := fun r =>
    if |1 - deriv F r / L r| ≤ |ε r| then 1 - deriv F r / L r else 0
  let f' : ℝ → ℝ := fun r => (1 - δ r) * L r
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hFm : Measurable F :=
    PercLib.CriticalLRP.I52CaseOne.SourceModelData.measurable_displacementMoment_one_toReal
      M hβ hsub u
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
    ⟨hε.1.abs, (tendsto_zero_iff_abs_tendsto_zero ε).1 hε.2⟩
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

end SourceModelData
end PercLib.CriticalLRP.I52CaseOne
