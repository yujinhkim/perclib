module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I514Conditional.RegimeAssembly

/-! # Source-normalized capstones for the checked I.5.14 components -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Topology BigOperators ENNReal NNReal

namespace PercLib.CriticalLRP.I514

open PercLib.CriticalLRP
open PercLib.CriticalLRP.Analysis
open PercLib.CriticalLRP.EvenMoment
open PercLib.CriticalLRP.I518
open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.Orchestration.M2

noncomputable section

/-- The positive-order `evenScale` is the source's literal
`(F₁/G)^p G`; its formula is not used at `p = 0`. -/
theorem evenScale_eq_source_scale {F G : ℝ → ℝ} {p : ℕ} (hp : 1 ≤ p)
    {r : ℝ} (hG : G r ≠ 0) :
    evenScale F G p r = (F r / G r) ^ p * G r := by
  have hpow : G r ^ p = G r ^ (p - 1) * G r := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega]
    rw [pow_succ]
  unfold evenScale
  rw [div_pow, hpow]
  field_simp [hG, pow_ne_zero (p - 1) hG]

/-- Every fixed positive-order Gaussian moment, in the source's literal
normalization, including the correct order-zero convention. -/
theorem gaussian_source_normalized_of_components
    {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hGpos : ∀ᶠ r in atTop, 0 < G r)
    (hmain : ∀ p, 1 ≤ p → Tendsto (fun r => F p r /
      (dispCoeff p * evenScale (F 1) G p r)) atTop (𝓝 1))
    (hF0 : F 0 = G) :
    ∀ p, Tendsto (fun r => F p r /
      (dispCoeff p * ((F 1 r / G r) ^ p * G r))) atTop (𝓝 1) := by
  intro p
  cases p with
  | zero =>
      have he : ∀ᶠ r in atTop, F 0 r /
          (dispCoeff 0 * ((F 1 r / G r) ^ 0 * G r)) = 1 := by
        filter_upwards [hGpos] with r hG
        rw [hF0]
        simp [dispCoeff, hG.ne']
      exact tendsto_const_nhds.congr' (by
        filter_upwards [he] with r hr
        exact hr.symm)
  | succ p =>
      apply (hmain (p + 1) (Nat.succ_pos p)).congr'
      filter_upwards [hGpos] with r hG
      rw [evenScale_eq_source_scale (Nat.succ_pos p) hG.ne']

/-- Zero-direction Gaussian asymptotics at every order, directly in the
source's literal scale. -/
theorem zero_direction_gaussian_source_normalized (M : SourceModelData)
    (hGpos : ∀ᶠ r in atTop, 0 < (M.cutMoment 1 r).toReal) :
    ∀ p, Tendsto (fun r => I518.SourceModelData.higherMoment M p r
        (0 : Fin M.d → ℝ) /
      (dispCoeff p * ((I518.SourceModelData.higherMoment M 1 r
        (0 : Fin M.d → ℝ) / (M.cutMoment 1 r).toReal) ^ p *
          (M.cutMoment 1 r).toReal))) atTop (𝓝 (if p = 0 then 1 else 0)) := by
  intro p
  cases p with
  | zero =>
      simpa [dispCoeff] using (zero_order_moment_ratios M (0 : Fin M.d → ℝ) hGpos).2
  | succ p =>
      have he : ∀ᶠ r in atTop, I518.SourceModelData.higherMoment M (p + 1) r
          (0 : Fin M.d → ℝ) /
        (dispCoeff (p + 1) * ((I518.SourceModelData.higherMoment M 1 r
          (0 : Fin M.d → ℝ) / (M.cutMoment 1 r).toReal) ^ (p + 1) *
            (M.cutMoment 1 r).toReal)) = 0 := by
        filter_upwards [] with r
        rw [higherMoment_direction_zero M (Nat.succ_pos p), zero_div]
      simpa using tendsto_const_nhds.congr' (by
        filter_upwards [he] with r hr
        exact hr.symm)

/-- Gaussian source-normalized capstone for a fixed nonzero direction. -/
theorem gaussian_source_normalized_of_HDplus (M : SourceModelData)
    (hreg : HDplus M) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) {u : Fin M.d → ℝ} (hu : u ≠ 0)
    (hα2 : 2 ≤ M.α)
    (hSecond : (M.Case2HD ∨ M.Case3HD) →
      RegularlyVaryingAtTop (fun r => (displacementMoment M 1 r u).toReal) (2 * M.α))
    {r₀ : ℝ} (hr₀ : 1 ≤ r₀)
    (hAC : ∀ p, 1 ≤ p → ∀ R, r₀ ≤ R → AbsolutelyContinuousOnInterval
      (fun s => I518.SourceModelData.higherMoment M p s u) r₀ R)
    {f' : ℕ → ℝ → ℝ} (hf'meas : ∀ p, Measurable (f' p))
    (hODE : ∀ p, 2 ≤ p → ∀ᵐ r ∂(volume.restrict (Ici r₀)),
      HasDerivAt (fun s => I518.SourceModelData.higherMoment M p s u) (f' p r) r)
    (hratio : ∀ p, 2 ≤ p → Tendsto (fun r => f' p r /
      ((2 * M.α * I518.SourceModelData.higherMoment M p r u +
        (M.α / (M.cutMoment 1 r).toReal) *
          (∑ a ∈ Finset.Icc 1 (p - 1), ((2 * p).choose (2 * a) : ℝ) *
            I518.SourceModelData.higherMoment M a r u *
            I518.SourceModelData.higherMoment M (p - a) r u)) / r)) atTop (𝓝 1)) :
    ∀ p, Tendsto (fun r => I518.SourceModelData.higherMoment M p r u /
      (dispCoeff p * ((I518.SourceModelData.higherMoment M 1 r u /
        (M.cutMoment 1 r).toReal) ^ p * (M.cutMoment 1 r).toReal))) atTop (𝓝 1) := by
  have hGpos := (firstMoment_inputs_of_HDplus M hreg hsub htop).2.1
  have hmain := gaussian_moments_of_HDplus M hreg hsub htop hu hα2 hSecond hr₀
    hAC hf'meas hODE hratio
  apply gaussian_source_normalized_of_components hGpos hmain
  funext r
  exact I518.SourceModelData.higherMoment_zero M r u

/-- Stable all-regime moment capstone with compact AC discharged by the
accepted arbitrary-order spatial-moment package. -/
theorem stable_moments_ac_of_HDplus (M : SourceModelData)
    (hreg : HDplus M) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) {u : Fin M.d → ℝ} (hu : u ≠ 0)
    (hα2 : M.α < 2) {f' : ℕ → ℝ → ℝ} (hf'meas : ∀ p, Measurable (f' p))
    {R : ℝ} (hR : 1 ≤ R)
    (hODE : ∀ p, 1 ≤ p → ∀ᵐ r ∂(volume.restrict (Ici R)),
      HasDerivAt (fun s => I518.SourceModelData.higherMoment M p s u) (f' p r) r)
    (hratio : ∀ p, 1 ≤ p → Tendsto (fun r => f' p r /
      I518.SourceModelData.higherODERhs M p r u) atTop (𝓝 1)) :
    ∀ p, Tendsto (fun r => I518.SourceModelData.higherMoment M p r u /
      stableScale (stableCoeff M.α (I518.SourceModelData.sourceBallPow M u))
        (fun s => (M.cutMoment 1 s).toReal) p r) atTop (𝓝 1) := by
  obtain ⟨T, hT, hAC⟩ := exists_higherMoment_ac_tail M htop hsub
  let r₀ := max R T
  have hr₀ : 1 ≤ r₀ := hR.trans (le_max_left _ _)
  have hAC' : ∀ p, ∀ b, r₀ ≤ b → AbsolutelyContinuousOnInterval
      (fun s => I518.SourceModelData.higherMoment M p s u) r₀ b := by
    intro p b hb
    exact (hAC u p b ((le_max_right R T).trans hb)).mono (by
      intro x hx
      rw [uIcc_of_le hb] at hx
      rw [uIcc_of_le ((le_max_right R T).trans hb)]
      exact Icc_subset_Icc (le_max_right R T) le_rfl hx)
  have hODE' : ∀ p, 1 ≤ p → ∀ᵐ r ∂(volume.restrict (Ici r₀)),
      HasDerivAt (fun s => I518.SourceModelData.higherMoment M p s u) (f' p r) r := by
    intro p hp
    exact ae_tail_mono (le_max_left R T) (hODE p hp)
  exact stable_moments_of_HDplus M hreg hsub htop hu hα2 hr₀ hAC' hf'meas hODE' hratio

/-- The stable moment conclusion in the proposition's existential form:
positive coefficients and `Fₚ ∼ Aₚ r^(2p) E|K|` at every order. -/
theorem stable_moment_package_ac_of_HDplus (M : SourceModelData)
    (hreg : HDplus M) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) {u : Fin M.d → ℝ} (hu : u ≠ 0)
    (hα2 : M.α < 2) {f' : ℕ → ℝ → ℝ} (hf'meas : ∀ p, Measurable (f' p))
    {R : ℝ} (hR : 1 ≤ R)
    (hODE : ∀ p, 1 ≤ p → ∀ᵐ r ∂(volume.restrict (Ici R)),
      HasDerivAt (fun s => I518.SourceModelData.higherMoment M p s u) (f' p r) r)
    (hratio : ∀ p, 1 ≤ p → Tendsto (fun r => f' p r /
      I518.SourceModelData.higherODERhs M p r u) atTop (𝓝 1)) :
    ∃ A : ℕ → ℝ, (∀ p, 0 < A p) ∧ ∀ p,
      Tendsto (fun r => I518.SourceModelData.higherMoment M p r u /
        (A p * r ^ (2 * p) * (M.cutMoment 1 r).toReal)) atTop (𝓝 1) := by
  let A := stableCoeff M.α (I518.SourceModelData.sourceBallPow M u)
  have hA : ∀ p, 0 < A p :=
    stableCoeff_pos M.hα hα2 (fun c => I518.SourceModelData.sourceBallPow_pos M hu c)
  refine ⟨A, hA, ?_⟩
  have hmain := stable_moments_ac_of_HDplus M hreg hsub htop hu hα2 hf'meas hR hODE hratio
  intro p
  simpa only [stableScale, A] using hmain p

/-- Gaussian all-regime moment capstone with compact AC discharged. -/
theorem gaussian_source_normalized_ac_of_HDplus (M : SourceModelData)
    (hreg : HDplus M) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) {u : Fin M.d → ℝ} (hu : u ≠ 0)
    (hα2 : 2 ≤ M.α)
    (hSecond : (M.Case2HD ∨ M.Case3HD) →
      RegularlyVaryingAtTop (fun r => (displacementMoment M 1 r u).toReal) (2 * M.α))
    {f' : ℕ → ℝ → ℝ} (hf'meas : ∀ p, Measurable (f' p))
    {R : ℝ} (hR : 1 ≤ R)
    (hODE : ∀ p, 2 ≤ p → ∀ᵐ r ∂(volume.restrict (Ici R)),
      HasDerivAt (fun s => I518.SourceModelData.higherMoment M p s u) (f' p r) r)
    (hratio : ∀ p, 2 ≤ p → Tendsto (fun r => f' p r /
      ((2 * M.α * I518.SourceModelData.higherMoment M p r u +
        (M.α / (M.cutMoment 1 r).toReal) *
          (∑ a ∈ Finset.Icc 1 (p - 1), ((2 * p).choose (2 * a) : ℝ) *
            I518.SourceModelData.higherMoment M a r u *
            I518.SourceModelData.higherMoment M (p - a) r u)) / r)) atTop (𝓝 1)) :
    ∀ p, Tendsto (fun r => I518.SourceModelData.higherMoment M p r u /
      (dispCoeff p * ((I518.SourceModelData.higherMoment M 1 r u /
        (M.cutMoment 1 r).toReal) ^ p * (M.cutMoment 1 r).toReal))) atTop (𝓝 1) := by
  obtain ⟨T, hT, hAC⟩ := exists_higherMoment_ac_tail M htop hsub
  let r₀ := max R T
  have hr₀ : 1 ≤ r₀ := hR.trans (le_max_left _ _)
  have hAC' : ∀ p, 1 ≤ p → ∀ b, r₀ ≤ b → AbsolutelyContinuousOnInterval
      (fun s => I518.SourceModelData.higherMoment M p s u) r₀ b := by
    intro p _ b hb
    exact (hAC u p b ((le_max_right R T).trans hb)).mono (by
      intro x hx
      rw [uIcc_of_le hb] at hx
      rw [uIcc_of_le ((le_max_right R T).trans hb)]
      exact Icc_subset_Icc (le_max_right R T) le_rfl hx)
  have hODE' : ∀ p, 2 ≤ p → ∀ᵐ r ∂(volume.restrict (Ici r₀)),
      HasDerivAt (fun s => I518.SourceModelData.higherMoment M p s u) (f' p r) r := by
    intro p hp
    exact ae_tail_mono (le_max_left R T) (hODE p hp)
  exact gaussian_source_normalized_of_HDplus M hreg hsub htop hu hα2 hSecond hr₀
    hAC' hf'meas hODE' hratio

/-- Zero direction in every HD+ regime, with first-moment positivity derived. -/
theorem zero_direction_gaussian_source_normalized_of_HDplus (M : SourceModelData)
    (hreg : HDplus M) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) :
    ∀ p, Tendsto (fun r => I518.SourceModelData.higherMoment M p r
        (0 : Fin M.d → ℝ) /
      (dispCoeff p * ((I518.SourceModelData.higherMoment M 1 r
        (0 : Fin M.d → ℝ) / (M.cutMoment 1 r).toReal) ^ p *
          (M.cutMoment 1 r).toReal))) atTop (𝓝 (if p = 0 then 1 else 0)) :=
  zero_direction_gaussian_source_normalized M (firstMoment_inputs_of_HDplus M hreg hsub htop).2.1

/-- The unit-volume normalization is exactly the source recursion's `B₀ = 1`. -/
theorem sourceBallPow_zero (M : SourceModelData) (u : Fin M.d → ℝ) :
    I518.SourceModelData.sourceBallPow M u 0 = 1 := by
  unfold I518.SourceModelData.sourceBallPow
  simp [M2.DirectionalCovariance.sourceUnitBall, Measure.real, M.S.unitBall_volume]

end
end PercLib.CriticalLRP.I514

#print axioms PercLib.CriticalLRP.I514.evenScale_eq_source_scale
#print axioms PercLib.CriticalLRP.I514.gaussian_source_normalized_of_components
#print axioms PercLib.CriticalLRP.I514.zero_direction_gaussian_source_normalized
#print axioms PercLib.CriticalLRP.I514.gaussian_source_normalized_of_HDplus
#print axioms PercLib.CriticalLRP.I514.stable_moments_ac_of_HDplus
#print axioms PercLib.CriticalLRP.I514.stable_moment_package_ac_of_HDplus
#print axioms PercLib.CriticalLRP.I514.gaussian_source_normalized_ac_of_HDplus
#print axioms PercLib.CriticalLRP.I514.zero_direction_gaussian_source_normalized_of_HDplus
#print axioms PercLib.CriticalLRP.I514.sourceBallPow_zero
