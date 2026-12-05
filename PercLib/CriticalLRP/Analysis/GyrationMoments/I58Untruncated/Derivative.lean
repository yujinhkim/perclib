module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58Untruncated.Convergence

/-!
# Untruncated almost-everywhere Russo derivative from integrated monotone fluxes
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

open MeasureTheory Measure Filter Finset
open scoped ENNReal NNReal Topology

@[expose] public section

namespace PercLib.CriticalLRP

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Countable V]

/-- Nonnegative truncated spatial moments with nonnegative edge weights have nonnegative
infinite-volume Russo flux. -/
theorem infFluxOf_sMomentTrunc_nonneg {q : V → ℝ} (hq : ∀ x, 0 ≤ q x) (o : V)
    (π : ℝ → Sym2 V → unitInterval) (c : ℝ → Sym2 V → ℝ) (hr : ℝ)
    (hc : ∀ e, 0 ≤ c hr e) (A : Finset V) :
    0 ≤ infFluxOf (sMomentTrunc q o A) π c hr := by
  unfold infFluxOf
  exact tsum_nonneg fun e => mul_nonneg (hc e) (pivotalFlux_sMomentTrunc_nonneg hq o A _ e)

/-- Truncated infinite-volume Russo fluxes increase with the vertex set when all their terms are
summable and the edge weights are nonnegative. -/
theorem infFluxOf_sMomentTrunc_mono {q : V → ℝ} (hq : ∀ x, 0 ≤ q x) (o : V)
    (π : ℝ → Sym2 V → unitInterval) (c : ℝ → Sym2 V → ℝ) (hr : ℝ)
    (hc : ∀ e, 0 ≤ c hr e) {A B : Finset V} (hAB : A ⊆ B)
    (hsumA : Summable fun e => c hr e * pivotalFlux (edgeMeasure (π hr)) (sMomentTrunc q o A) e)
    (hsumB : Summable fun e => c hr e * pivotalFlux (edgeMeasure (π hr)) (sMomentTrunc q o B) e) :
    infFluxOf (sMomentTrunc q o A) π c hr ≤ infFluxOf (sMomentTrunc q o B) π c hr := by
  unfold infFluxOf
  exact Summable.tsum_le_tsum (fun e => mul_le_mul_of_nonneg_left
    (pivotalFlux_sMomentTrunc_mono hq o hAB (edgeMeasure (π hr)) e) (hc e)) hsumA hsumB

/-- **Tonelli/FTC handoff to the genuine untruncated spatial moment.**

Suppose the finite vertex truncations have integrated Russo identities, their fluxes are
nonnegative and increasing in the vertex truncation, and a dominating law has finite full spatial
moment.  Then the limiting real moment has a derivative almost everywhere, equal to the real part
of the canonical extended-nonnegative supremum of truncated fluxes.
-/
theorem ae_hasDerivAt_toReal_spatialMomentENN_of_monotone_flux {A : ℕ → Finset V}
    (hAmono : Monotone A) (hA : ∀ x : V, ∃ n, x ∈ A n) {q : V → ℝ} (hq : ∀ x, 0 ≤ q x)
    (o : V) (π : ℝ → Sym2 V → unitInterval) (c : ℝ → Sym2 V → ℝ) {a b : ℝ} (hab : a ≤ b)
    (κ : Sym2 V → unitInterval) (hpq : ∀ r ∈ Set.Icc a b, ∀ e, π r e ≤ κ e)
    (hfin : (∫⁻ ω, spatialMomentENN q o ω ∂(edgeMeasure κ)) ≠ ⊤)
    (hint : ∀ n, IntervalIntegrable
      (fun r => infFluxOf (sMomentTrunc q o (A n)) π c r) volume a b)
    (hId : ∀ x ∈ Set.Icc a b, ∀ n,
      (∫ r in a..x, infFluxOf (sMomentTrunc q o (A n)) π c r)
        = (∫ ω, sMomentTrunc q o (A n) ω ∂(edgeMeasure (π x)))
          - (∫ ω, sMomentTrunc q o (A n) ω ∂(edgeMeasure (π a))))
    (hnn : ∀ n, ∀ r ∈ Set.Icc a b, 0 ≤ infFluxOf (sMomentTrunc q o (A n)) π c r)
    (hmono : ∀ r ∈ Set.Icc a b, Monotone fun n => infFluxOf (sMomentTrunc q o (A n)) π c r) :
    IntervalIntegrable (fun r => (spatialFluxLimitENN A q o π c r).toReal) volume a b ∧
      ((∫ r in a..b, (spatialFluxLimitENN A q o π c r).toReal)
        = (∫⁻ ω, spatialMomentENN q o ω ∂(edgeMeasure (π b))).toReal
          - (∫⁻ ω, spatialMomentENN q o ω ∂(edgeMeasure (π a))).toReal) ∧
      ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo a b →
        HasDerivAt (fun r => (∫⁻ ω, spatialMomentENN q o ω ∂(edgeMeasure (π r))).toReal)
          (spatialFluxLimitENN A q o π c x).toReal x := by
  let Φ : ℕ → ℝ → ℝ := fun n r => infFluxOf (sMomentTrunc q o (A n)) π c r
  let F : ℝ → ℝ := fun r => (∫⁻ ω, spatialMomentENN q o ω ∂(edgeMeasure (π r))).toReal
  let G : ℝ → ℝ := fun r => (⨆ n, ENNReal.ofReal (Φ n r)).toReal
  change IntervalIntegrable G volume a b ∧ ((∫ r in a..b, G r) = F b - F a) ∧
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo a b → HasDerivAt F (G x) x
  change ∀ n, IntervalIntegrable (Φ n) volume a b at hint
  change ∀ x ∈ Set.Icc a b, ∀ n, (∫ r in a..x, Φ n r)
    = (∫ ω, sMomentTrunc q o (A n) ω ∂(edgeMeasure (π x)))
      - (∫ ω, sMomentTrunc q o (A n) ω ∂(edgeMeasure (π a))) at hId
  change ∀ n, ∀ r ∈ Set.Icc a b, 0 ≤ Φ n r at hnn
  change ∀ r ∈ Set.Icc a b, Monotone fun n => Φ n r at hmono
  have hfa_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hfinr : ∀ r ∈ Set.Icc a b,
      (∫⁻ ω, spatialMomentENN q o ω ∂(edgeMeasure (π r))) ≠ ⊤ :=
    fun r hr => ne_top_of_le_ne_top hfin (lintegral_spatialMomentENN_mono_of_le (hpq r hr) q o)
  have hFa := tendsto_integral_sMomentTrunc_to_spatialMoment hAmono hA hq o (edgeMeasure (π a))
    (hfinr a hfa_mem)
  have hmain : ∀ x ∈ Set.Icc a b,
      (∫⁻ r in Set.Ioc a x, (⨆ n, ENNReal.ofReal (Φ n r))) = ENNReal.ofReal (F x - F a) := by
    intro x hx
    have hax : a ≤ x := hx.1
    have hxU : x ∈ Set.uIcc a b := Set.Icc_subset_uIcc hx
    have hsub : Set.uIcc a x ⊆ Set.uIcc a b := Set.uIcc_subset_uIcc_left hxU
    have hintx : ∀ n, IntervalIntegrable (Φ n) volume a x := fun n => (hint n).mono_set hsub
    have hmem : ∀ r ∈ Set.Ioc a x, r ∈ Set.Icc a b := by
      intro r hr
      exact ⟨hr.1.le, hr.2.trans hx.2⟩
    have hFx := tendsto_integral_sMomentTrunc_to_spatialMoment hAmono hA hq o (edgeMeasure (π x))
      (hfinr x hx)
    have hconv : Tendsto (fun n => ∫ r in a..x, Φ n r) atTop (𝓝 (F x - F a)) := by
      have hc := hFx.sub hFa
      simpa only [hId x hx] using hc
    exact Orchestration.lintegral_iSup_ofReal_eq_ofReal_of_tendsto_intervalIntegral hax hintx
      (fun n r hr => hnn n r (hmem r hr))
      (fun r hr => (hmono r (hmem r hr))) hconv
  have hmeasN : ∀ n, AEMeasurable (fun r => ENNReal.ofReal (Φ n r))
      (volume.restrict (Set.Ioc a b)) := fun n =>
    ((hint n).1.aestronglyMeasurable.aemeasurable).ennreal_ofReal
  have hmeas : AEMeasurable (fun r => ⨆ n, ENNReal.ofReal (Φ n r))
      (volume.restrict (Set.Ioc a b)) := AEMeasurable.iSup hmeasN
  have hmainb := hmain b ⟨hab, le_rfl⟩
  have hfinb : (∫⁻ r in Set.Ioc a b, (⨆ n, ENNReal.ofReal (Φ n r))) ≠ ⊤ := by
    rw [hmainb]
    exact ENNReal.ofReal_ne_top
  have hGIntOn : IntegrableOn G (Set.Ioc a b) volume :=
    integrable_toReal_of_lintegral_ne_top hmeas hfinb
  have hGInt : IntervalIntegrable G volume a b := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le hab]
    exact hGIntOn
  have hrep : ∀ x ∈ Set.uIcc a b, F x = F a + ∫ r in a..x, G r := by
    intro x hxU
    have hx : x ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using hxU
    have hxeq : x ∈ Set.uIcc a b := Set.Icc_subset_uIcc hx
    have hax : a ≤ x := hx.1
    have hsub : Set.uIcc a x ⊆ Set.uIcc a b := Set.uIcc_subset_uIcc_left hxeq
    have hintx : ∀ n, IntervalIntegrable (Φ n) volume a x := fun n => (hint n).mono_set hsub
    have hmeasNx : ∀ n, AEMeasurable (fun r => ENNReal.ofReal (Φ n r))
        (volume.restrict (Set.Ioc a x)) := fun n =>
      ((hintx n).1.aestronglyMeasurable.aemeasurable).ennreal_ofReal
    have hmeasx : AEMeasurable (fun r => ⨆ n, ENNReal.ofReal (Φ n r))
        (volume.restrict (Set.Ioc a x)) := AEMeasurable.iSup hmeasNx
    have hmainx := hmain x hx
    have hfinx : (∫⁻ r in Set.Ioc a x, (⨆ n, ENNReal.ofReal (Φ n r))) ≠ ⊤ := by
      rw [hmainx]
      exact ENNReal.ofReal_ne_top
    have hreal := integral_toReal hmeasx (ae_lt_top' hmeasx hfinx)
    have hFx := tendsto_integral_sMomentTrunc_to_spatialMoment hAmono hA hq o (edgeMeasure (π x))
      (hfinr x hx)
    have hnonneg : 0 ≤ F x - F a := by
      apply ge_of_tendsto' (hFx.sub hFa)
      intro n
      rw [← hId x hx n]
      exact intervalIntegral.integral_nonneg hax (fun r hr => hnn n r ⟨hr.1, hr.2.trans hx.2⟩)
    have hinterval : (∫ r in a..x, G r) = F x - F a := by
      rw [intervalIntegral.integral_of_le hax, hreal, hmainx, ENNReal.toReal_ofReal hnonneg]
    linarith [hinterval]
  refine ⟨hGInt, ?_, I58Source.ae_hasDerivAt_of_eq_add_integral hGInt hrep⟩
  have hbrep := hrep b Set.right_mem_uIcc
  linarith

end PercLib.CriticalLRP

end
