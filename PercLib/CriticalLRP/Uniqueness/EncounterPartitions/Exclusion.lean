module

public import PercLib.CriticalLRP.Uniqueness.EncounterPartitions.Basic
public import PercLib.CriticalLRP.Uniqueness.BoundaryEscape.Box.Basic

/-!
Migration source: `.ultramath/smx743hoa/m2/Exclusion.lean` (accepted source-model scope).
Integration base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480.
-/

/-! # Vanishing trifurcation intensity and exclusion of the top alternative -/

open MeasureTheory Set Filter PercLib.Probability
open scoped ENNReal NNReal Topology

set_option autoImplicit false

@[expose] public section

namespace PercLib.CriticalLRP.Orchestration.SourceModelData

open PercLib.CriticalLRP
open PercLib.CriticalLRP.Uniqueness
open PercLib.Percolation.Bond

/-- Integrate the simultaneous pointwise ordered-pair bound. -/
theorem lintegral_trifurcationCount_le_boundary (M : SourceModelData)
    (Λ : Finset M.V) :
    (∫⁻ ω, (trifurcationCount Λ ω : ℝ≥0∞) ∂M.criticalLaw) ≤
      ∫⁻ ω, ({z : M.V × M.V | z.1 ∈ Λ ∧ z.2 ∉ Λ ∧
        (openGraph ω).Adj z.1 z.2}.encard : ℝ≥0∞) ∂M.criticalLaw := by
  exact lintegral_mono (fun ω =>
    BKCompatible.trifurcationCount_le_ennreal_ordered_pairs (ω := ω) Λ)

/-- The finite boundary expectation permits `toReal` monotonicity. -/
theorem toReal_card_mul_measure_trifurcation_le (M : SourceModelData)
    (Λ : Finset M.V) (x₀ : M.V) :
    (((Λ.card : ℝ≥0∞) *
      M.criticalLaw {ω : Config M.V | HasInfiniteTrifurcation ω x₀}).toReal) ≤
      (∫⁻ ω, ({z : M.V × M.V | z.1 ∈ Λ ∧ z.2 ∉ Λ ∧
        (openGraph ω).Adj z.1 z.2}.encard : ℝ≥0∞) ∂M.criticalLaw).toReal := by
  have hle := M.lintegral_trifurcationCount_le_boundary Λ
  rw [M.lintegral_trifurcationCount_eq_card_mul Λ x₀] at hle
  apply ENNReal.toReal_mono _ hle
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (Orchestration.lintegral_boundary_le_ofReal_displacementEscapeMass M Λ)

/-- **Vanishing fixed-centre trifurcation probability.**  This is a genuine
intensity conclusion, not an `ENat` subtraction or a finite-cluster
assumption. -/
theorem measure_hasInfiniteTrifurcation_eq_zero (M : SourceModelData) (x₀ : M.V) :
    M.criticalLaw {ω : Config M.V | HasInfiniteTrifurcation ω x₀} = 0 := by
  have : IsProbabilityMeasure M.criticalLaw :=
    inferInstanceAs (IsProbabilityMeasure
      (longRangeMeasure M.kernel M.kernel_nonneg M.betaCrit))
  let P : ℝ≥0∞ := M.criticalLaw {ω : Config M.V | HasInfiniteTrifurcation ω x₀}
  have hle (n : ℕ) : P.toReal ≤
      (∫⁻ ω, ({z : M.V × M.V | z.1 ∈ FiniteVolume.box M.d n ∧
          z.2 ∉ FiniteVolume.box M.d n ∧
          (openGraph ω).Adj z.1 z.2}.encard : ℝ≥0∞) ∂M.criticalLaw).toReal /
        ((FiniteVolume.box M.d n).card : ℝ) := by
    have hcard : 0 < ((FiniteVolume.box M.d n).card : ℝ) := by
      rw [FiniteVolume.card_box]
      positivity
    apply (le_div_iff₀ hcard).2
    have hreal := M.toReal_card_mul_measure_trifurcation_le
      (FiniteVolume.box M.d n) x₀
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
    change P.toReal * ((FiniteVolume.box M.d n).card : ℝ) ≤ _
    rw [mul_comm]
    exact hreal
  have hzero_le : P.toReal ≤ 0 :=
    ge_of_tendsto' (Orchestration.tendsto_critical_boundary_intensity_box M) hle
  have hzero : P.toReal = 0 := le_antisymm hzero_le ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff P).mp hzero).resolve_right
    (measure_ne_top M.criticalLaw _)

/-- Positive critical intensity is incompatible with the almost-sure
infinitely-many-giants alternative. -/
theorem not_ae_giantCount_eq_top (M : SourceModelData) (hβ : 0 < M.betaCrit) :
    ¬ (∀ᵐ ω ∂M.criticalLaw, giantCount ω = ⊤) := by
  intro htop
  exact (M.pos_hasInfiniteTrifurcation_of_top hβ 0 htop).ne'
    (M.measure_hasInfiniteTrifurcation_eq_zero 0)

/-- The trichotomy upgrades negation of the almost-sure top alternative to
almost-sure exclusion of top multiplicity. -/
theorem ae_giantCount_ne_top (M : SourceModelData) (hβ : 0 < M.betaCrit) :
    ∀ᵐ ω ∂M.criticalLaw, giantCount ω ≠ ⊤ := by
  obtain ⟨c, hc, hc0 | hc1 | hctop⟩ := M.ae_giantCount_trichotomy
  · filter_upwards [hc] with ω hω
    simp [hω, hc0]
  · filter_upwards [hc] with ω hω
    simp [hω, hc1]
  · rw [hctop] at hc
    exact (M.not_ae_giantCount_eq_top hβ hc).elim

/-- Hence the critical law assigns zero probability to two or more infinite
clusters. This does not assert existence of an infinite cluster. -/
theorem ae_giantCount_le_one (M : SourceModelData) (hβ : 0 < M.betaCrit) :
    ∀ᵐ ω ∂M.criticalLaw, giantCount ω ≤ 1 := by
  obtain ⟨c, hc, hc0 | hc1 | hctop⟩ := M.ae_giantCount_trichotomy
  · filter_upwards [hc] with ω hω
    simp [hω, hc0]
  · filter_upwards [hc] with ω hω
    simp [hω, hc1]
  · rw [hctop] at hc
    exact (M.not_ae_giantCount_eq_top hβ hc).elim

end PercLib.CriticalLRP.Orchestration.SourceModelData

end
