/-
Integrated from `.ultramath/smx9k2mqq/m7` after coordinator source review
and strict compilation. This is PARTIAL support for I.5.18, not FULL.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58GlobalAC.Basic
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58MomentInputs.Basic
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I518.Defs

/-!
# Arbitrary-order spatial moments for Lemma I.5.18

The cutoff support and a simple-path estimate bound every directional spatial
moment by an ordinary cluster-volume moment. We derive finite arbitrary-order
moments at the actual infinite cutoff law, without replacing them by volume
moments or converting an infinite value to zero.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

open MeasureTheory Measure Filter Finset
open scoped ENNReal NNReal Topology

attribute [local instance] Classical.propDecidable

namespace PercLib.CriticalLRP.I518

open PercLib.CriticalLRP
open PercLib.CriticalLRP.Orchestration

/-- Finite-cluster form of the arbitrary-order range estimate. The exponent
`2*p` is retained exactly; no ordinary volume moment is substituted for the
spatial moment itself. -/
theorem directional_pow_le_clusterVol_toReal (M : SourceModelData)
    (u : Fin M.d → ℝ) (p : ℕ) {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2)
    {ω : Config M.V}
    (hedge : ∀ {x y : M.V}, (openGraph ω).Adj x y → M.S.dist x y ≤ r)
    {x : M.V} (hx : x ∈ cluster ω (0 : M.V)) (hfin : clusterVol ω (0 : M.V) ≠ ⊤) :
    M2.dot (toVec x) u ^ (2 * p) ≤
      (C ^ p * r ^ (2 * p)) * (clusterVol ω (0 : M.V)).toReal ^ (2 * p) := by
  have hsq := M.directional_sq_le_clusterVol_sq_toReal u hr hC hCle hedge hx hfin
  calc
    M2.dot (toVec x) u ^ (2 * p) = (M2.dot (toVec x) u ^ 2) ^ p := by
      rw [pow_mul]
    _ ≤ ((C * r ^ 2) * (clusterVol ω (0 : M.V)).toReal ^ 2) ^ p :=
      pow_le_pow_left₀ (sq_nonneg _) hsq p
    _ = (C ^ p * r ^ (2 * p)) * (clusterVol ω (0 : M.V)).toReal ^ (2 * p) := by
      simp only [mul_pow, ← pow_mul]

/-- The genuine untruncated `2p`-th spatial observation is dominated by the
ordinary `(2p+1)`-st cluster-volume power. The added one makes the constant
strictly positive, including at `p=0`, and the infinite-cluster comparison is
performed entirely in `ℝ≥0∞`. -/
theorem higher_spatialMomentENN_le (M : SourceModelData)
    (u : Fin M.d → ℝ) (p : ℕ) {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2)
    {ω : Config M.V}
    (hedge : ∀ {x y : M.V}, (openGraph ω).Adj x y → M.S.dist x y ≤ r) :
    spatialMomentENN (fun x : M.V => M2.dot (toVec x) u ^ (2 * p)) (0 : M.V) ω ≤
      ENNReal.ofReal (C ^ p * r ^ (2 * p) + 1) * clusterVol ω (0 : M.V) ^ (2 * p + 1) := by
  let D : ℝ := C ^ p * r ^ (2 * p) + 1
  have hD : 0 < D := by
    dsimp [D]
    positivity
  have hD0 : 0 ≤ D := hD.le
  have hterm : ∀ x : M.V,
      (cluster ω (0 : M.V)).indicator
          (fun x => ENNReal.ofReal (M2.dot (toVec x) u ^ (2 * p))) x ≤
        (ENNReal.ofReal D * clusterVol ω (0 : M.V) ^ (2 * p)) *
          (cluster ω (0 : M.V)).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    intro x
    by_cases hx : x ∈ cluster ω (0 : M.V)
    · by_cases htop : clusterVol ω (0 : M.V) = ⊤
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, htop]
        by_cases hp : p = 0
        · subst p
          simp only [Nat.mul_zero, pow_zero, mul_one]
          exact ENNReal.ofReal_le_ofReal (by dsimp [D]; norm_num)
        · have htopD : ENNReal.ofReal D * (⊤ : ℝ≥0∞) ^ (2 * p) = ⊤ := by
            rw [ENNReal.top_pow (by omega : 2 * p ≠ 0)]
            exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr hD).ne'
          rw [htopD]
          simpa only [mul_one] using (le_top : ENNReal.ofReal (M2.dot (toVec x) u ^ (2 * p)) ≤ ⊤)
      · have hreal := directional_pow_le_clusterVol_toReal M u p hr hC hCle hedge hx htop
        have hrealD : M2.dot (toVec x) u ^ (2 * p) ≤
            D * (clusterVol ω (0 : M.V)).toReal ^ (2 * p) := by
          calc
            M2.dot (toVec x) u ^ (2 * p) ≤
                (C ^ p * r ^ (2 * p)) * (clusterVol ω (0 : M.V)).toReal ^ (2 * p) := hreal
            _ ≤ D * (clusterVol ω (0 : M.V)).toReal ^ (2 * p) := by
              apply mul_le_mul_of_nonneg_right _ (pow_nonneg ENNReal.toReal_nonneg _)
              dsimp [D]
              linarith
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        calc
          ENNReal.ofReal (M2.dot (toVec x) u ^ (2 * p)) ≤
              ENNReal.ofReal (D * (clusterVol ω (0 : M.V)).toReal ^ (2 * p)) :=
            ENNReal.ofReal_le_ofReal hrealD
          _ = ENNReal.ofReal D *
              ENNReal.ofReal ((clusterVol ω (0 : M.V)).toReal ^ (2 * p)) :=
            ENNReal.ofReal_mul hD0
          _ = ENNReal.ofReal D * clusterVol ω (0 : M.V) ^ (2 * p) := by
            rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal htop]
          _ = (ENNReal.ofReal D * clusterVol ω (0 : M.V) ^ (2 * p)) * 1 := by ring
    · simp [Set.indicator_of_notMem hx]
  change (∑' x : M.V, (cluster ω (0 : M.V)).indicator
      (fun x => ENNReal.ofReal (M2.dot (toVec x) u ^ (2 * p))) x) ≤ _
  calc
    (∑' x : M.V, (cluster ω (0 : M.V)).indicator
        (fun x => ENNReal.ofReal (M2.dot (toVec x) u ^ (2 * p))) x) ≤
      ∑' x : M.V, (ENNReal.ofReal D * clusterVol ω (0 : M.V) ^ (2 * p)) *
        (cluster ω (0 : M.V)).indicator (fun _ => (1 : ℝ≥0∞)) x :=
      ENNReal.tsum_le_tsum hterm
    _ = (ENNReal.ofReal D * clusterVol ω (0 : M.V) ^ (2 * p)) *
        ∑' x : M.V, (cluster ω (0 : M.V)).indicator (fun _ => (1 : ℝ≥0∞)) x :=
      ENNReal.tsum_mul_left
    _ = ENNReal.ofReal D * clusterVol ω (0 : M.V) ^ (2 * p + 1) := by
      rw [← clusterVol_eq_tsum]
      ring
    _ = ENNReal.ofReal (C ^ p * r ^ (2 * p) + 1) *
        clusterVol ω (0 : M.V) ^ (2 * p + 1) := rfl

/-- Expectation form of the arbitrary-order range bound at the actual infinite
normalized cutoff law. -/
theorem higher_displacementMoment_le (M : SourceModelData)
    (u : Fin M.d → ℝ) (p : ℕ) (r C : ℝ) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2) :
    M2.displacementMoment M p r u ≤
      ENNReal.ofReal (C ^ p * r ^ (2 * p) + 1) * M.cutMoment (2 * p + 1) r := by
  rw [M2.displacementMoment_eq_spatialMomentENN]
  calc
    (∫⁻ ω, spatialMomentENN (fun x : M.V => M2.dot (toVec x) u ^ (2 * p))
        (0 : M.V) ω ∂(M.cutLaw r)) ≤
      ∫⁻ ω, ENNReal.ofReal (C ^ p * r ^ (2 * p) + 1) *
        clusterVol ω (0 : M.V) ^ (2 * p + 1) ∂(M.cutLaw r) := by
      apply lintegral_mono_ae
      filter_upwards [M.ae_open_edge_dist_le r] with ω hω
      exact higher_spatialMomentENN_le M u p hr hC hCle hω
    _ = ENNReal.ofReal (C ^ p * r ^ (2 * p) + 1) *
        ∫⁻ ω, clusterVol ω (0 : M.V) ^ (2 * p + 1) ∂(M.cutLaw r) :=
      lintegral_const_mul _ ((measurable_clusterVol (0 : M.V)).pow_const (2 * p + 1))
    _ = ENNReal.ofReal (C ^ p * r ^ (2 * p) + 1) * M.cutMoment (2 * p + 1) r := rfl

/-- Finiteness of every directional cutoff displacement moment from a finite
ordinary moment of exactly the range-derived order. -/
theorem higher_displacementMoment_ne_top_of_cutMoment (M : SourceModelData)
    (p : ℕ) (r : ℝ) (hr : 0 ≤ r) (u : Fin M.d → ℝ)
    (hvol : M.cutMoment (2 * p + 1) r ≠ ⊤) :
    M2.displacementMoment M p r u ≠ ⊤ := by
  obtain ⟨C, hC, hCle⟩ := M.exists_directional_sq_le_srcNorm u
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol)
    (higher_displacementMoment_le M u p r C hr hC hCle)

/-- A finite first cutoff volume moment gives every directional cutoff
moment, at every order and in every direction. -/
theorem higher_displacementMoment_ne_top_of_one (M : SourceModelData)
    (p : ℕ) (r : ℝ) (hr : 0 ≤ r) (u : Fin M.d → ℝ)
    (h1 : M.cutMoment 1 r ≠ ⊤) :
    M2.displacementMoment M p r u ≠ ⊤ :=
  higher_displacementMoment_ne_top_of_cutMoment M p r hr u
    (cutMoment_ne_top_of_one M r h1 (2 * p + 1))

/-- Source sharpness gives arbitrary-order directional moment finiteness at
every positive cutoff radius. -/
theorem higher_displacementMoment_ne_top_of_subcritical_first (M : SourceModelData)
    (hβ : 0 < M.betaCrit)
    (hsub : ∀ β : ℝ≥0, β < M.betaCrit →
      (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.law β)) ≠ ⊤)
    (p : ℕ) {r : ℝ} (hr : 0 < r) (u : Fin M.d → ℝ) :
    M2.displacementMoment M p r u ≠ ⊤ :=
  higher_displacementMoment_ne_top_of_one M p r hr.le u
    (cutMoment_ne_top_of_subcritical_first M hβ hsub hr 1)


/-- **Arbitrary-order infinite-volume spatial Russo regularity.** For every
`p` and direction, the actual untruncated cutoff displacement moment is compactly
absolutely continuous on positive tail windows, its canonical spatial flux is
interval integrable and satisfies the FTC identity, and the moment has that flux
as its derivative almost everywhere. Cutoff corners are not removed by an
attained-radius differentiability assertion. -/
theorem exists_higherDisplacementMoment_ac_flux_of_subcritical_first
    (M : SourceModelData) (hβ : 0 < M.betaCrit)
    (hsub : ∀ β : ℝ≥0, β < M.betaCrit →
      (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.law β)) ≠ ⊤) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {I : Set ℝ} {a b c : ℝ}, (∀ r ∈ I, R ≤ r) →
      (∀ r ∈ I, r ≤ c) → Set.uIcc a b ⊆ I →
      ∀ (A : ℕ → Finset M.V), Monotone A → (∀ x : M.V, ∃ n, x ∈ A n) →
      ∀ (S : ℕ → Finset (Sym2 M.V)), Monotone S → (∀ e : Sym2 M.V, ∃ n, e ∈ S n) →
      ∀ (p : ℕ) (u : Fin M.d → ℝ), a ≤ b → b < c →
      AbsolutelyContinuousOnInterval (fun r => (M2.displacementMoment M p r u).toReal) a b ∧
      IntervalIntegrable (fun r => (spatialFluxLimitENN A
        (fun z : M.V => M2.dot (toVec z) u ^ (2 * p)) 0 M.cutProb M.cutEdgeDeriv r).toReal)
        volume a b ∧
      ((∫ r in a..b, (spatialFluxLimitENN A
          (fun z : M.V => M2.dot (toVec z) u ^ (2 * p))
          0 M.cutProb M.cutEdgeDeriv r).toReal)
        = (M2.displacementMoment M p b u).toReal
          - (M2.displacementMoment M p a u).toReal) ∧
      ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo a b →
        HasDerivAt (fun r => (M2.displacementMoment M p r u).toReal)
          (spatialFluxLimitENN A (fun z : M.V => M2.dot (toVec z) u ^ (2 * p))
            0 M.cutProb M.cutEdgeDeriv x).toReal x := by
  obtain ⟨R, hR1, hR⟩ := I58GlobalAC.Orchestration.SourceModelData.exists_spatialFluxLimitENN_package_of_rightBound M
  refine ⟨R, hR1, ?_⟩
  intro I a b c hRI hIc hsubI A hAmono hA S hSmono hS p u hab hbc
  have haI : a ∈ I := hsubI Set.left_mem_uIcc
  have hcpos : 0 < c := by linarith [hRI a haI, hIc a haI]
  have htop : M.cutMoment 1 c ≠ ⊤ :=
    cutMoment_ne_top_of_subcritical_first M hβ hsub hcpos 1
  have hfull : (∫⁻ ω, spatialMomentENN
      (fun z : M.V => M2.dot (toVec z) u ^ (2 * p)) 0 ω ∂(M.cutLaw c)) ≠ ⊤ := by
    rw [← M2.displacementMoment_eq_spatialMomentENN]
    exact higher_displacementMoment_ne_top_of_subcritical_first M hβ hsub p hcpos u
  have hmain := hR hRI hIc hsubI A hAmono hA
    (fun z : M.V => M2.dot (toVec z) u ^ (2 * p))
    (fun z => M2.pow_two_mul_nonneg p) S hSmono hS htop hfull hab hbc
  have hprim : ∀ x ∈ Set.uIcc a b, (M2.displacementMoment M p x u).toReal =
      (M2.displacementMoment M p a u).toReal +
        ∫ r in a..x, (spatialFluxLimitENN A
          (fun z : M.V => M2.dot (toVec z) u ^ (2 * p))
          0 M.cutProb M.cutEdgeDeriv r).toReal := by
    intro x hx
    have hxU : x ∈ Set.uIcc a b := hx
    rw [Set.uIcc_of_le hab] at hx
    have hsubx : Set.uIcc a x ⊆ I := (Set.uIcc_subset_uIcc_left hxU).trans hsubI
    have hxmain := hR hRI hIc hsubx A hAmono hA
      (fun z : M.V => M2.dot (toVec z) u ^ (2 * p))
      (fun z => M2.pow_two_mul_nonneg p) S hSmono hS htop hfull hx.1 (hx.2.trans_lt hbc)
    have hid := hxmain.2.1
    change (∫ r in a..x, (spatialFluxLimitENN A
        (fun z : M.V => M2.dot (toVec z) u ^ (2 * p))
        0 M.cutProb M.cutEdgeDeriv r).toReal) =
      (M2.displacementMoment M p x u).toReal
        - (M2.displacementMoment M p a u).toReal at hid
    linarith
  exact ⟨Orchestration.Smwyvlg99M1.absolutelyContinuousOnInterval_of_eq_add_integral
    hmain.1 hprim, hmain⟩

end PercLib.CriticalLRP.I518
