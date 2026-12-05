module

public import PercLib.CriticalLRP.Analysis.Cutoff.I42.CaseThree.Basic
public import PercLib.CriticalLRP.Analysis.NearCritical.Regularity

/-!
# Global near-critical susceptibility bound and its Case-3 consumers

The local real estimate in `Analysis.NearCritical.Regularity` is extended here
to the globally quantified `SusceptibilityBound` used by the critical-volume
adapter. The differential inequality, smoothness, subcritical sharpness and
critical mean divergence remain explicit inputs.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

namespace PercLib.CriticalLRP.Orchestration.SourceModelData

open PercLib.CriticalLRP Orchestration

variable (M : SourceModelData)

/-- A uniform triangle envelope and the Hutchcroft differential inequality on
one interval `[a, β_c)` imply the global near-critical susceptibility bound.
The additional lower-intensity factor accounts for `0 ≤ β < a` by monotonicity. -/
theorem exists_susceptibilityBound_of_nearCritical_derivative
    (hβc : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤)
    {Δ χ' : ℝ → ℝ} {a D : ℝ}
    (ha : 0 < a) (habc : a < (M.betaCrit : ℝ))
    (hΔ : ∀ x ∈ Ico a (M.betaCrit : ℝ), 1 ≤ Δ x ∧ Δ x ≤ D)
    (hderiv : ∀ x ∈ Ico a (M.betaCrit : ℝ),
      HasDerivAt (fun t : ℝ => (M.lawSusceptibility t.toNNReal).toReal) (χ' x) x)
    (hbound : ∀ x ∈ Ico a (M.betaCrit : ℝ),
      (M.lawSusceptibility x.toNNReal).toReal *
          ((M.lawSusceptibility x.toNNReal).toReal - Δ x) /
          (3 * x ^ 2 * (Δ x) ^ 2) ≤ χ' x)
    (hcont : ContinuousOn χ' (Ico a (M.betaCrit : ℝ))) :
    ∃ K : ℝ, 0 ≤ K ∧ M.SusceptibilityBound K := by
  let bc : ℝ := (M.betaCrit : ℝ)
  let Q : ℝ := D ^ 2 * (3 * bc ^ 2 + bc)
  let K : ℝ := Q + Q * bc / (bc - a)
  have hbc : 0 < bc := by exact_mod_cast hβc
  have hbcma : 0 < bc - a := sub_pos.mpr habc
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hfac : 0 ≤ Q * bc / (bc - a) := div_nonneg (mul_nonneg hQ hbc.le) hbcma.le
  have hK : 0 ≤ K := add_nonneg hQ hfac
  have hQK : Q ≤ K := by dsimp [K]; linarith
  have hlocal : ∀ x ∈ Ico a bc,
      (M.lawSusceptibility x.toNNReal).toReal ≤ Q / (bc - x) := by
    intro x hx
    exact M.susceptibility_bound_of_derivative_lower_bound_at_source hβc hsub htop
      ha habc (by simpa only [bc] using hx) hΔ hderiv hbound hcont
  refine ⟨K, hK, ?_⟩
  intro β hβ
  have hβR : (β : ℝ) < bc := by exact_mod_cast hβ
  have hβfin : M.lawSusceptibility β ≠ ⊤ := hsub β hβ
  have hden : 0 < bc - (β : ℝ) := sub_pos.mpr hβR
  apply (ENNReal.le_ofReal_iff_toReal_le hβfin (div_nonneg hK hden.le)).2
  rcases le_or_gt a (β : ℝ) with haβ | hβa
  · have hloc := hlocal (β : ℝ) ⟨haβ, hβR⟩
    rw [Real.toNNReal_coe] at hloc
    exact hloc.trans (div_le_div_of_nonneg_right hQK hden.le)
  · have haNN : a.toNNReal < M.betaCrit := by
      have hbc' : 0 < (M.betaCrit : ℝ) := by exact_mod_cast hβc
      simpa using (Real.toNNReal_lt_toNNReal_iff hbc').2 habc
    have hafin : M.lawSusceptibility a.toNNReal ≠ ⊤ := hsub a.toNNReal haNN
    have hmono : M.lawSusceptibility β ≤ M.lawSusceptibility a.toNNReal := by
      change M.uncutMean β ≤ M.uncutMean a.toNNReal
      apply M.uncutMean_mono
      simpa only [Real.toNNReal_coe] using Real.toNNReal_mono hβa.le
    have hreal := (ENNReal.toReal_mono hafin hmono).trans (hlocal a ⟨le_rfl, habc⟩)
    refine hreal.trans ?_
    apply (div_le_div_iff₀ hbcma hden).2
    have hKid : K * (bc - a) = Q * (bc - a) + Q * bc := by
      dsimp [K]
      field_simp
    rw [hKid]
    nlinarith [mul_nonneg hQ (show 0 ≤ bc - a + (β : ℝ) by positivity)]

/-- The same near-critical inputs prove the uncut critical `n⁻¹ᐟ²` tail
through the verified two-intensity comparison. No additional tail premise remains. -/
theorem exists_criticalVolumeTail_of_nearCritical_derivative
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    {Δ χ' : ℝ → ℝ} {a D : ℝ}
    (ha : 0 < a) (habc : a < (M.betaCrit : ℝ))
    (hΔ : ∀ x ∈ Ico a (M.betaCrit : ℝ), 1 ≤ Δ x ∧ Δ x ≤ D)
    (hderiv : ∀ x ∈ Ico a (M.betaCrit : ℝ),
      HasDerivAt (fun t : ℝ => (M.lawSusceptibility t.toNNReal).toReal) (χ' x) x)
    (hbound : ∀ x ∈ Ico a (M.betaCrit : ℝ),
      (M.lawSusceptibility x.toNNReal).toReal *
          ((M.lawSusceptibility x.toNNReal).toReal - Δ x) /
          (3 * x ^ 2 * (Δ x) ^ 2) ≤ χ' x)
    (hcont : ContinuousOn χ' (Ico a (M.betaCrit : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ M.CriticalVolumeTail C := by
  have hβcR : 0 < (M.betaCrit : ℝ) :=
    PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hβc : 0 < M.betaCrit := by exact_mod_cast hβcR
  obtain ⟨K, hK, hSus⟩ := M.exists_susceptibilityBound_of_nearCritical_derivative
    hβc hsub htop ha habc hΔ hderiv hbound hcont
  exact M.exists_criticalVolumeTail_at_source hK hβcR hSus

/-- The triangle-condition branch of I.4.20, all orders, from sharpness,
critical-mean divergence and the explicit near-critical differential input.
This matches the source's third alternative, with its cited vanishing-tail
consequence retained explicitly by the current arbitrary-source interface. -/
theorem case3_moment_asymptotic_all_of_triangleTail_of_nearCritical_derivative
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hTri : TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤)
    (hTail : Tendsto (fun r : ℝ => (M.nablaTail r).toReal) atTop (𝓝 0))
    {Δ χ' : ℝ → ℝ} {a D : ℝ}
    (ha : 0 < a) (habc : a < (M.betaCrit : ℝ))
    (hΔ : ∀ x ∈ Ico a (M.betaCrit : ℝ), 1 ≤ Δ x ∧ Δ x ≤ D)
    (hderiv : ∀ x ∈ Ico a (M.betaCrit : ℝ),
      HasDerivAt (fun t : ℝ => (M.lawSusceptibility t.toNNReal).toReal) (χ' x) x)
    (hbound : ∀ x ∈ Ico a (M.betaCrit : ℝ),
      (M.lawSusceptibility x.toNNReal).toReal *
          ((M.lawSusceptibility x.toNNReal).toReal - Δ x) /
          (3 * x ^ 2 * (Δ x) ^ 2) ≤ χ' x)
    (hcont : ContinuousOn χ' (Ico a (M.betaCrit : ℝ))) :
    ∀ p : ℕ, 1 ≤ p →
      Tendsto (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r /
        VolumeMoments.HigherMoments.mixedMoment p (fun m r =>
          I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) m r) r)
        atTop (𝓝 1) ∧
      Analysis.RegularlyVaryingAtTop
        (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r)
        ((2 * (p : ℝ) - 1) * M.α) := by
  have hβcR : 0 < (M.betaCrit : ℝ) :=
    PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hβc : 0 < M.betaCrit := by exact_mod_cast hβcR
  obtain ⟨K, hK, hSus⟩ := M.exists_susceptibilityBound_of_nearCritical_derivative
    hβc hsub htop ha habc hΔ hderiv hbound hcont
  exact HigherMomentRusso.case3_moment_asymptotic_all_of_triangleTail_of_susceptibilityBound
    M htop hTri hTail hK hSus

/-- Case 3 of I.4.20, all orders, from large-distance HD(3), sharpness,
critical-mean divergence and the explicit near-critical differential input.
The conclusion is the actual normalized cutoff moment ratio and regular variation;
the unproved probabilistic differential inequality is not replaced by `hSus`. -/
theorem case3_moment_asymptotic_all_of_case3HDLarge_of_nearCritical_derivative
    (hHD3 : M.Case3HDLarge)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    {Δ χ' : ℝ → ℝ} {a D : ℝ}
    (ha : 0 < a) (habc : a < (M.betaCrit : ℝ))
    (hΔ : ∀ x ∈ Ico a (M.betaCrit : ℝ), 1 ≤ Δ x ∧ Δ x ≤ D)
    (hderiv : ∀ x ∈ Ico a (M.betaCrit : ℝ),
      HasDerivAt (fun t : ℝ => (M.lawSusceptibility t.toNNReal).toReal) (χ' x) x)
    (hbound : ∀ x ∈ Ico a (M.betaCrit : ℝ),
      (M.lawSusceptibility x.toNNReal).toReal *
          ((M.lawSusceptibility x.toNNReal).toReal - Δ x) /
          (3 * x ^ 2 * (Δ x) ^ 2) ≤ χ' x)
    (hcont : ContinuousOn χ' (Ico a (M.betaCrit : ℝ))) :
    ∀ p : ℕ, 1 ≤ p →
      Tendsto (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r /
        VolumeMoments.HigherMoments.mixedMoment p (fun m r =>
          I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) m r) r)
        atTop (𝓝 1) ∧
      Analysis.RegularlyVaryingAtTop
        (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r)
        ((2 * (p : ℝ) - 1) * M.α) := by
  have hβcR : 0 < (M.betaCrit : ℝ) :=
    PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hβc : 0 < M.betaCrit := by exact_mod_cast hβcR
  obtain ⟨K, hK, hSus⟩ := M.exists_susceptibilityBound_of_nearCritical_derivative
    hβc hsub htop ha habc hΔ hderiv hbound hcont
  exact HigherMomentRusso.case3_moment_asymptotic_all_of_case3HDLarge_of_susceptibilityBound_of_source
    M hHD3 htop hK hSus

/-- Direct `p = 2` specialization: Proposition I.4.15's regular-variation clause
under the same explicitly retained near-critical inputs. This theorem does not
claim the separate positive power-law limit, which requires the error-log package. -/
theorem case3_secondMoment_regularlyVarying_of_nearCritical_derivative
    (hHD3 : M.Case3HDLarge)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    {Δ χ' : ℝ → ℝ} {a D : ℝ}
    (ha : 0 < a) (habc : a < (M.betaCrit : ℝ))
    (hΔ : ∀ x ∈ Ico a (M.betaCrit : ℝ), 1 ≤ Δ x ∧ Δ x ≤ D)
    (hderiv : ∀ x ∈ Ico a (M.betaCrit : ℝ),
      HasDerivAt (fun t : ℝ => (M.lawSusceptibility t.toNNReal).toReal) (χ' x) x)
    (hbound : ∀ x ∈ Ico a (M.betaCrit : ℝ),
      (M.lawSusceptibility x.toNNReal).toReal *
          ((M.lawSusceptibility x.toNNReal).toReal - Δ x) /
          (3 * x ^ 2 * (Δ x) ^ 2) ≤ χ' x)
    (hcont : ContinuousOn χ' (Ico a (M.betaCrit : ℝ))) :
    Analysis.RegularlyVaryingAtTop (fun r : ℝ => (M.cutMoment 2 r).toReal) (3 * M.α) := by
  have h := M.case3_moment_asymptotic_all_of_case3HDLarge_of_nearCritical_derivative
    hHD3 hsub htop ha habc hΔ hderiv hbound hcont 2 (by norm_num)
  have hrv := h.2
  norm_num at hrv
  simpa only [I420Case3.momOf_cutProb_eq_toReal_cutMoment] using hrv

end PercLib.CriticalLRP.Orchestration.SourceModelData
