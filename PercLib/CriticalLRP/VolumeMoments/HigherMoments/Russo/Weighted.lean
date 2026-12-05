/- Summability of the coefficient-weighted ghost envelope. -/
module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.Russo.Flux

/-!
# Higher-moment integrated Russo analysis: Weighted.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.HigherMomentRusso

open Orchestration

variable (M : SourceModelData)

attribute [local instance] Classical.propDecidable

/-- The coefficient-weighted mean envelope is dominated by the unexcluded ghost
mean, with the coefficient itself as the only factor. -/
theorem two_deriv_mul_integral_envelope_le (p : ℕ) (r : ℝ) (hr : 0 < r)
    (h1 : M.cutMassAt r (0 : M.V) ≠ ⊤) (hfin : M.cutMoment (p + 2) r ≠ ⊤)
    (e : Sym2 M.V) :
    2 * (|M.cutEdgeDeriv r e| * ∫ ω, envelope M p r e ω ∂(M.cutLaw r)) ≤
      2 * M.coeffRHS r * (∫⁻ ω, unexclEdgeWeight M p r (ω \ {e}) e ∂(M.cutLaw r)).toReal := by
  by_cases h : M.cutEdgeDeriv r e = 0
  · simp only [h, abs_zero, zero_mul, mul_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (M.coeffRHS_nonneg hr)) ENNReal.toReal_nonneg
  · have hcongr : ∫⁻ ω, envelopeE M p r e ω ∂(M.cutLaw r) =
        ∫⁻ ω, unexclEdgeWeight M p r (ω \ {e}) e ∂(M.cutLaw r) :=
      lintegral_congr_ae (Eventually.of_forall fun ω => envelopeE_eq_of_support M p r e ω h)
    have hint : ∫ ω, envelope M p r e ω ∂(M.cutLaw r) =
        (∫⁻ ω, unexclEdgeWeight M p r (ω \ {e}) e ∂(M.cutLaw r)).toReal := by
      rw [integral_envelope_eq_toReal M p r h1 hfin e, hcongr]
    rw [hint]
    calc
      _ ≤ 2 * (M.coeffRHS r *
          (∫⁻ ω, unexclEdgeWeight M p r (ω \ {e}) e ∂(M.cutLaw r)).toReal) := by
        gcongr
        exact M.abs_cutEdgeDeriv_le hr e
      _ = _ := by ring

/-- The total unexclosed real mean family is summable. -/
theorem summable_unexclEdgeWeight_sdiff_toReal (p : ℕ) (r : ℝ)
    (h1 : M.cutMassAt r (0 : M.V) ≠ ⊤) (hfin : M.cutMoment (p + 2) r ≠ ⊤) :
    Summable fun e : Sym2 M.V =>
      (∫⁻ ω, unexclEdgeWeight M p r (ω \ {e}) e ∂(M.cutLaw r)).toReal := by
  apply ENNReal.summable_toReal
  exact ne_top_of_le_ne_top (ghostMajorant_ne_top M p r hfin)
    (tsum_lintegral_unexclEdgeWeight_sdiff_le M p r h1)

set_option maxHeartbeats 1600000 in
-- The nonnegativity side conditions of the real envelope series require this budget.
/-- The coefficient-weighted envelope means are summable. -/
theorem summable_two_deriv_mul_integral_envelope (p : ℕ) (r : ℝ) (hr : 0 < r)
    (h1 : M.cutMassAt r (0 : M.V) ≠ ⊤) (hfin : M.cutMoment (p + 2) r ≠ ⊤) :
    Summable fun e : Sym2 M.V =>
      2 * (|M.cutEdgeDeriv r e| * ∫ ω, envelope M p r e ω ∂(M.cutLaw r)) := by
  have hI := summable_unexclEdgeWeight_sdiff_toReal M p r h1 hfin
  have hY : Summable fun e : Sym2 M.V =>
      2 * M.coeffRHS r * (∫⁻ ω, unexclEdgeWeight M p r (ω \ {e}) e ∂(M.cutLaw r)).toReal :=
    hI.mul_left (2 * M.coeffRHS r)
  apply Summable.of_nonneg_of_le (fun e => mul_nonneg (by norm_num)
    (mul_nonneg (abs_nonneg _) (integral_nonneg fun _ => envelope_nonneg M p r e _)))
    (fun e => two_deriv_mul_integral_envelope_le M p r hr h1 hfin e) hY

/-- The same summability without the outer factor two. -/
theorem summable_abs_cutEdgeDeriv_mul_integral_envelope (p : ℕ) (r : ℝ) (hr : 0 < r)
    (h1 : M.cutMassAt r (0 : M.V) ≠ ⊤) (hfin : M.cutMoment (p + 2) r ≠ ⊤) :
    Summable fun e : Sym2 M.V =>
      |M.cutEdgeDeriv r e| * ∫ ω, envelope M p r e ω ∂(M.cutLaw r) := by
  have htwo := summable_two_deriv_mul_integral_envelope M p r hr h1 hfin
  have h := htwo.mul_left (1 / 2 : ℝ)
  convert h using 1
  ring

/-- The coefficient-weighted unexcluded total is below the ghost majorant. -/
theorem tsum_coeff_mul_unexclEdgeWeight_sdiff_toReal_le (p : ℕ) (r : ℝ) (hr : 0 < r)
    (h1 : M.cutMassAt r (0 : M.V) ≠ ⊤) (hfin : M.cutMoment (p + 2) r ≠ ⊤) :
    (∑' e : Sym2 M.V, M.coeffRHS r *
      (∫⁻ ω, unexclEdgeWeight M p r (ω \ {e}) e ∂(M.cutLaw r)).toReal) ≤
        M.coeffRHS r * (rhsMass M p r + (2 : ℝ≥0∞) ^ p * M.cutMoment (p + 2) r).toReal := by
  rw [tsum_mul_left, ← ENNReal.tsum_toReal_eq
    (lintegral_unexclEdgeWeight_sdiff_ne_top M p r h1 hfin)]
  exact mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (ghostMajorant_ne_top M p r hfin)
      (tsum_lintegral_unexclEdgeWeight_sdiff_le M p r h1)) (M.coeffRHS_nonneg hr)

/-- The total of the envelope means without the factor two has the same bound. -/
theorem tsum_abs_cutEdgeDeriv_mul_integral_envelope_le (p : ℕ) (r : ℝ) (hr : 0 < r)
    (h1 : M.cutMassAt r (0 : M.V) ≠ ⊤) (hfin : M.cutMoment (p + 2) r ≠ ⊤) :
    (∑' e : Sym2 M.V, |M.cutEdgeDeriv r e| * ∫ ω, envelope M p r e ω ∂(M.cutLaw r)) ≤
      M.coeffRHS r * (rhsMass M p r + (2 : ℝ≥0∞) ^ p * M.cutMoment (p + 2) r).toReal := by
  have hI := summable_unexclEdgeWeight_sdiff_toReal M p r h1 hfin
  have hY : Summable fun e : Sym2 M.V => M.coeffRHS r *
      (∫⁻ ω, unexclEdgeWeight M p r (ω \ {e}) e ∂(M.cutLaw r)).toReal := hI.mul_left _
  have hX := summable_abs_cutEdgeDeriv_mul_integral_envelope M p r hr h1 hfin
  apply le_trans (hX.tsum_le_tsum (fun e => by
    have h := two_deriv_mul_integral_envelope_le M p r hr h1 hfin e
    linarith) hY)
  exact tsum_coeff_mul_unexclEdgeWeight_sdiff_toReal_le M p r hr h1 hfin

end PercLib.CriticalLRP.HigherMomentRusso
