/- The full higher-order infinite-volume pivotal flux. -/
module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.Russo.Mass

/-!
# Higher-moment integrated Russo analysis: Flux.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.HigherMomentRusso

open Orchestration

variable (M : SourceModelData)

attribute [local instance] Classical.propDecidable

/-- The first moment is finite at the order used for the envelope. -/
theorem cutMassAt_ne_top_of_cutMoment_add_two (p : ℕ) (r : ℝ)
    (hfin : M.cutMoment (p + 2) r ≠ ⊤) : M.cutMassAt r (0 : M.V) ≠ ⊤ := by
  exact cutMassAt_ne_top_of_cutMoment_succ M (p + 1) r (by simpa [Nat.add_assoc] using hfin)

/-- Total extended ghost mass over all edges. -/
theorem tsum_lintegral_paperEdgeWeight (p : ℕ) (r : ℝ) :
    (∑' e : Sym2 M.V, ∫⁻ ω, paperEdgeWeight M p r ω e ∂(M.cutLaw r)) = rhsMass M p r := by
  rw [← lintegral_tsum (fun e => (measurable_paperEdgeWeight M p r e).aemeasurable)]
  apply lintegral_congr
  intro ω
  exact tsum_paperEdgeWeight_eq M p r ω

/-- Each edge has finite paper-ghost mean when the total mass is finite. -/
theorem lintegral_paperEdgeWeight_ne_top (p : ℕ) (r : ℝ)
    (hfin : rhsMass M p r ≠ ⊤) (e : Sym2 M.V) :
    ∫⁻ ω, paperEdgeWeight M p r ω e ∂(M.cutLaw r) ≠ ⊤ := by
  exact ne_top_of_le_ne_top hfin
    (ENNReal.le_tsum (f := fun e : Sym2 M.V =>
      ∫⁻ ω, paperEdgeWeight M p r ω e ∂(M.cutLaw r)) e |>.trans_eq
      (tsum_lintegral_paperEdgeWeight M p r))

/-- The total real paper-ghost mean, with genuine integrability of every term. -/
theorem tsum_integral_paperEdgeWeight_toReal (p : ℕ) (r : ℝ)
    (hfin : rhsMass M p r ≠ ⊤) :
    Summable (fun e : Sym2 M.V => ∫ ω, (paperEdgeWeight M p r ω e).toReal ∂(M.cutLaw r)) ∧
      (∑' e : Sym2 M.V, ∫ ω, (paperEdgeWeight M p r ω e).toReal ∂(M.cutLaw r)) =
        (rhsMass M p r).toReal := by
  have hsum := tsum_lintegral_paperEdgeWeight M p r
  have heq : ∀ e : Sym2 M.V, ∫ ω, (paperEdgeWeight M p r ω e).toReal ∂(M.cutLaw r) =
      (∫⁻ ω, paperEdgeWeight M p r ω e ∂(M.cutLaw r)).toReal := fun e =>
    integral_toReal (measurable_paperEdgeWeight M p r e).aemeasurable
      (ae_lt_top (measurable_paperEdgeWeight M p r e)
        (lintegral_paperEdgeWeight_ne_top M p r hfin e))
  have htot : (∑' e : Sym2 M.V, ∫⁻ ω, paperEdgeWeight M p r ω e ∂(M.cutLaw r)) ≠ ⊤ := by
    rw [hsum]
    exact hfin
  constructor
  · simpa only [heq] using ENNReal.summable_toReal htot
  · calc
      _ = ∑' e : Sym2 M.V, (∫⁻ ω, paperEdgeWeight M p r ω e ∂(M.cutLaw r)).toReal :=
        tsum_congr heq
      _ = (∑' e : Sym2 M.V, ∫⁻ ω, paperEdgeWeight M p r ω e ∂(M.cutLaw r)).toReal :=
        (ENNReal.tsum_toReal_eq (lintegral_paperEdgeWeight_ne_top M p r hfin)).symm
      _ = _ := by rw [hsum]

/-- Full flips are almost surely nonnegative. -/
theorem ae_flipDiff_volPow_nonneg (p : ℕ) (r : ℝ)
    (h1 : M.cutMassAt r (0 : M.V) ≠ ⊤) (e : Sym2 M.V) :
    ∀ᵐ ω ∂(M.cutLaw r), 0 ≤ flipDiff (volPow M p) e ω := by
  filter_upwards [PivotFlux.ae_clusterVol_ne_top M r h1] with ω hfin
  have hnot : e ∉ ω \ {e} := by simp
  have hfin' : ∀ v : M.V, clusterVol (ω \ {e}) v ≠ ⊤ := fun v =>
    ne_top_of_le_ne_top (hfin v) (clusterVol_mono (fun _ ha => Set.mem_of_mem_sdiff ha) v)
  have hcongr : flipDiff (volPow M p) e ω = flipDiff (volPow M p) e (ω \ {e}) := by
    simp [flipDiff, forceOn]
  rw [hcongr]
  exact flipDiff_volPow_nonneg M hnot hfin'

/-- Closed-edge weights are nonnegative. -/
theorem cutEdgeClosedWeight_nonneg (r : ℝ) (e : Sym2 M.V) : 0 ≤ M.cutEdgeClosedWeight r e := by
  induction e using Sym2.ind with
  | h x y =>
    rw [M.cutEdgeClosedWeight_mk]
    split_ifs <;> positivity

/-- The exact closed-weight pivotal series and its sum. -/
theorem tsum_cutEdgeClosedWeight_mul_pivotalFlux_volPow (p : ℕ) (r : ℝ)
    (h1 : M.cutMassAt r (0 : M.V) ≠ ⊤) (hfin : rhsMass M p r ≠ ⊤) :
    Summable (fun e : Sym2 M.V =>
      M.cutEdgeClosedWeight r e * pivotalFlux (M.cutLaw r) (volPow M p) e) ∧
      (∑' e : Sym2 M.V, M.cutEdgeClosedWeight r e * pivotalFlux (M.cutLaw r) (volPow M p) e) =
        (rhsMass M p r).toReal := by
  obtain ⟨hsumI, hsum⟩ := tsum_integral_paperEdgeWeight_toReal M p r hfin
  have heq : ∀ e : Sym2 M.V,
      M.cutEdgeClosedWeight r e * pivotalFlux (M.cutLaw r) (volPow M p) e =
        ∫ ω, (paperEdgeWeight M p r ω e).toReal ∂(M.cutLaw r) :=
    cutEdgeClosedWeight_mul_pivotalFlux_volPow M p r h1
  constructor
  · simpa only [heq] using hsumI
  · exact (tsum_congr heq).trans hsum

/-- The full derivative-weighted pivotal series is summable. -/
theorem summable_cutEdgeDeriv_mul_pivotalFlux_volPow (p : ℕ) (r : ℝ)
    (_hr : 0 < r) (h1 : M.cutMassAt r (0 : M.V) ≠ ⊤) (hfin : rhsMass M p r ≠ ⊤) :
    Summable (fun e : Sym2 M.V =>
      M.cutEdgeDeriv r e * pivotalFlux (M.cutLaw r) (volPow M p) e) := by
  have hclosed := (tsum_cutEdgeClosedWeight_mul_pivotalFlux_volPow M p r h1 hfin).1
  have h := hclosed.mul_left (M.coeffRHS r)
  simpa only [M.cutEdgeDeriv_eq_coeffRHS_mul, mul_assoc] using h

/-- The full derivative-weighted pivotal sum is exactly the higher Russo RHS. -/
theorem tsum_cutEdgeDeriv_mul_pivotalFlux_volPow_eq_rhsScalar (p : ℕ) (r : ℝ)
    (_hr : 0 < r) (h1 : M.cutMassAt r (0 : M.V) ≠ ⊤) (hfin : rhsMass M p r ≠ ⊤) :
    (∑' e : Sym2 M.V, M.cutEdgeDeriv r e * pivotalFlux (M.cutLaw r) (volPow M p) e) =
      rhsScalar M p r := by
  have hclosed := (tsum_cutEdgeClosedWeight_mul_pivotalFlux_volPow M p r h1 hfin).2
  calc
    _ = M.coeffRHS r * ∑' e : Sym2 M.V,
        M.cutEdgeClosedWeight r e * pivotalFlux (M.cutLaw r) (volPow M p) e :=
      M.tsum_cutEdgeDeriv_mul_pivotalFlux r (volPow M p)
    _ = M.coeffRHS r * (rhsMass M p r).toReal := by rw [hclosed]
    _ = rhsScalar M p r := rfl

/-- Monotone edge exhaustion converges to the full higher Russo RHS. -/
theorem tendsto_partialLimitFlux (p : ℕ) (r : ℝ) (hr : 0 < r)
    (S : ℕ → Finset (Sym2 M.V)) (hSmono : Monotone S)
    (hSexh : ∀ e : Sym2 M.V, ∃ n, e ∈ S n)
    (h1 : M.cutMassAt r (0 : M.V) ≠ ⊤) (hfin : rhsMass M p r ≠ ⊤) :
    Tendsto (fun n => partialLimitFlux M p (S n) r) atTop (𝓝 (rhsScalar M p r)) := by
  have hsumm := summable_cutEdgeDeriv_mul_pivotalFlux_volPow M p r hr h1 hfin
  have hS_top : Tendsto S atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro T
    obtain ⟨n, hn⟩ := exists_finset_subset_of_monotone_exhaust S hSmono hSexh T
    exact ⟨n, fun m hm => hn.trans (hSmono hm)⟩
  have hlim := hsumm.hasSum.comp hS_top
  have hid := tsum_cutEdgeDeriv_mul_pivotalFlux_volPow_eq_rhsScalar M p r hr h1 hfin
  rw [hid] at hlim
  simpa only [partialLimitFlux, Function.comp_def] using hlim

end PercLib.CriticalLRP.HigherMomentRusso
