/- Expectation bounds for the higher-order ghost envelope. -/
module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.Russo.Envelope
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.Russo.Moments

/-!
# Higher-moment integrated Russo analysis: Mass.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.HigherMomentRusso

open Orchestration

variable (M : SourceModelData)

attribute [local instance] Classical.propDecidable

/-- The moment sequence is monotone in its order because every rooted cluster
has size at least one. -/
theorem cutMoment_mono_order (q n : ℕ) (hqn : q ≤ n) (r : ℝ) :
    M.cutMoment q r ≤ M.cutMoment n r := by
  apply lintegral_mono
  intro ω
  exact pow_le_pow_right₀ (E1Sign.one_le_clusterVol M ω (0 : M.V)) hqn

/-- The paper sum is measurable in the configuration. -/
theorem measurable_paperSum (p : ℕ) (r : ℝ) :
    Measurable fun ω : Config M.V => PivotFlux.paperSumP M p r ω :=
  Measurable.tsum fun b => Measurable.tsum fun c => PivotFlux.measurable_binomWeight M p r 0 b c

/-- The closed unexcluded edge mass is bounded by the paper mass and the order
`p+2` ordinary moment. -/
theorem tsum_lintegral_unexclEdgeWeight_sdiff_le (p : ℕ) (r : ℝ)
    (h1 : M.cutMassAt r (0 : M.V) ≠ ⊤) :
    (∑' e : Sym2 M.V, ∫⁻ ω, unexclEdgeWeight M p r (ω \ {e}) e ∂(M.cutLaw r)) ≤
      rhsMass M p r + (2 : ℝ≥0∞) ^ p * M.cutMoment (p + 2) r := by
  calc
    (∑' e : Sym2 M.V, ∫⁻ ω, unexclEdgeWeight M p r (ω \ {e}) e ∂(M.cutLaw r))
        ≤ ∑' e : Sym2 M.V, ∫⁻ ω, unexclEdgeWeight M p r ω e ∂(M.cutLaw r) := by
      apply ENNReal.tsum_le_tsum
      intro e
      apply lintegral_mono_ae
      filter_upwards [PivotFlux.ae_clusterVol_ne_top M r h1] with ω hω
      exact unexclEdgeWeight_sdiff_le M p r ω e hω
    _ = ∫⁻ ω, ∑' e : Sym2 M.V, unexclEdgeWeight M p r ω e ∂(M.cutLaw r) :=
      (lintegral_tsum fun e => (measurable_unexclEdgeWeight M p r e).aemeasurable).symm
    _ = ∫⁻ ω, (∑' b : M.V, ∑' c : M.V, unexclPairWeight M p r ω b c) ∂(M.cutLaw r) := by
      apply lintegral_congr
      intro ω
      rw [tsum_unexclEdgeWeight_eq]
    _ ≤ ∫⁻ ω, (PivotFlux.paperSumP M p r ω +
        (2 : ℝ≥0∞) ^ p * clusterVol ω (0 : M.V) ^ (p + 2)) ∂(M.cutLaw r) :=
      lintegral_mono fun ω => tsum_tsum_unexclPairWeight_le M p r ω
    _ = rhsMass M p r + (2 : ℝ≥0∞) ^ p * M.cutMoment (p + 2) r := by
      rw [lintegral_add_left (measurable_paperSum M p r),
        lintegral_const_mul ((2 : ℝ≥0∞) ^ p) ((measurable_clusterVol 0).pow_const (p + 2))]
      rfl

/-- The ghost majorant is finite at a finite order-`p+2` ordinary moment. -/
theorem ghostMajorant_ne_top (p : ℕ) (r : ℝ) (hfin : M.cutMoment (p + 2) r ≠ ⊤) :
    rhsMass M p r + (2 : ℝ≥0∞) ^ p * M.cutMoment (p + 2) r ≠ ⊤ := by
  apply ENNReal.add_ne_top.mpr
  constructor
  · exact rhsMass_ne_top M p r
      (ne_top_of_le_ne_top hfin (cutMoment_mono_order M (p + 1) (p + 2) (by omega) r))
  · exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) hfin

/-- A single closed unexcluded edge has finite mean. -/
theorem lintegral_unexclEdgeWeight_sdiff_ne_top (p : ℕ) (r : ℝ)
    (h1 : M.cutMassAt r (0 : M.V) ≠ ⊤) (hfin : M.cutMoment (p + 2) r ≠ ⊤)
    (e : Sym2 M.V) : ∫⁻ ω, unexclEdgeWeight M p r (ω \ {e}) e ∂(M.cutLaw r) ≠ ⊤ := by
  exact ne_top_of_le_ne_top (ghostMajorant_ne_top M p r hfin)
    (le_trans (ENNReal.le_tsum (f := fun e : Sym2 M.V =>
      ∫⁻ ω, unexclEdgeWeight M p r (ω \ {e}) e ∂(M.cutLaw r)) e)
      (tsum_lintegral_unexclEdgeWeight_sdiff_le M p r h1))

/-- The off-support merge majorant has the exact mean `3 mergeConst * M_p`. -/
theorem lintegral_bigEdge_eq (p : ℕ) (r : ℝ) (e : Sym2 M.V) :
    ∫⁻ ω, bigEdge M p ω e ∂(M.cutLaw r) = mergeConst p * (3 * M.cutMoment p r) := by
  induction e using Sym2.ind with
  | h x y =>
    rw [show (fun ω : Config M.V => bigEdge M p ω s(x, y)) = fun ω => bigPair M p ω x y from
      funext fun _ => bigEdge_mk M p _ x y]
    simp only [bigPair]
    have hm : Measurable fun ω : Config M.V =>
        clusterVol ω (0 : M.V) ^ p + clusterVol ω x ^ p :=
      ((measurable_clusterVol (0 : M.V)).pow_const p).add ((measurable_clusterVol x).pow_const p)
    change (∫⁻ ω, mergeConst p *
      ((clusterVol ω (0 : M.V) ^ p + clusterVol ω x ^ p) + clusterVol ω y ^ p)
      ∂(M.cutLaw r)) = _
    rw [lintegral_const_mul' (mergeConst p) _ (mergeConst_ne_top p),
      lintegral_add_left hm,
      lintegral_add_left ((measurable_clusterVol (0 : M.V)).pow_const p),
      M.lintegral_clusterVol_pow_vertex r (0 : M.V) p,
      M.lintegral_clusterVol_pow_vertex r x p,
      M.lintegral_clusterVol_pow_vertex r y p]
    ring

/-- Closing the flipped edge first does not increase the merge mean. -/
theorem lintegral_bigEdge_sdiff_le (p : ℕ) (r : ℝ) (e : Sym2 M.V) :
    ∫⁻ ω, bigEdge M p (ω \ {e}) e ∂(M.cutLaw r) ≤ mergeConst p * (3 * M.cutMoment p r) := by
  calc
    _ ≤ ∫⁻ ω, bigEdge M p ω e ∂(M.cutLaw r) :=
      lintegral_mono fun _ => bigEdge_mono M p (fun _ ha => Set.mem_of_mem_sdiff ha) e
    _ = _ := lintegral_bigEdge_eq M p r e

/-- The extended envelope has a finite mean under a finite order-`p+2` moment. -/
theorem lintegral_envelopeE_le (p : ℕ) (r : ℝ)
    (h1 : M.cutMassAt r (0 : M.V) ≠ ⊤) (e : Sym2 M.V) :
    ∫⁻ ω, envelopeE M p r e ω ∂(M.cutLaw r) ≤
      (rhsMass M p r + (2 : ℝ≥0∞) ^ p * M.cutMoment (p + 2) r) +
        mergeConst p * (3 * M.cutMoment p r) := by
  have hm : Measurable fun ω : Config M.V => unexclEdgeWeight M p r (ω \ {e}) e :=
    (measurable_unexclEdgeWeight M p r e).comp (PercLib.Probability.measurable_diff_singleton e)
  rw [show (fun ω : Config M.V => envelopeE M p r e ω) =
      fun ω => unexclEdgeWeight M p r (ω \ {e}) e +
        (if M.cutEdgeDeriv r e = 0 then bigEdge M p (ω \ {e}) e else 0) from rfl,
    lintegral_add_left hm]
  apply add_le_add
  · exact le_trans (ENNReal.le_tsum (f := fun e : Sym2 M.V =>
      ∫⁻ ω, unexclEdgeWeight M p r (ω \ {e}) e ∂(M.cutLaw r)) e)
      (tsum_lintegral_unexclEdgeWeight_sdiff_le M p r h1)
  · exact (lintegral_mono fun _ => by split_ifs <;> simp).trans (lintegral_bigEdge_sdiff_le M p r e)

/-- Finiteness of the envelope's extended mean. -/
theorem lintegral_envelopeE_ne_top (p : ℕ) (r : ℝ)
    (h1 : M.cutMassAt r (0 : M.V) ≠ ⊤) (hfin : M.cutMoment (p + 2) r ≠ ⊤)
    (e : Sym2 M.V) : ∫⁻ ω, envelopeE M p r e ω ∂(M.cutLaw r) ≠ ⊤ := by
  apply ne_top_of_le_ne_top ?_ (lintegral_envelopeE_le M p r h1 e)
  apply ENNReal.add_ne_top.mpr
  constructor
  · exact ghostMajorant_ne_top M p r hfin
  · exact ENNReal.mul_ne_top (mergeConst_ne_top p)
      (ENNReal.mul_ne_top (by norm_num)
        (ne_top_of_le_ne_top hfin (cutMoment_mono_order M p (p + 2) (by omega) r)))

/-- The real envelope is integrable. -/
theorem integrable_envelope (p : ℕ) (r : ℝ)
    (h1 : M.cutMassAt r (0 : M.V) ≠ ⊤) (hfin : M.cutMoment (p + 2) r ≠ ⊤)
    (e : Sym2 M.V) : Integrable (envelope M p r e) (M.cutLaw r) := by
  refine ⟨(measurable_envelope M p r e).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (f := envelope M p r e)
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
  exact lt_of_le_of_lt (lintegral_mono fun _ => ENNReal.ofReal_toReal_le)
    (Ne.lt_top (lintegral_envelopeE_ne_top M p r h1 hfin e))

/-- The mean real envelope is the real shadow of its extended mean. -/
theorem integral_envelope_eq_toReal (p : ℕ) (r : ℝ)
    (h1 : M.cutMassAt r (0 : M.V) ≠ ⊤) (hfin : M.cutMoment (p + 2) r ≠ ⊤)
    (e : Sym2 M.V) : ∫ ω, envelope M p r e ω ∂(M.cutLaw r) =
      (∫⁻ ω, envelopeE M p r e ω ∂(M.cutLaw r)).toReal :=
  integral_toReal (measurable_envelopeE M p r e).aemeasurable
    (ae_lt_top (measurable_envelopeE M p r e) (lintegral_envelopeE_ne_top M p r h1 hfin e))

/-- Full flips are integrable by the common envelope. -/
theorem integrable_flipDiff_volPow (p : ℕ) (r : ℝ)
    (h1 : M.cutMassAt r (0 : M.V) ≠ ⊤) (hfin : M.cutMoment (p + 2) r ≠ ⊤)
    (e : Sym2 M.V) : Integrable (flipDiff (volPow M p) e) (M.cutLaw r) := by
  apply Integrable.mono' (integrable_envelope M p r h1 hfin e)
  · exact (measurable_flipDiff (measurable_volPow M p) e).aestronglyMeasurable
  · simpa only [Real.norm_eq_abs, abs_abs] using ae_abs_flipDiff_volPow_le_envelope M p r h1 e

/-- Window flips are integrable by the same envelope. -/
theorem integrable_flipDiff_cutFun_volPow (p : ℕ) (r : ℝ)
    (h1 : M.cutMassAt r (0 : M.V) ≠ ⊤) (hfin : M.cutMoment (p + 2) r ≠ ⊤)
    (S : Finset (Sym2 M.V)) (e : Sym2 M.V) :
    Integrable (flipDiff (cutFun S (volPow M p)) e) (M.cutLaw r) := by
  apply Integrable.mono' (integrable_envelope M p r h1 hfin e)
  · exact (measurable_flipDiff (measurable_cutFun (measurable_volPow M p)) e).aestronglyMeasurable
  · simpa only [Real.norm_eq_abs, abs_abs] using
      (ae_abs_flipDiff_cutFun_volPow_le_envelope M p r h1 S e)

end PercLib.CriticalLRP.HigherMomentRusso
