module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58SourceFlux
public import PercLib.CriticalLRP.Analysis.Cutoff.SecondMoment.Integrated.WindowFlux
public import PercLib.CriticalLRP.Analysis.Cutoff.OffCorner.PivotalWeight.Defs

/-!
# Lemma I.5.8: radius measurability and total-pivotal-weight integrability

This packet closes the two analytic inputs left explicit by
`Analysis/GyrationMoments/I58SourceFlux`: `hmeasK` and `hboundint`.  The law is always the
loop-safe arbitrary normalized `SourceModelData.cutLaw`; no finite-window law is substituted for
it.  Finite windows occur only inside the already-established Russo approximation.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.hashCommand false

open MeasureTheory Measure Filter Finset
open scoped ENNReal NNReal Topology

@[expose] public section

attribute [local instance] Classical.propDecidable

namespace PercLib.CriticalLRP.Orchestration.SourceModelData

variable (M : SourceModelData)

/-- Radius measurability of every finite-window spatial Russo flux at the actual cutoff law.

The finite-cylinder expectation formula applies to an arbitrary configuration functional `g`.
For an edge outside the window no term occurs in `windowFluxOf`; for an edge inside it, the
landed `measurable_pivotalFlux_cutFun` therefore gives exactly the required measurability. -/
theorem measurable_windowFluxOf_cutFun (o : M.V) (g : Config M.V → ℝ)
    (S : ℕ → Finset (Sym2 M.V)) (k : ℕ) :
    Measurable (windowFluxOf o g S M.cutProb M.cutEdgeDeriv k) := by
  classical
  unfold windowFluxOf
  refine Finset.measurable_sum _ fun e he => ?_
  exact (M.measurable_cutEdgeDeriv e).mul (by
    simpa only [M.cutLaw_eq_edgeMeasure] using
      M.measurable_pivotalFlux_cutFun (S k) g e he)

/-- The `hmeasK` input of the I.5.8 source-flux theorems, with no residual hypothesis. -/
theorem aeStronglyMeasurable_windowFluxOf_cutFun (o : M.V) (g : Config M.V → ℝ)
    (S : ℕ → Finset (Sym2 M.V)) (k : ℕ) :
    AEStronglyMeasurable (windowFluxOf o g S M.cutProb M.cutEdgeDeriv k) volume :=
  (M.measurable_windowFluxOf_cutFun o g S k).aestronglyMeasurable

/-- The total pivotal weight is Borel measurable in the cutoff radius. -/
theorem measurable_pivotalWeightOf (o : M.V) (m : ℝ) :
    Measurable (pivotalWeightOf o m M.cutProb M.cutEdgeDeriv) := by
  unfold pivotalWeightOf
  refine Measurable.tsum fun e => ?_
  exact (M.measurable_cutEdgeDeriv e).abs.mul (measurable_const.mul
    (M.measurable_real_edgeMeasure (measurableSet_touchSet_mem (o := o) e)
      (isIncreasing_touchSet_mem (o := o) e)))

/-- On an ordered compact radius interval, the total pivotal weight is bounded-integrable from
one finite first cutoff moment at the common right bound and the model's incident-edge bound.

This is the missing `hboundint`, not just the scalar upper estimate: global Borel measurability
of the nonnegative edge series is combined with its uniform bound on the compact interval. -/
theorem intervalIntegrable_pivotalWeightOf_of_rightBound_le
    {I : Set ℝ} {a b c Dc : ℝ} (hab : a ≤ b) (hsub : Set.uIcc a b ⊆ I)
    (hIpos : ∀ r ∈ I, 0 < r) (hIc : ∀ r ∈ I, r ≤ c) (hcpos : 0 < c) (hDc : 0 ≤ Dc)
    (hDwin : ∀ r ∈ I, ((M.betaCrit : ℝ) * (-(deriv M.K r))) *
      ((M.ball r).ncard : ℝ) ≤ Dc)
    (htop : M.cutMoment 1 c ≠ ⊤) (A : Finset M.V) (q : M.V → ℝ) :
    IntervalIntegrable (pivotalWeightOf (V := M.V) 0 (∑ x ∈ A, |q x|)
      M.cutProb M.cutEdgeDeriv) volume a b := by
  classical
  have hvol : ∀ r ∈ I, (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.cutLaw r)) ≠ ⊤ :=
    M.cutVolume_ne_top_of_rightBound hIc hIpos hcpos htop
  have hdeg : ∀ r ∈ I, ∀ x : M.V, ∀ u : Finset (Sym2 M.V),
      ∑ e ∈ u, |M.cutEdgeDeriv r e| *
        (@ite ℝ (x ∈ e)
          (@Sym2.Mem.decidable M.V (fun a b => Classical.propDecidable (a = b)) x e)
          (1 : ℝ) 0) ≤ Dc := by
    intro r hr x u
    rw [show (∑ e ∈ u, |M.cutEdgeDeriv r e| *
          (@ite ℝ (x ∈ e)
            (@Sym2.Mem.decidable M.V (fun a b => Classical.propDecidable (a = b)) x e)
            (1 : ℝ) 0))
        = ∑ e ∈ u, |M.cutEdgeDeriv r e| *
          (@ite ℝ (x ∈ e)
            (@Sym2.Mem.decidable M.V (fun a b => Fintype.decidablePiFintype a b) x e)
            (1 : ℝ) 0) from by
      refine Finset.sum_congr rfl fun e _ => ?_
      exact congrArg (fun t => |M.cutEdgeDeriv r e| * t)
        (CutoffFlux.ite_inst_irrel _ _ (1 : ℝ) 0)]
    exact (M.weight_incident_le (hIpos r hr) x u).trans (hDwin r hr)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine IntegrableOn.of_bound isCompact_Icc.measure_lt_top
    (M.measurable_pivotalWeightOf 0 (∑ x ∈ A, |q x|)).aestronglyMeasurable
    (2 * (∑ x ∈ A, |q x|) * Dc *
      (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.cutLaw c)).toReal) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  have hrI : r ∈ I := hsub (by simpa only [Set.uIcc_of_le hab] using hr)
  have hvolr : (∫⁻ ω, clusterVol ω (0 : M.V) ∂(edgeMeasure (M.cutProb r))) ≠ ⊤ := by
    simpa only [M.cutLaw_eq_edgeMeasure] using hvol r hrI
  have hweight := sMomentWeight_le_of_sharpness (o := (0 : M.V)) A q
    (edgeMeasure (M.cutProb r)) hDc (hdeg r hrI) hvolr
  rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun e => by positivity)]
  exact hweight.trans (M.totalPivotalFlux_le hIc hIpos hcpos hDc A q htop r hrI)

/-- The unordered-endpoint form of `intervalIntegrable_pivotalWeightOf_of_rightBound_le`. -/
theorem intervalIntegrable_pivotalWeightOf_of_rightBound
    {I : Set ℝ} {a b c Dc : ℝ} (hsub : Set.uIcc a b ⊆ I)
    (hIpos : ∀ r ∈ I, 0 < r) (hIc : ∀ r ∈ I, r ≤ c) (hcpos : 0 < c) (hDc : 0 ≤ Dc)
    (hDwin : ∀ r ∈ I, ((M.betaCrit : ℝ) * (-(deriv M.K r))) *
      ((M.ball r).ncard : ℝ) ≤ Dc)
    (htop : M.cutMoment 1 c ≠ ⊤) (A : Finset M.V) (q : M.V → ℝ) :
    IntervalIntegrable (pivotalWeightOf (V := M.V) 0 (∑ x ∈ A, |q x|)
      M.cutProb M.cutEdgeDeriv) volume a b := by
  rcases le_total a b with hab | hba
  · exact M.intervalIntegrable_pivotalWeightOf_of_rightBound_le hab hsub hIpos hIc hcpos
      hDc hDwin htop A q
  · exact (M.intervalIntegrable_pivotalWeightOf_of_rightBound_le (a := b) (b := a) hba
      (by simpa only [Set.uIcc_comm] using hsub) hIpos hIc hcpos hDc hDwin htop A q).symm

/-- **I.5.8 source-flux capstone with both `hboundint` and `hmeasK` discharged.**

For every corner-free compact interval in the model's explicit ray-window, the truncated spatial
moment satisfies the a.e. infinite-volume Russo identity at the actual loop-safe cutoff law.  The
only probabilistic finiteness input is the first cutoff moment at the common right endpoint. -/
theorem exists_ae_hasDerivAt_infFlux_sMomentTrunc_of_source :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {I : Set ℝ} {a b : ℝ}, (∀ r ∈ I, R ≤ r) → (∀ r ∈ I, r ≤ R + 1) →
      Set.uIcc a b ⊆ I → ∀ (A : Finset M.V) (q : M.V → ℝ)
      (S : ℕ → Finset (Sym2 M.V)), Monotone S → (∀ e : Sym2 M.V, ∃ n, e ∈ S n) →
      (∀ r ∈ I, r ∉ M.cornerRadii) → M.cutMoment 1 (R + 1) ≠ ⊤ →
      ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo a b →
        HasDerivAt (fun r => ∫ ω : Config M.V,
            sMomentTrunc q 0 A ω ∂(M.cutLaw r))
          (infFluxOf (sMomentTrunc (V := M.V) q 0 A) M.cutProb M.cutEdgeDeriv x) x := by
  obtain ⟨R, hR1, hR⟩ := M.exists_pivotalRate_bound
  refine ⟨R, hR1, ?_⟩
  intro I a b hRI hIR hsub A q S hSmono hS hcorner htop
  have hDc : (0 : ℝ) ≤ (M.betaCrit : ℝ) * 2 * ((M.ball (R + 1)).ncard : ℝ) := by positivity
  have hDwin : ∀ r ∈ I, ((M.betaCrit : ℝ) * (-(deriv M.K r))) * ((M.ball r).ncard : ℝ)
      ≤ (M.betaCrit : ℝ) * 2 * ((M.ball (R + 1)).ncard : ℝ) :=
    fun r hr => hR r (hRI r hr) (hIR r hr)
  have hposI : ∀ r ∈ I, 0 < r := fun r hr => by linarith [hRI r hr]
  have hbint := M.intervalIntegrable_pivotalWeightOf_of_rightBound hsub hposI hIR
    (by linarith) hDc hDwin htop A q
  have hvol : ∀ r ∈ I, (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.cutLaw r)) ≠ ⊤ :=
    M.cutVolume_ne_top_of_rightBound (I := I) (c := R + 1) hIR hposI (by linarith) htop
  have hvol' : ∀ r ∈ I, (∫⁻ ω, clusterVol ω (0 : M.V) ∂(edgeMeasure (M.cutProb r))) ≠ ⊤ := by
    intro r hr
    rw [← M.cutLaw_eq_edgeMeasure r]
    exact hvol r hr
  have hdeg : ∀ r ∈ I, ∀ x : M.V, ∀ u : Finset (Sym2 M.V),
      ∑ e ∈ u, |M.cutEdgeDeriv r e| *
        (@ite ℝ (x ∈ e)
          (@Sym2.Mem.decidable M.V (fun a b => Classical.propDecidable (a = b)) x e)
          (1 : ℝ) 0) ≤
        (M.betaCrit : ℝ) * 2 * ((M.ball (R + 1)).ncard : ℝ) := by
    intro r hr x u
    rw [show (∑ e ∈ u, |M.cutEdgeDeriv r e| *
          (@ite ℝ (x ∈ e)
            (@Sym2.Mem.decidable M.V (fun a b => Classical.propDecidable (a = b)) x e)
            (1 : ℝ) 0))
        = ∑ e ∈ u, |M.cutEdgeDeriv r e| *
          (@ite ℝ (x ∈ e)
            (@Sym2.Mem.decidable M.V (fun a b => Fintype.decidablePiFintype a b) x e)
            (1 : ℝ) 0) from by
      refine Finset.sum_congr rfl fun e _ => ?_
      exact congrArg (fun t => |M.cutEdgeDeriv r e| * t)
        (CutoffFlux.ite_inst_irrel _ _ (1 : ℝ) 0)]
    exact (M.weight_incident_le (hposI r hr) x u).trans (hDwin r hr)
  have hdom : ∀ r ∈ I, Summable fun e : Sym2 M.V =>
      |M.cutEdgeDeriv r e| * (2 * max (∑ x ∈ A, |q x|) 0 *
        (edgeMeasure (M.cutProb r)).real {ω : Config M.V | e ∈ touchSet ω 0}) := by
    intro r hr
    have hbase := summable_abs_weight_touch (o := (0 : M.V))
      (edgeMeasure (M.cutProb r)) (M.cutEdgeDeriv r)
      (D := (M.betaCrit : ℝ) * 2 * ((M.ball (R + 1)).ncard : ℝ)) hDc (hdeg r hr)
      (hvol' r hr)
    refine (hbase.mul_left (2 * max (∑ x ∈ A, |q x|) 0)).congr fun e => ?_
    ring
  have hconv : ∀ r ∈ I, Tendsto (fun k => windowFluxOf (0 : M.V) (sMomentTrunc q 0 A) S
      M.cutProb M.cutEdgeDeriv k r) atTop
      (𝓝 (infFluxOf (sMomentTrunc (V := M.V) q 0 A) M.cutProb M.cutEdgeDeriv r)) := by
    intro r hr
    have hbound' : ∀ ω, |sMomentTrunc (V := M.V) q 0 A ω|
        ≤ max (∑ x ∈ A, |q x|) 0 :=
      fun ω => (abs_sMomentTrunc_le q 0 A ω).trans (le_max_left _ _)
    simpa only [windowFluxOf, infFluxOf] using
      tendsto_windowFlux (edgeMeasure (M.cutProb r)) S (le_max_right _ 0) hbound'
        (measurable_sMomentTrunc q 0 A) (sMomentTrunc_dep q 0 A)
        (fun ω => tendsto_sMomentTrunc_cutConfig S hSmono hS q 0 A ω)
        (M.cutEdgeDeriv r) (hdom r hr)
  have hmeas : ∀ k, AEStronglyMeasurable (windowFluxOf (0 : M.V) (sMomentTrunc q 0 A) S
      M.cutProb M.cutEdgeDeriv k) volume :=
    fun k => M.aeStronglyMeasurable_windowFluxOf_cutFun 0 (sMomentTrunc q 0 A) S k
  have hfluxint : IntervalIntegrable (fun r =>
      infFluxOf (sMomentTrunc (V := M.V) q 0 A) M.cutProb M.cutEdgeDeriv r) volume a b :=
    I58Source.intervalIntegrable_infFluxOf M.cutProb M.cutEdgeDeriv S
      (Finset.sum_nonneg fun x _ => abs_nonneg (q x)) (abs_sMomentTrunc_le q 0 A)
      (measurable_sMomentTrunc q 0 A) (sMomentTrunc_dep q 0 A) hsub hconv hmeas hdom hbint
  exact M.ae_hasDerivAt_infFlux_sMomentTrunc_of_topMoment A q S hSmono hS hsub hposI hcorner
    hIR (by linarith) hDc hDwin htop hbint hmeas hfluxint

end PercLib.CriticalLRP.Orchestration.SourceModelData

end

