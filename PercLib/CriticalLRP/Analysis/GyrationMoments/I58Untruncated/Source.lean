module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58Untruncated.Derivative

/-!
# Untruncated spatial derivative at the actual normalized source cutoff law
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

open MeasureTheory Measure Filter Finset
open scoped ENNReal NNReal Topology

@[expose] public section

attribute [local instance] Classical.propDecidable

namespace PercLib.CriticalLRP.Orchestration.SourceModelData

open PercLib.CriticalLRP

variable (M : SourceModelData)

/-- **Untruncated source-law spatial derivative from finite moments.**

The vertex windows are genuine truncations of the infinite spatial moment; the edge windows are
only the Russo approximation at the actual loop-safe infinite cutoff law.  A finite first cluster
moment supplies the already-established truncated Russo inputs.  Finiteness of the actual full
spatial moment at the common right endpoint controls the untruncated limit uniformly by
stochastic domination.
-/
theorem exists_ae_hasDerivAt_spatialFluxLimitENN_of_source :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {I : Set ℝ} {a b : ℝ}, (∀ r ∈ I, R ≤ r) → (∀ r ∈ I, r ≤ R + 1) →
      Set.uIcc a b ⊆ I → ∀ (A : ℕ → Finset M.V), Monotone A →
      (∀ x : M.V, ∃ n, x ∈ A n) → ∀ (q : M.V → ℝ), (∀ x, 0 ≤ q x) →
      ∀ (S : ℕ → Finset (Sym2 M.V)), Monotone S → (∀ e : Sym2 M.V, ∃ n, e ∈ S n) →
      (∀ r ∈ I, r ∉ M.cornerRadii) → M.cutMoment 1 (R + 1) ≠ ⊤ →
      (∫⁻ ω, spatialMomentENN q 0 ω ∂(M.cutLaw (R + 1))) ≠ ⊤ → a ≤ b →
      IntervalIntegrable (fun r => (spatialFluxLimitENN A q 0 M.cutProb M.cutEdgeDeriv r).toReal)
        volume a b ∧
      ((∫ r in a..b, (spatialFluxLimitENN A q 0 M.cutProb M.cutEdgeDeriv r).toReal)
        = (∫⁻ ω, spatialMomentENN q 0 ω ∂(M.cutLaw b)).toReal
          - (∫⁻ ω, spatialMomentENN q 0 ω ∂(M.cutLaw a)).toReal) ∧
      ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo a b →
        HasDerivAt (fun r => (∫⁻ ω, spatialMomentENN q 0 ω ∂(M.cutLaw r)).toReal)
          (spatialFluxLimitENN A q 0 M.cutProb M.cutEdgeDeriv x).toReal x := by
  obtain ⟨R, hR1, hR⟩ := M.exists_pivotalRate_bound
  refine ⟨R, hR1, ?_⟩
  intro I a b hRI hIR hsub A hAmono hA q hq S hSmono hS hcorner htop hfull hab
  have hDc : (0 : ℝ) ≤ (M.betaCrit : ℝ) * 2 * ((M.ball (R + 1)).ncard : ℝ) := by positivity
  have hDwin : ∀ r ∈ I, ((M.betaCrit : ℝ) * (-(deriv M.K r))) * ((M.ball r).ncard : ℝ)
      ≤ (M.betaCrit : ℝ) * 2 * ((M.ball (R + 1)).ncard : ℝ) :=
    fun r hr => hR r (hRI r hr) (hIR r hr)
  have hposI : ∀ r ∈ I, 0 < r := fun r hr => by linarith [hRI r hr]
  have hbint : ∀ n, IntervalIntegrable
      (pivotalWeightOf (V := M.V) 0 (∑ x ∈ A n, |q x|) M.cutProb M.cutEdgeDeriv) volume a b :=
    fun n => M.intervalIntegrable_pivotalWeightOf_of_rightBound hsub hposI hIR (by linarith)
      hDc hDwin htop (A n) q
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
  have hdom : ∀ n, ∀ r ∈ I, Summable fun e : Sym2 M.V =>
      |M.cutEdgeDeriv r e| * (2 * max (∑ x ∈ A n, |q x|) 0 *
        (edgeMeasure (M.cutProb r)).real {ω : Config M.V | e ∈ touchSet ω 0}) := by
    intro n r hr
    have hbase := summable_abs_weight_touch (o := (0 : M.V))
      (edgeMeasure (M.cutProb r)) (M.cutEdgeDeriv r)
      (D := (M.betaCrit : ℝ) * 2 * ((M.ball (R + 1)).ncard : ℝ)) hDc (hdeg r hr) (hvol' r hr)
    refine (hbase.mul_left (2 * max (∑ x ∈ A n, |q x|) 0)).congr fun e => ?_
    ring
  have hconv : ∀ n, ∀ r ∈ I, Tendsto (fun k => windowFluxOf (0 : M.V)
      (sMomentTrunc q 0 (A n)) S M.cutProb M.cutEdgeDeriv k r) atTop
      (𝓝 (infFluxOf (sMomentTrunc q 0 (A n)) M.cutProb M.cutEdgeDeriv r)) := by
    intro n r hr
    have hbound' : ∀ ω, |sMomentTrunc (V := M.V) q 0 (A n) ω|
        ≤ max (∑ x ∈ A n, |q x|) 0 :=
      fun ω => (abs_sMomentTrunc_le q 0 (A n) ω).trans (le_max_left _ _)
    simpa only [windowFluxOf, infFluxOf] using
      tendsto_windowFlux (edgeMeasure (M.cutProb r)) S (le_max_right _ 0) hbound'
        (measurable_sMomentTrunc q 0 (A n)) (sMomentTrunc_dep q 0 (A n))
        (fun ω => tendsto_sMomentTrunc_cutConfig S hSmono hS q 0 (A n) ω)
        (M.cutEdgeDeriv r) (hdom n r hr)
  have hmeas : ∀ n, ∀ k, AEStronglyMeasurable (windowFluxOf (0 : M.V) (sMomentTrunc q 0 (A n))
      S M.cutProb M.cutEdgeDeriv k) volume :=
    fun n k => M.aeStronglyMeasurable_windowFluxOf_cutFun 0 (sMomentTrunc q 0 (A n)) S k
  have hint : ∀ n, IntervalIntegrable (fun r =>
      infFluxOf (sMomentTrunc q 0 (A n)) M.cutProb M.cutEdgeDeriv r) volume a b := by
    intro n
    exact I58Source.intervalIntegrable_infFluxOf M.cutProb M.cutEdgeDeriv S
      (Finset.sum_nonneg fun x _ => abs_nonneg (q x)) (abs_sMomentTrunc_le q 0 (A n))
      (measurable_sMomentTrunc q 0 (A n)) (sMomentTrunc_dep q 0 (A n)) hsub (hconv n) (hmeas n)
      (hdom n) (hbint n)
  have hsum : ∀ n, ∀ r ∈ I, Summable fun e : Sym2 M.V => M.cutEdgeDeriv r e *
      pivotalFlux (edgeMeasure (M.cutProb r)) (sMomentTrunc q 0 (A n)) e := by
    intro n r hr
    have hm : (0 : ℝ) ≤ ∑ x ∈ A n, |q x| := Finset.sum_nonneg fun x _ => abs_nonneg (q x)
    have hterm : ∀ e : Sym2 M.V, |M.cutEdgeDeriv r e *
        pivotalFlux (edgeMeasure (M.cutProb r)) (sMomentTrunc q 0 (A n)) e| ≤
        |M.cutEdgeDeriv r e| * (2 * max (∑ x ∈ A n, |q x|) 0 *
          (edgeMeasure (M.cutProb r)).real {ω : Config M.V | e ∈ touchSet ω 0}) := by
      intro e
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      simpa only [max_eq_left hm] using
        (I58Source.abs_pivotalFlux_le (μ := edgeMeasure (M.cutProb r)) hm
          (abs_sMomentTrunc_le q 0 (A n)) (measurable_sMomentTrunc q 0 (A n))
          (sMomentTrunc_dep q 0 (A n)) e)
    exact (Summable.of_nonneg_of_le (fun e => abs_nonneg (M.cutEdgeDeriv r e *
      pivotalFlux (edgeMeasure (M.cutProb r)) (sMomentTrunc q 0 (A n)) e)) hterm (hdom n r hr)).of_abs
  have hnn : ∀ n, ∀ r ∈ Set.Icc a b, 0 ≤
      infFluxOf (sMomentTrunc q 0 (A n)) M.cutProb M.cutEdgeDeriv r := by
    intro n r hr
    have hrI : r ∈ I := hsub (Set.Icc_subset_uIcc hr)
    exact infFluxOf_sMomentTrunc_nonneg hq 0 M.cutProb M.cutEdgeDeriv r
      (fun e => M.cutEdgeDeriv_nonneg (M.neg_deriv_K_nonneg (hposI r hrI)) e) (A n)
  have hmono : ∀ r ∈ Set.Icc a b, Monotone fun n =>
      infFluxOf (sMomentTrunc q 0 (A n)) M.cutProb M.cutEdgeDeriv r := by
    intro r hr m n hmn
    have hrI : r ∈ I := hsub (Set.Icc_subset_uIcc hr)
    exact infFluxOf_sMomentTrunc_mono hq 0 M.cutProb M.cutEdgeDeriv r
      (fun e => M.cutEdgeDeriv_nonneg (M.neg_deriv_K_nonneg (hposI r hrI)) e)
      (hAmono hmn) (hsum m r hrI) (hsum n r hrI)
  have hpq : ∀ r ∈ Set.Icc a b, ∀ e, M.cutProb r e ≤ M.cutProb (R + 1) e := by
    intro r hr e
    have hrI : r ∈ I := hsub (Set.Icc_subset_uIcc hr)
    exact M.cutProb_mono (hposI r hrI) (by linarith) (hIR r hrI) e
  have hfull' : (∫⁻ ω, spatialMomentENN q 0 ω ∂(edgeMeasure (M.cutProb (R + 1)))) ≠ ⊤ := by
    simpa only [M.cutLaw_eq_edgeMeasure] using hfull
  have hId : ∀ x ∈ Set.Icc a b, ∀ n,
      (∫ r in a..x, infFluxOf (sMomentTrunc q 0 (A n)) M.cutProb M.cutEdgeDeriv r)
        = (∫ ω, sMomentTrunc q 0 (A n) ω ∂(edgeMeasure (M.cutProb x)))
          - (∫ ω, sMomentTrunc q 0 (A n) ω ∂(edgeMeasure (M.cutProb a))) := by
    intro x hx n
    have hxU : x ∈ Set.uIcc a b := Set.Icc_subset_uIcc hx
    have hsubx : Set.uIcc a x ⊆ I := (Set.uIcc_subset_uIcc_left hxU).trans hsub
    have hId := M.intervalIntegral_infFlux_sMomentTrunc_of_topMoment (A n) q S hSmono hS hsubx
      hposI hcorner hIR (by linarith) hDc hDwin htop
      ((hbint n).mono_set (Set.uIcc_subset_uIcc_left hxU)) (hmeas n)
    simpa only [M.cutLaw_eq_edgeMeasure] using hId
  have hder := ae_hasDerivAt_toReal_spatialMomentENN_of_monotone_flux hAmono hA hq 0
    M.cutProb M.cutEdgeDeriv hab (M.cutProb (R + 1)) hpq hfull' hint hId hnn hmono
  simpa only [M.cutLaw_eq_edgeMeasure] using hder

/-- Directional even displacement moments, including the genuine `p = 1` handoff. -/
theorem exists_ae_hasDerivAt_displacementMoment_of_source :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {I : Set ℝ} {a b : ℝ}, (∀ r ∈ I, R ≤ r) → (∀ r ∈ I, r ≤ R + 1) →
      Set.uIcc a b ⊆ I → ∀ (A : ℕ → Finset M.V), Monotone A →
      (∀ x : M.V, ∃ n, x ∈ A n) →
      ∀ (S : ℕ → Finset (Sym2 M.V)), Monotone S → (∀ e : Sym2 M.V, ∃ n, e ∈ S n) →
      (∀ r ∈ I, r ∉ M.cornerRadii) → M.cutMoment 1 (R + 1) ≠ ⊤ →
      ∀ (p : ℕ) (u : Fin M.d → ℝ), M2.displacementMoment M p (R + 1) u ≠ ⊤ → a ≤ b →
      IntervalIntegrable (fun r => (spatialFluxLimitENN A
        (fun z : M.V => M2.dot (toVec z) u ^ (2 * p)) 0 M.cutProb M.cutEdgeDeriv r).toReal)
        volume a b ∧
      ((∫ r in a..b, (spatialFluxLimitENN A (fun z : M.V => M2.dot (toVec z) u ^ (2 * p))
          0 M.cutProb M.cutEdgeDeriv r).toReal)
        = (M2.displacementMoment M p b u).toReal - (M2.displacementMoment M p a u).toReal) ∧
      ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo a b →
        HasDerivAt (fun r => (M2.displacementMoment M p r u).toReal)
          (spatialFluxLimitENN A (fun z : M.V => M2.dot (toVec z) u ^ (2 * p))
            0 M.cutProb M.cutEdgeDeriv x).toReal x := by
  obtain ⟨R, hR1, hR⟩ := M.exists_ae_hasDerivAt_spatialFluxLimitENN_of_source
  refine ⟨R, hR1, ?_⟩
  intro I a b hRI hIR hsub A hAmono hA S hSmono hS hcorner htop p u hdisp hab
  have hfull : (∫⁻ ω, spatialMomentENN (fun z : M.V => M2.dot (toVec z) u ^ (2 * p))
      (0 : M.V) ω ∂(M.cutLaw (R + 1))) ≠ ⊤ := by
    rw [← M2.displacementMoment_eq_spatialMomentENN]
    exact hdisp
  have hder := hR hRI hIR hsub A hAmono hA (fun z : M.V => M2.dot (toVec z) u ^ (2 * p))
    (fun z => M2.pow_two_mul_nonneg p) S hSmono hS hcorner htop hfull hab
  simpa only [M2.displacementMoment_eq_spatialMomentENN] using hder

end PercLib.CriticalLRP.Orchestration.SourceModelData

end
