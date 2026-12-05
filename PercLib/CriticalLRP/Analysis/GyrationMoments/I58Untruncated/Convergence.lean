module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58Untruncated.Basic

/-!
# Uniform vertex-exhaustion limits of nonnegative spatial moments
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

/-- Weighted two-point evaluation of the full spatial moment, with no finiteness assumption. -/
theorem lintegral_spatialMomentENN_eq_tsum (π : Sym2 V → unitInterval) (q : V → ℝ) (o : V) :
    (∫⁻ ω, spatialMomentENN q o ω ∂(edgeMeasure π))
      = ∑' x : V, ENNReal.ofReal (q x) * edgeMeasure π (PercLib.Percolation.Bond.conn o x) := by
  exact Orchestration.M2.lintegral_tsum_indicator_cluster π o (fun x => ENNReal.ofReal (q x))

/-- Weighted two-point evaluation of a complementary spatial tail. -/
theorem lintegral_spatialMomentOutsideENN_eq_tsum (π : Sym2 V → unitInterval) (q : V → ℝ)
    (o : V) (A : Finset V) :
    (∫⁻ ω, spatialMomentOutsideENN q o A ω ∂(edgeMeasure π))
      = ∑' x : ↥(A : Set V)ᶜ,
        ENNReal.ofReal (q x) * edgeMeasure π (PercLib.Percolation.Bond.conn o x) := by
  let w : V → ℝ≥0∞ := (A : Set V)ᶜ.indicator (fun x => ENNReal.ofReal (q x))
  have hfun : ∀ ω : Config V, spatialMomentOutsideENN q o A ω
      = ∑' x : V, (cluster ω o).indicator w x := by
    intro ω
    rw [spatialMomentOutsideENN, _root_.tsum_subtype]
    refine tsum_congr fun x => ?_
    simp only [w, Set.indicator_indicator]
    rw [Set.inter_comm]
  calc
    (∫⁻ ω, spatialMomentOutsideENN q o A ω ∂(edgeMeasure π))
        = ∫⁻ ω, ∑' x : V, (cluster ω o).indicator w x ∂(edgeMeasure π) :=
          lintegral_congr hfun
    _ = ∑' x : V, w x * edgeMeasure π (PercLib.Percolation.Bond.conn o x) :=
          Orchestration.M2.lintegral_tsum_indicator_cluster π o w
    _ = ∑' x : V, ((A : Set V)ᶜ).indicator (fun x =>
          ENNReal.ofReal (q x) * edgeMeasure π (PercLib.Percolation.Bond.conn o x)) x := by
          refine tsum_congr fun x => ?_
          exact (Set.indicator_mul_left (A : Set V)ᶜ (fun x => ENNReal.ofReal (q x))
            (fun x => edgeMeasure π (PercLib.Percolation.Bond.conn o x))).symm
    _ = ∑' x : ↥(A : Set V)ᶜ,
          ENNReal.ofReal (q x) * edgeMeasure π (PercLib.Percolation.Bond.conn o x) := by
          exact (_root_.tsum_subtype (A : Set V)ᶜ (fun x =>
            ENNReal.ofReal (q x) * edgeMeasure π (PercLib.Percolation.Bond.conn o x))).symm

/-- Exact expectation-level split between a finite vertex truncation and its complement. -/
theorem lintegral_sMomentTruncENN_add_spatialMomentOutsideENN
    (π : Sym2 V → unitInterval) (q : V → ℝ) (o : V) (A : Finset V) :
    (∫⁻ ω, sMomentTruncENN q o A ω ∂(edgeMeasure π))
        + (∫⁻ ω, spatialMomentOutsideENN q o A ω ∂(edgeMeasure π))
      = ∫⁻ ω, spatialMomentENN q o ω ∂(edgeMeasure π) := by
  rw [← lintegral_add_left (measurable_sMomentTruncENN q o A)]
  exact lintegral_congr fun ω => sMomentTruncENN_add_spatialMomentOutsideENN q o A ω

/-- Stochastic monotonicity of the exact full spatial moment, proved termwise from increasing
connection events. -/
theorem lintegral_spatialMomentENN_mono_of_le {π κ : Sym2 V → unitInterval}
    (hpq : ∀ e, π e ≤ κ e) (q : V → ℝ) (o : V) :
    (∫⁻ ω, spatialMomentENN q o ω ∂(edgeMeasure π))
      ≤ ∫⁻ ω, spatialMomentENN q o ω ∂(edgeMeasure κ) := by
  rw [lintegral_spatialMomentENN_eq_tsum, lintegral_spatialMomentENN_eq_tsum]
  refine ENNReal.tsum_le_tsum fun x => mul_le_mul_of_nonneg_left ?_ (by exact bot_le)
  exact edgeMeasure_mono_of_le hpq (PercLib.Percolation.Bond.measurableSet_conn o x)
    (Orchestration.M2.isIncreasing_conn o x)

/-- Stochastic monotonicity of every complementary spatial tail. -/
theorem lintegral_spatialMomentOutsideENN_mono_of_le {π κ : Sym2 V → unitInterval}
    (hpq : ∀ e, π e ≤ κ e) (q : V → ℝ) (o : V) (A : Finset V) :
    (∫⁻ ω, spatialMomentOutsideENN q o A ω ∂(edgeMeasure π))
      ≤ ∫⁻ ω, spatialMomentOutsideENN q o A ω ∂(edgeMeasure κ) := by
  rw [lintegral_spatialMomentOutsideENN_eq_tsum, lintegral_spatialMomentOutsideENN_eq_tsum]
  refine ENNReal.tsum_le_tsum fun x => mul_le_mul_of_nonneg_left ?_ (by exact bot_le)
  exact edgeMeasure_mono_of_le hpq (PercLib.Percolation.Bond.measurableSet_conn o x)
    (Orchestration.M2.isIncreasing_conn o x)

/-- Finite extended spatial expectation is the limit of the honest real truncated expectations. -/
theorem tendsto_integral_sMomentTrunc_to_spatialMoment {A : ℕ → Finset V}
    (hAmono : Monotone A) (hA : ∀ x : V, ∃ n, x ∈ A n) {q : V → ℝ} (hq : ∀ x, 0 ≤ q x)
    (o : V) (μ : Measure (Config V)) [IsProbabilityMeasure μ]
    (hfin : (∫⁻ ω, spatialMomentENN q o ω ∂μ) ≠ ⊤) :
    Tendsto (fun n => ∫ ω, sMomentTrunc q o (A n) ω ∂μ) atTop
      (𝓝 ((∫⁻ ω, spatialMomentENN q o ω ∂μ).toReal)) := by
  have hsup := lintegral_spatialMomentENN_eq_iSup hAmono hA hq o μ
  have hmono : Monotone fun n => ENNReal.ofReal (∫ ω, sMomentTrunc q o (A n) ω ∂μ) := by
    intro m n hmn
    refine ENNReal.ofReal_le_ofReal (integral_mono (integrable_sMomentTrunc q o (A m) μ)
      (integrable_sMomentTrunc q o (A n) μ) (fun ω => ?_))
    exact sMomentTrunc_mono hq o (hAmono hmn) ω
  have hlim : Tendsto (fun n => ENNReal.ofReal (∫ ω, sMomentTrunc q o (A n) ω ∂μ)) atTop
      (𝓝 (∫⁻ ω, spatialMomentENN q o ω ∂μ)) := by
    rw [hsup]
    exact tendsto_atTop_iSup hmono
  have hreal := (ENNReal.tendsto_toReal hfin).comp hlim
  refine hreal.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply]
  rw [ENNReal.toReal_ofReal]
  exact integral_nonneg fun ω => sMomentTrunc_nonneg hq o (A n) ω

/-- The real part of the exact spatial observation is integrable whenever its extended moment is
finite, and its Bochner expectation is the real part of that moment. -/
theorem integral_toReal_spatialMomentENN (μ : Measure (Config V)) (q : V → ℝ) (o : V)
    (hfin : (∫⁻ ω, spatialMomentENN q o ω ∂μ) ≠ ⊤) :
    Integrable (fun ω => (spatialMomentENN q o ω).toReal) μ ∧
      (∫ ω, (spatialMomentENN q o ω).toReal ∂μ)
        = (∫⁻ ω, spatialMomentENN q o ω ∂μ).toReal := by
  have hmeas := (measurable_spatialMomentENN q o).aemeasurable (μ := μ)
  exact ⟨integrable_toReal_of_lintegral_ne_top hmeas hfin,
    integral_toReal hmeas (ae_lt_top (measurable_spatialMomentENN q o) hfin)⟩

/-- Real complementary-tail expectations vanish along a monotone vertex exhaustion if the full
moment is finite. -/
theorem tendsto_toReal_lintegral_spatialMomentOutsideENN {A : ℕ → Finset V}
    (hAmono : Monotone A) (hA : ∀ x : V, ∃ n, x ∈ A n) {q : V → ℝ} (hq : ∀ x, 0 ≤ q x)
    (o : V) (π : Sym2 V → unitInterval)
    (hfin : (∫⁻ ω, spatialMomentENN q o ω ∂(edgeMeasure π)) ≠ ⊤) :
    Tendsto (fun n => (∫⁻ ω, spatialMomentOutsideENN q o (A n) ω ∂(edgeMeasure π)).toReal)
      atTop (𝓝 0) := by
  have htailfin : ∀ n, (∫⁻ ω, spatialMomentOutsideENN q o (A n) ω ∂(edgeMeasure π)) ≠ ⊤ := by
    intro n
    exact ne_top_of_le_ne_top hfin (lintegral_mono fun ω =>
      spatialMomentOutsideENN_le q o (A n) ω)
  have htrunc := tendsto_integral_sMomentTrunc_to_spatialMoment hAmono hA hq o (edgeMeasure π) hfin
  have hconst : Tendsto (fun _ : ℕ => (∫⁻ ω, spatialMomentENN q o ω ∂(edgeMeasure π)).toReal)
      atTop (𝓝 ((∫⁻ ω, spatialMomentENN q o ω ∂(edgeMeasure π)).toReal)) := tendsto_const_nhds
  have hdiff : Tendsto (fun n => (∫⁻ ω, spatialMomentENN q o ω ∂(edgeMeasure π)).toReal
      - (∫ ω, sMomentTrunc q o (A n) ω ∂(edgeMeasure π))) atTop (𝓝 0) := by
    simpa only [sub_self] using hconst.sub htrunc
  refine hdiff.congr' (Eventually.of_forall fun n => ?_)
  have hsplit := lintegral_sMomentTruncENN_add_spatialMomentOutsideENN π q o (A n)
  rw [lintegral_sMomentTruncENN_eq hq o (A n) (edgeMeasure π)] at hsplit
  have hreal := congrArg ENNReal.toReal hsplit
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (htailfin n),
    ENNReal.toReal_ofReal (integral_nonneg fun ω => sMomentTrunc_nonneg hq o (A n) ω)] at hreal
  linarith

/-- On a family of edge laws dominated by one law, a finite full moment at the dominating law
makes the real vertex truncations converge uniformly on the whole parameter set. -/
theorem tendstoUniformlyOn_integral_sMomentTrunc {A : ℕ → Finset V}
    (hAmono : Monotone A) (hA : ∀ x : V, ∃ n, x ∈ A n) {q : V → ℝ} (hq : ∀ x, 0 ≤ q x)
    (o : V) (π : ℝ → Sym2 V → unitInterval) (κ : Sym2 V → unitInterval) {I : Set ℝ}
    (hpq : ∀ r ∈ I, ∀ e, π r e ≤ κ e)
    (hfin : (∫⁻ ω, spatialMomentENN q o ω ∂(edgeMeasure κ)) ≠ ⊤) :
    TendstoUniformlyOn
      (fun n r => ∫ ω, sMomentTrunc q o (A n) ω ∂(edgeMeasure (π r)))
      (fun r => (∫⁻ ω, spatialMomentENN q o ω ∂(edgeMeasure (π r))).toReal) atTop I := by
  have hfinr : ∀ r ∈ I, (∫⁻ ω, spatialMomentENN q o ω ∂(edgeMeasure (π r))) ≠ ⊤ :=
    fun r hr => ne_top_of_le_ne_top hfin (lintegral_spatialMomentENN_mono_of_le (hpq r hr) q o)
  have htailκfin : ∀ n, (∫⁻ ω, spatialMomentOutsideENN q o (A n) ω ∂(edgeMeasure κ)) ≠ ⊤ := by
    intro n
    exact ne_top_of_le_ne_top hfin (lintegral_mono fun ω =>
      spatialMomentOutsideENN_le q o (A n) ω)
  have htail0 := tendsto_toReal_lintegral_spatialMomentOutsideENN hAmono hA hq o κ hfin
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_order.1 htail0).2 ε hε] with n hn r hr
  have htailrfin : (∫⁻ ω, spatialMomentOutsideENN q o (A n) ω ∂(edgeMeasure (π r))) ≠ ⊤ :=
    ne_top_of_le_ne_top (hfinr r hr) (lintegral_mono fun ω =>
      spatialMomentOutsideENN_le q o (A n) ω)
  have hsplit := lintegral_sMomentTruncENN_add_spatialMomentOutsideENN (π r) q o (A n)
  rw [lintegral_sMomentTruncENN_eq hq o (A n) (edgeMeasure (π r))] at hsplit
  have hreal := congrArg ENNReal.toReal hsplit
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top htailrfin,
    ENNReal.toReal_ofReal (integral_nonneg fun ω => sMomentTrunc_nonneg hq o (A n) ω)] at hreal
  have hdiff : (∫⁻ ω, spatialMomentENN q o ω ∂(edgeMeasure (π r))).toReal
      - (∫ ω, sMomentTrunc q o (A n) ω ∂(edgeMeasure (π r)))
      = (∫⁻ ω, spatialMomentOutsideENN q o (A n) ω ∂(edgeMeasure (π r))).toReal := by
    linarith
  rw [Real.dist_eq, hdiff, abs_of_nonneg ENNReal.toReal_nonneg]
  have hle := lintegral_spatialMomentOutsideENN_mono_of_le (hpq r hr) q o (A n)
  exact (ENNReal.toReal_mono (htailκfin n) hle).trans_lt hn

end PercLib.CriticalLRP

end
