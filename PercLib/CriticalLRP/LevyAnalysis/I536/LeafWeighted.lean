/-
Integrated from member packet `smx9gn1vj/m4` after coordinator source review
and independent strict compilation. The full member-relative source mapping is
retained in this batch's integration documentation. This is PARTIAL support,
not a FULL numbered-row promotion.
-/
/-
Dominated convergence for the leaf-weighted tree diagrams of Lemma I.5.36 of
Hutchcroft, *Critical long-range percolation I* (arXiv:2508.18807v1, PDF p. 97).

Unlike the box-supported special case in `SourceForm.lean`, the test functional
below is arbitrary and signed. In particular, it may depend only on the leaf
coordinates while the internal vertices remain unweighted. A single integrable
tree diagram dominates all cutoff diagrams. Almost-everywhere convergence of
the kernels is transported through every edge map by the unit-Jacobian chart.

This is an analytic reduction, not a proof of the percolation internal limits or
of the canonical excursion-measure moment formula. For kernels known only to
converge in local `L¹`, the required almost-everywhere convergence is obtained
along subsequences in the usual way.
-/
module
public import PercLib.CriticalLRP.LevyAnalysis.I536.Chart

/-!
# Dominated convergence for leaf-weighted I.5.36 diagrams

An arbitrary signed test functional is permitted, so test functions can occur
only at leaves while internal vertices remain unweighted.
-/

@[expose] public section

namespace UltraM6

open MeasureTheory Filter
open scoped Topology BigOperators

set_option autoImplicit false
set_option linter.style.longLine false

/-- **Dominated tree-diagram limit with an arbitrary signed test functional.**
The map `Φ` can be a product of test functions evaluated only at leaves; there
is no compact-support condition at internal vertices. Almost-everywhere kernel
convergence and one common integrable dominating diagram suffice. -/
theorem tendsto_diagram_of_ae_of_dominating {d k : ℕ} {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (T : TreeShape k)
    (K : ι → Ec d → ℝ) (G H : Ec d → ℝ) (Φ : (Fin k → Ec d) → ℝ)
    (hKmeas : ∀ t, Measurable (K t)) (hΦmeas : Measurable Φ)
    (hbound : ∀ t x, |K t x| ≤ H x) (hH : ∀ x, 0 ≤ H x)
    (hdom : Integrable (fun x : Fin k → Ec d =>
      (∏ i, H (T.chart x i)) * |Φ x|))
    (hpoint : ∀ᵐ x : Ec d ∂volume, Tendsto (fun t => K t x) l (𝓝 (G x))) :
    Tendsto (fun t => ∫ x : Fin k → Ec d,
      (∏ i, K t (T.chart x i)) * Φ x) l
      (𝓝 (∫ x : Fin k → Ec d, (∏ i, G (T.chart x i)) * Φ x)) := by
  classical
  have hFmeas : ∀ t, AEStronglyMeasurable (fun x : Fin k → Ec d =>
      (∏ i, K t (T.chart x i)) * Φ x) volume := by
    intro t
    exact ((Finset.measurable_prod _ (fun i _ =>
      (hKmeas t).comp ((measurable_pi_apply i).comp T.measurable_chart))).mul
        hΦmeas).aestronglyMeasurable
  have hFbound : ∀ t, ∀ᵐ x : Fin k → Ec d ∂volume,
      ‖(∏ i, K t (T.chart x i)) * Φ x‖ ≤
        (∏ i, H (T.chart x i)) * |Φ x| := by
    intro t
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    apply mul_le_mul _ le_rfl (abs_nonneg (Φ x))
      (Finset.prod_nonneg (fun i _ => hH (T.chart x i)))
    exact prod_le_prod_of_nonneg Finset.univ (fun i _ => abs_nonneg (K t (T.chart x i)))
      (fun i _ => hbound t (T.chart x i))
  have hmp : MeasurePreserving (T.chart (d := d)) volume volume :=
    ⟨T.measurable_chart, map_chart_eq T⟩
  have hpoint_chart : ∀ᵐ x : Fin k → Ec d ∂volume, ∀ i,
      Tendsto (fun t => K t (T.chart x i)) l (𝓝 (G (T.chart x i))) := by
    apply Filter.eventually_all.mpr
    intro i
    have hi : ∀ᵐ x : Fin k → Ec d ∂volume,
        Tendsto (fun t => K t (x i)) l (𝓝 (G (x i))) :=
      (Measure.tendsto_eval_ae_ae
        (μ := fun _ : Fin k => (volume : Measure (Ec d))) (i := i)).eventually hpoint
    exact hmp.quasiMeasurePreserving.tendsto_ae hi
  have hlim : ∀ᵐ x : Fin k → Ec d ∂volume,
      Tendsto (fun t => (∏ i, K t (T.chart x i)) * Φ x) l
        (𝓝 ((∏ i, G (T.chart x i)) * Φ x)) := by
    filter_upwards [hpoint_chart] with x hx
    exact (tendsto_finsetProd Finset.univ (fun i _ => hx i)).mul_const (Φ x)
  exact tendsto_integral_filter_of_dominated_convergence
    (fun x : Fin k → Ec d => (∏ i, H (T.chart x i)) * |Φ x|)
    (Filter.Eventually.of_forall hFmeas) (Filter.Eventually.of_forall hFbound) hdom hlim


/-- A finite measure absolutely continuous with respect to `ν` sends a family
of measurable sets whose `ν`-measures tend to zero to sets with the same
property.  This is uniform absolute continuity, proved here through the
integrable real Radon--Nikodym derivative. -/
theorem tendsto_toFinite_of_tendsto_measure {X ι : Type*} [MeasurableSpace X]
    {ν : Measure X} [SigmaFinite ν] {l : Filter ι} {s : ι → Set X}
    (hlim : Tendsto (fun i => ν (s i)) l (𝓝 0)) :
    Tendsto (fun i => ν.toFinite (s i)) l (𝓝 0) := by
  apply (ENNReal.tendsto_toReal_zero_iff (fun i => measure_ne_top _ _)).mp
  have hcomp : Tendsto (ν ∘ s) l (𝓝 0) := by
    change Tendsto (fun i => ν (s i)) l (𝓝 0)
    exact hlim
  have hi := (Measure.integrable_toReal_rnDeriv
    (μ := ν.toFinite) (ν := ν)).tendsto_setIntegral_nhds_zero hcomp
  have heq (i : ι) :
      (∫ x in s i, (ν.toFinite.rnDeriv ν x).toReal ∂ν) =
        (ν.toFinite (s i)).toReal := by
    rw [Measure.setIntegral_toReal_rnDeriv (toFinite_absolutelyContinuous ν) (s i)]
    rfl
  simpa only [heq] using hi

/-- Integral `L¹` convergence implies convergence in measure.  This elementary
formulation is useful on each compact restriction. -/
theorem tendstoInMeasure_of_integral_norm_sub_tendsto'
    {X ι : Type*} [MeasurableSpace X] {ν : Measure X}
    {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → X → ℝ} {g : X → ℝ}
    (hF_int : ∀ᶠ i in l, Integrable (F i) ν) (hg_int : Integrable g ν)
    (hlim : Tendsto (fun i => ∫ x, ‖F i x - g x‖ ∂ν) l (𝓝 0)) :
    TendstoInMeasure ν F l g := by
  let I : ι → ℝ := fun i => ∫ x, ‖F i x - g x‖ ∂ν
  have hdiff : ∀ᶠ i in l, Integrable (F i - g) ν := by
    filter_upwards [hF_int] with i hi
    exact hi.sub hg_int
  apply tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
  have heq : ∀ᶠ i in l, eLpNorm (F i - g) 1 ν = ENNReal.ofReal (I i) := by
    filter_upwards [hdiff] with i hi
    rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hi]
    rfl
  change Tendsto I l (𝓝 0) at hlim
  simpa only [ENNReal.ofReal_zero] using
    (ENNReal.tendsto_ofReal hlim).congr' (heq.mono fun _ h => h.symm)

/-- Convergence in measure on every compact set upgrades to global convergence
in measure for the finite measure `ν.toFinite`, which has the same null sets as
`ν`.  Tightness controls the complement of a suitable compact set, while the
preceding lemma controls its interior. -/
theorem tendstoInMeasure_toFinite_of_compact {X ι : Type*}
    [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [TopologicalSpace.IsCompletelyPseudoMetrizableSpace X] [SecondCountableTopology X]
    [T2Space X]
    {ν : Measure X} [SigmaFinite ν] {l : Filter ι}
    (F : ι → X → ℝ) (G : X → ℝ)
    (hF : ∀ t, Measurable (F t)) (hG : Measurable G)
    (hcompact : ∀ K, IsCompact K → TendstoInMeasure (ν.restrict K) F l G) :
    TendstoInMeasure ν.toFinite F l G := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  let S : ι → Set X := fun t => {x | ε ≤ ‖F t x - G x‖}
  have hS : ∀ t, MeasurableSet (S t) := by
    intro t
    exact measurableSet_le measurable_const ((hF t).sub hG).norm
  change Tendsto (fun t => ν.toFinite (S t)) l (𝓝 0)
  refine ENNReal.tendsto_nhds_zero.mpr fun δ hδ => ?_
  obtain ⟨K, hK, hKtail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ := ν.toFinite)) (δ / 2) (ENNReal.half_pos hδ.ne')
  have hKtail' : ν.toFinite Kᶜ ≤ δ / 2 := hKtail ν.toFinite rfl
  have hlocal : Tendsto (fun t => ν (K ∩ S t)) l (𝓝 0) := by
    have hl := (tendstoInMeasure_iff_norm.mp (hcompact K hK)) ε hε
    change Tendsto (fun t => (ν.restrict K) (S t)) l (𝓝 0) at hl
    have heq : (fun t => (ν.restrict K) (S t)) = (fun t => ν (K ∩ S t)) := by
      funext t
      rw [Measure.restrict_apply (hS t), Set.inter_comm]
    rw [← heq]
    exact hl
  have hto := tendsto_toFinite_of_tendsto_measure (ν := ν)
    (s := fun t => K ∩ S t) hlocal
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hto (δ / 2) (ENNReal.half_pos hδ.ne')]
    with t ht
  calc
    ν.toFinite (S t) ≤ ν.toFinite ((K ∩ S t) ∪ Kᶜ) := by
      apply measure_mono
      intro x hx
      by_cases hxK : x ∈ K
      · exact Or.inl ⟨hxK, hx⟩
      · exact Or.inr hxK
    _ ≤ ν.toFinite (K ∩ S t) + ν.toFinite Kᶜ := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add ht hKtail'
    _ = δ := ENNReal.add_halves δ

/-- **Local-`L¹` tree-diagram limit with arbitrary signed test functional.**
Every compact-local `L¹` hypothesis is the one supplied by I.5.35.  No product
box support is imposed on `Φ`; in particular, internal tree vertices can be
unweighted.  The proof takes an almost-everywhere sub-subsequence along every
subsequence and applies the common dominating tree diagram. -/
theorem tendsto_diagram_of_localL1_of_dominating {d k : ℕ} {l : Filter ℝ}
    [l.IsCountablyGenerated] [l.NeBot] (T : TreeShape k)
    (K : ℝ → Ec d → ℝ) (G H : Ec d → ℝ) (Φ : (Fin k → Ec d) → ℝ)
    (hKmeas : ∀ t, Measurable (K t)) (hGmeas : Measurable G) (hΦmeas : Measurable Φ)
    (hbound : ∀ t x, |K t x| ≤ H x) (hH : ∀ x, 0 ≤ H x)
    (hdom : Integrable (fun x : Fin k → Ec d =>
      (∏ i, H (T.chart x i)) * |Φ x|))
    (hKint : ∀ t C, IsCompact C → IntegrableOn (K t) C)
    (hGint : ∀ C, IsCompact C → IntegrableOn G C)
    (hconv : ∀ C, IsCompact C →
      Tendsto (fun t => ∫ x in C, ‖K t x - G x‖) l (𝓝 0)) :
    Tendsto (fun t => ∫ x : Fin k → Ec d,
      (∏ i, K t (T.chart x i)) * Φ x) l
      (𝓝 (∫ x : Fin k → Ec d, (∏ i, G (T.chart x i)) * Φ x)) := by
  have hmeasure : TendstoInMeasure volume.toFinite K l G := by
    apply tendstoInMeasure_toFinite_of_compact K G hKmeas hGmeas
    intro C hC
    apply tendstoInMeasure_of_integral_norm_sub_tendsto'
      (Filter.Eventually.of_forall (fun t => hKint t C hC)) (hGint C hC)
    exact hconv C hC
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, _hms, hpoint⟩ := (hmeasure.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  have hpoint' : ∀ᵐ x : Ec d ∂volume,
      Tendsto (fun n => K (ns (ms n)) x) atTop (𝓝 (G x)) := by
    rw [ae_toFinite] at hpoint
    simpa only [Function.comp_apply] using hpoint
  exact tendsto_diagram_of_ae_of_dominating T (fun n => K (ns (ms n))) G H Φ
    (fun n => hKmeas (ns (ms n))) hΦmeas (fun n => hbound (ns (ms n))) hH hdom hpoint'


/-- Finite tree-sum form of `tendsto_diagram_of_localL1_of_dominating`.
Each tree admits its own dominating integral; the kernel local-`L¹` input is
shared.  The test functional remains arbitrary and signed. -/
theorem tendsto_finset_diagram_of_localL1_of_dominating {d k : ℕ}
    {l : Filter ℝ} [l.IsCountablyGenerated] [l.NeBot]
    {τ : Type*} [Fintype τ] (Tt : τ → TreeShape k) (c : τ → ℝ)
    (K : ℝ → Ec d → ℝ) (G H : Ec d → ℝ) (Φ : (Fin k → Ec d) → ℝ)
    (hKmeas : ∀ t, Measurable (K t)) (hGmeas : Measurable G) (hΦmeas : Measurable Φ)
    (hbound : ∀ t x, |K t x| ≤ H x) (hH : ∀ x, 0 ≤ H x)
    (hdom : ∀ a, Integrable (fun x : Fin k → Ec d =>
      (∏ i, H ((Tt a).chart x i)) * |Φ x|))
    (hKint : ∀ t C, IsCompact C → IntegrableOn (K t) C)
    (hGint : ∀ C, IsCompact C → IntegrableOn G C)
    (hconv : ∀ C, IsCompact C →
      Tendsto (fun t => ∫ x in C, ‖K t x - G x‖) l (𝓝 0)) :
    Tendsto (fun t => ∑ a, c a * ∫ x : Fin k → Ec d,
      (∏ i, K t ((Tt a).chart x i)) * Φ x) l
      (𝓝 (∑ a, c a * ∫ x : Fin k → Ec d,
        (∏ i, G ((Tt a).chart x i)) * Φ x)) := by
  apply tendsto_finsetSum Finset.univ
  intro a _ha
  exact (tendsto_diagram_of_localL1_of_dominating (Tt a) K G H Φ hKmeas hGmeas hΦmeas
    hbound hH (hdom a) hKint hGint hconv).const_mul (c a)

end UltraM6
