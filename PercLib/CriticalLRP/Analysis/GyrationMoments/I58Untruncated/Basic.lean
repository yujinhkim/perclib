module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58Untruncated.Defs.Basic
public import PercLib.CriticalLRP.Analysis.Cutoff.IntegralFluxInterchange
public import PercLib.CriticalLRP.Analysis.Cutoff.SecondMoment.WindowExchange.Main
public import PercLib.CriticalLRP.RussoInf.FluxTruncation.Main

/-!
# The untruncated spatial-moment handoff for Lemma I.5.8

The finite truncations are production's `sMomentTrunc`; the limiting expectation is the exact
`spatialMomentENN`, viewed in `ℝ` only after a finite-moment hypothesis.  Complementary tails
are controlled at a common right endpoint.  Nonnegative truncated fluxes increase with the
vertex truncation, so the integrated Russo identities pass to the limit by Tonelli.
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

/-- A nonnegative truncated spatial moment increases with the configuration. -/
theorem sMomentTrunc_mono_config {q : V → ℝ} (hq : ∀ x, 0 ≤ q x) (o : V) (A : Finset V)
    {ω η : Config V} (hωη : ω ⊆ η) :
    sMomentTrunc q o A ω ≤ sMomentTrunc q o A η := by
  unfold sMomentTrunc
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ cluster ω o
  · have hx' : x ∈ cluster η o := cluster_mono hωη o hx
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
  · rw [Set.indicator_of_notMem hx]
    exact Set.indicator_nonneg (fun y _ => hq y) x

/-- The extra flip increment obtained by enlarging `A` to `B` is the flip increment of the
finite sum over `B \ A`; in particular, it is nonnegative for nonnegative weights. -/
theorem flipDiff_sMomentTrunc_mono {q : V → ℝ} (hq : ∀ x, 0 ≤ q x) (o : V)
    {A B : Finset V} (hAB : A ⊆ B) (e : Sym2 V) (ω : Config V) :
    flipDiff (sMomentTrunc q o A) e ω ≤ flipDiff (sMomentTrunc q o B) e ω := by
  let t : Config V → ℝ := fun ξ => ∑ x ∈ B \ A, (cluster ξ o).indicator q x
  have hdecomp (ξ : Config V) : sMomentTrunc q o B ξ = sMomentTrunc q o A ξ + t ξ := by
    unfold sMomentTrunc t
    rw [← Finset.sum_sdiff hAB]
    exact add_comm _ _
  have ht : t (ω ∪ {e}) - t (ω \ {e}) ≥ 0 := by
    unfold t
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun x _ => ?_
    by_cases hx : x ∈ cluster (ω \ {e}) o
    · have hx' : x ∈ cluster (ω ∪ {e}) o :=
        cluster_mono (fun y hy => Set.mem_union_left _ hy.1) o hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx', sub_self]
    · rw [Set.indicator_of_notMem hx, sub_zero]
      exact Set.indicator_nonneg (fun y _ => hq y) x
  rw [Orchestration.flipDiff_eq_union_sdiff, Orchestration.flipDiff_eq_union_sdiff,
    hdecomp, hdecomp]
  linarith

/-- Nonnegative truncated spatial moments have nonnegative pivotal flux. -/
theorem pivotalFlux_sMomentTrunc_nonneg {q : V → ℝ} (hq : ∀ x, 0 ≤ q x) (o : V)
    (A : Finset V) (μ : Measure (Config V)) [IsProbabilityMeasure μ] (e : Sym2 V) :
    0 ≤ pivotalFlux μ (sMomentTrunc q o A) e := by
  unfold pivotalFlux
  refine integral_nonneg fun ω => ?_
  rw [Orchestration.flipDiff_eq_union_sdiff]
  exact sub_nonneg.mpr (sMomentTrunc_mono_config hq o A (fun y hy => Set.mem_union_left _ hy.1))

/-- Pivotal fluxes of nonnegative truncated spatial moments increase with the vertex set. -/
theorem pivotalFlux_sMomentTrunc_mono {q : V → ℝ} (hq : ∀ x, 0 ≤ q x) (o : V)
    {A B : Finset V} (hAB : A ⊆ B) (μ : Measure (Config V)) [IsProbabilityMeasure μ]
    (e : Sym2 V) :
    pivotalFlux μ (sMomentTrunc q o A) e ≤ pivotalFlux μ (sMomentTrunc q o B) e := by
  have hflip := flipDiff_sMomentTrunc_mono (o := o) hq hAB e
  have hIntA : Integrable (flipDiff (sMomentTrunc q o A) e) μ := by
    refine Integrable.of_bound ?_ (2 * ∑ x ∈ A, |q x|) ?_
    · exact (Orchestration.measurable_flipDiff (measurable_sMomentTrunc q o A) e).aestronglyMeasurable
    · filter_upwards with ω
      rw [Real.norm_eq_abs]
      exact abs_flipDiff_le_sup (abs_sMomentTrunc_le q o A) e ω
  have hIntB : Integrable (flipDiff (sMomentTrunc q o B) e) μ := by
    refine Integrable.of_bound ?_ (2 * ∑ x ∈ B, |q x|) ?_
    · exact (Orchestration.measurable_flipDiff (measurable_sMomentTrunc q o B) e).aestronglyMeasurable
    · filter_upwards with ω
      rw [Real.norm_eq_abs]
      exact abs_flipDiff_le_sup (abs_sMomentTrunc_le q o B) e ω
  exact integral_mono hIntA hIntB hflip

/-- Exact split of the full extended-nonnegative spatial moment into a finite vertex truncation
and its complementary tail. -/
theorem sMomentTruncENN_add_spatialMomentOutsideENN (q : V → ℝ) (o : V) (A : Finset V)
    (ω : Config V) :
    sMomentTruncENN q o A ω + spatialMomentOutsideENN q o A ω = spatialMomentENN q o ω := by
  exact ENNReal.sum_add_tsum_compl A fun x => (cluster ω o).indicator (fun x => ENNReal.ofReal (q x)) x

/-- The complementary spatial tail is bounded by the full spatial moment. -/
theorem spatialMomentOutsideENN_le (q : V → ℝ) (o : V) (A : Finset V) (ω : Config V) :
    spatialMomentOutsideENN q o A ω ≤ spatialMomentENN q o ω := by
  rw [← sMomentTruncENN_add_spatialMomentOutsideENN q o A ω]
  exact le_add_left le_rfl

/-- Measurability of the exact full spatial moment, proved as a countable sum of measurable
cluster indicators. -/
theorem measurable_spatialMomentENN (q : V → ℝ) (o : V) : Measurable (spatialMomentENN q o) := by
  unfold spatialMomentENN
  refine Measurable.tsum fun x => ?_
  exact Measurable.indicator measurable_const (measurableSet_cluster_mem o x)

/-- Measurability of a complementary spatial tail. -/
theorem measurable_spatialMomentOutsideENN (q : V → ℝ) (o : V) (A : Finset V) :
    Measurable (spatialMomentOutsideENN q o A) := by
  unfold spatialMomentOutsideENN
  refine Measurable.tsum fun x => ?_
  exact Measurable.indicator measurable_const (measurableSet_cluster_mem o x)

end PercLib.CriticalLRP

end
