/-
# The restoration estimate (I.3.5) at the source model, derived

Hutchcroft, *Critical long-range percolation I* (arXiv:2508.18807v1), display (I.3.5) is the
restoration estimate used in the proof of Proposition I.3.2 (and hence in the deduction of
(I.1.7)):

  `P_{β_c,r,h}(0 ↔ G) ≤ P_{β_c,∞,h}(0 ↔ G) ≤ P_{β_c,r,h}(0 ↔ G)
     + C r^{-α} E_{β_c,r}[|K| e^{-h|K|}] P_{β_c,∞,h}(0 ↔ G)`.

In Laplace-defect form this is the `hI35` hypothesis of
`SwarmM1.model_tendsto_tail_I17_of_I16`.  Here it is *proved* from the completed I.3.1
restoration machinery:

* `I31.ghostHits_le_add_of_degree_real` — the sharp restoration inequality,
* `I31.exists_source_restoredDegree` — the restored degree of the source cutoff law is
  `O(r^{-α})` uniformly in the vertex,
* `I31.ghostHits_le_origin` — translation invariance makes root-maximality automatic,
* `lapDefect_volumeLaw_eq_ghostHits` — the Laplace defect of the volume law is the ghost-hit
  probability,
* monotonicity of ghost hits in the edge law (`ghostHits_mono`, proved here).

The only inputs are the phase-transition ones: `β_c > 0`, the sharpness input
`SubcriticalFiniteMean` (to make the cutoff cluster a.s. finite), and a.s. finiteness of the
critical cluster.
-/
module

public import PercLib.CriticalLRP.Analysis.ClusterVolumeTail.I16Assembly.Defs
public import PercLib.CriticalLRP.Analysis.I31.Main
public import PercLib.CriticalLRP.Analysis.VolumeLaw
public import PercLib.CriticalLRP.CountableProduct.Marks
public import PercLib.CriticalLRP.Analysis.Cutoff.SecondMoment.Transport.ToReal

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.SmxM7

open PercLib.CriticalLRP
open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.I17

/-- Ghost-hit probabilities are monotone in the edge law (`ghostHits` is the product-measure
probability of `GhostConnected`). -/
theorem ghostHits_mono {V : Type*} [Countable V] {π ρ : Sym2 V → unitInterval}
    (h : ∀ e, ρ e ≤ π e) (h' : ℝ≥0) (o : V) : ghostHits ρ h' o ≤ ghostHits π h' o :=
  ghost_prob_mono h h' o

/-- The source cutoff edge law is pointwise dominated by the critical (uncut) edge law. -/
theorem cutProb_le_critProb (M : SourceModelData) (r : ℝ) (e : Sym2 M.V) :
    M.cutProb r e ≤ critProb M e :=
  M.bernoulliEdgeProb_mono_kernel (M.cutKernel_nonneg r) M.kernel_nonneg
    (fun e => M.cutKernel_le_uncut r e) e

/-- The critical (uncut) edge law is translation invariant. -/
theorem critProb_shift (M : SourceModelData) (a : M.V) (e : Sym2 M.V) :
    critProb M (Sym2.map (fun x => x + a) e) = critProb M e :=
  bernoulliEdgeProb_shift (fun a e => M.kernel_shift a e) M.kernel_nonneg M.betaCrit a e

/-- Root maximality of ghost hits at the critical (uncut) edge law. -/
theorem critProb_ghostHits_le_origin (M : SourceModelData) (h' : ℝ≥0) (y : M.V) :
    ghostHits (critProb M) h' y ≤ ghostHits (critProb M) h' (0 : M.V) :=
  Analysis.I31.ghostHits_le_origin (critProb M) (fun a e => critProb_shift M a e) h' y

/-- **The restoration estimate (I.3.5) in Laplace-defect form, at the source model.** -/
theorem exists_restoration_I35 (M : SourceModelData) (hβ : 0 < M.betaCrit)
    (hsub : M.SubcriticalFiniteMean)
    (hfin : ∀ᵐ ω ∂M.criticalLaw, clusterVol ω (0 : M.V) ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in atTop, ∀ h' > 0,
      Analysis.I32.lapDefect (volumeLaw (M.cutProb r) (0 : M.V)) h'
          ≤ Analysis.I32.lapDefect (volumeLaw (critProb M) (0 : M.V)) h' ∧
      Analysis.I32.lapDefect (volumeLaw (critProb M) (0 : M.V)) h'
          ≤ Analysis.I32.lapDefect (volumeLaw (M.cutProb r) (0 : M.V)) h' +
            C * r ^ (-M.α) *
              (∫ x, x * Real.exp (-(h' * x)) ∂(volumeLaw (M.cutProb r) (0 : M.V))) *
              Analysis.I32.lapDefect (volumeLaw (critProb M) (0 : M.V)) h' := by
  obtain ⟨C, hCpos, hD⟩ := Analysis.I31.exists_source_restoredDegree M
  refine ⟨C, hCpos, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  -- finiteness of the cutoff cluster volume
  have hneEdge : (∫⁻ ω, clusterVol ω (0 : M.V) ∂edgeMeasure (M.cutProb r)) ≠ ⊤ := by
    rw [← M.cutLaw_eq_edgeMeasure]
    simpa only [SourceModelData.cutMoment, pow_one] using
      (PercLib.CriticalLRP.Orchestration.cutMoment_ne_top_of_subcritical_first
        M hβ hsub hrpos 1)
  have hfinCut : ∀ᵐ ω ∂edgeMeasure (M.cutProb r), clusterVol ω (0 : M.V) ≠ ⊤ := by
    filter_upwards [MeasureTheory.ae_lt_top (measurable_clusterVol (0 : M.V)) hneEdge]
      with ω hω
    exact hω.ne
  have hfinFull : ∀ᵐ ω ∂edgeMeasure (critProb M), clusterVol ω (0 : M.V) ≠ ⊤ := hfin
  -- integrability of the weighted volume on the cutoff law
  have hInt : Integrable (fun ω : Config M.V => (clusterVol ω (0 : M.V)).toReal)
      (edgeMeasure (M.cutProb r)) :=
    integrable_toReal_of_lintegral_ne_top (measurable_clusterVol (0 : M.V)).aemeasurable hneEdge
  intro h' hh'
  let hn : ℝ≥0 := ⟨h', hh'.le⟩
  have hnval : (hn : ℝ) = h' := rfl
  have hhn : 0 < hn := hh'
  have hmcl : Measurable fun ω : Config M.V => (clusterVol ω (0 : M.V)).toReal :=
    ENNReal.measurable_toReal.comp (measurable_clusterVol (0 : M.V))
  have hlapCut : Analysis.I32.lapDefect (volumeLaw (M.cutProb r) (0 : M.V)) h' =
      (ghostHits (M.cutProb r) hn (0 : M.V)).toReal := by
    rw [← hnval]
    exact lapDefect_volumeLaw_eq_ghostHits (M.cutProb r) hn hhn (0 : M.V) hfinCut
  have hlapFull : Analysis.I32.lapDefect (volumeLaw (critProb M) (0 : M.V)) h' =
      (ghostHits (critProb M) hn (0 : M.V)).toReal := by
    rw [← hnval]
    exact lapDefect_volumeLaw_eq_ghostHits (critProb M) hn hhn (0 : M.V) hfinFull
  have hintρ : Integrable (fun ω : Config M.V =>
      (clusterVol ω (0 : M.V)).toReal * Real.exp (-(hn : ℝ) * (clusterVol ω (0 : M.V)).toReal))
      (edgeMeasure (M.cutProb r)) := by
    have harg : Measurable fun ω : Config M.V =>
        (-(hn : ℝ) * (clusterVol ω (0 : M.V)).toReal) := hmcl.const_mul (-(hn : ℝ))
    have hexpm : Measurable fun ω : Config M.V =>
        Real.exp (-(hn : ℝ) * (clusterVol ω (0 : M.V)).toReal) :=
      Real.measurable_exp.comp harg
    refine hInt.mono' (hmcl.aestronglyMeasurable.mul hexpm.aestronglyMeasurable) ?_
    filter_upwards with ω
    have hx : 0 ≤ (clusterVol ω (0 : M.V)).toReal := ENNReal.toReal_nonneg
    have hexp1 : Real.exp (-(hn : ℝ) * (clusterVol ω (0 : M.V)).toReal) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have h0 : -(↑hn * (clusterVol ω (0 : M.V)).toReal) ≤ 0 :=
        neg_nonpos.2 (mul_nonneg (NNReal.coe_nonneg hn) hx)
      simpa only [neg_mul] using h0
    calc ‖(clusterVol ω (0 : M.V)).toReal *
            Real.exp (-(hn : ℝ) * (clusterVol ω (0 : M.V)).toReal)‖
        = (clusterVol ω (0 : M.V)).toReal *
            Real.exp (-(hn : ℝ) * (clusterVol ω (0 : M.V)).toReal) := by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx (Real.exp_pos _).le)]
      _ ≤ (clusterVol ω (0 : M.V)).toReal * 1 := by
          exact mul_le_mul_of_nonneg_left hexp1 hx
      _ = (clusterVol ω (0 : M.V)).toReal := mul_one _
  constructor
  · rw [hlapCut, hlapFull]
    have hne : ghostHits (critProb M) hn (0 : M.V) ≠ ⊤ := by
      unfold ghostHits
      exact measure_ne_top _ _
    exact ENNReal.toReal_mono hne
      (ghostHits_mono (fun e => cutProb_le_critProb M r e) hn (0 : M.V))
  · rw [hlapCut, hlapFull, ← hnval]
    have hmain := Analysis.I31.ghostHits_le_add_of_degree_real (critProb M) (M.cutProb r)
      (fun e => cutProb_le_critProb M r e) (0 : M.V) hhn hrpos hCpos.le M.hα.le hfinCut
      hintρ (hD r hr) (fun y => critProb_ghostHits_le_origin M hn y)
    simpa only [neg_mul] using hmain

end PercLib.CriticalLRP.SmxM7

#print axioms PercLib.CriticalLRP.SmxM7.ghostHits_mono
#print axioms PercLib.CriticalLRP.SmxM7.cutProb_le_critProb
#print axioms PercLib.CriticalLRP.SmxM7.critProb_shift
#print axioms PercLib.CriticalLRP.SmxM7.critProb_ghostHits_le_origin
#print axioms PercLib.CriticalLRP.SmxM7.exists_restoration_I35
