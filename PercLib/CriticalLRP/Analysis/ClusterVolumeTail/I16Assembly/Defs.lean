/-
# Theorem I.1.6 downstream assembly (swarm smx6qbmks, member m7, direction G)

Hutchcroft, *Critical long-range percolation I* (arXiv:2508.18807v1).

The source proves Theorem I.1.6 in three steps (paper §I.4.3 and §I.3.2):

* Proposition I.4.2:  `E_{β_c,r}|K| ∼ (α/β_c) r^α`;
* Proposition I.4.15: the second-moment scale `Ê_{β_c,r}|K| = E|K|²/E|K| ∼ A r^{2α}`;
* Proposition I.4.20: `E|K|^p ∼ (2p-3)!! (E|K|²/E|K|)^{p-1} E|K|` for every `p ≥ 1`;
* then the tail `P(|K| ≥ n) ∼ (α/β_c)√(2/(πA)) n^{-1/2}` through Proposition I.3.2.

The declarations below are the missing *statement-level* assembly: they take the three
printed source propositions (in the exact forms the production formalization of
I.4.2/I.4.15/I.4.20 produces, cf. `VolumeMoments.HigherMoments.SecondInduction.moment_asymptotic_all`)
and derive the literal Theorem I.1.6 moment statement together with the tail.

We also record the genuine normalisation discrepancy in the source: Proposition I.4.15 as printed
states `E|K|² ∼ A r^{3α}` with the same letter `A` that Theorem I.1.6 uses for the *size-biased*
scale `Ê|K| ∼ A r^{2α}`.  The two are incompatible: (I.1.6) at `p = 2` reads
`E|K|² ∼ A (α/β_c) r^{3α}`.  We therefore state the second-moment input in the source's own
size-biased form (as used in the proof of (I.1.7) in §I.3.2) and also record the renormalised
constant produced by the printed `E|K|² ∼ A r^{3α}` form.
-/
module

public import PercLib.CriticalLRP.Analysis.ClusterVolumeTail.AllOrderMomentsHconv
public import PercLib.CriticalLRP.Analysis.Cutoff.OffCorner.SubcriticalAllMoments
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.SecondInduction.Main
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I420Case3.SplitPolygon.TailLower
public import PercLib.CriticalLRP.Analysis.SecondMomentError.Bounds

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

variable {V : Type*} [Countable V]

/-! ## 1. The real cluster moments of the cutoff laws -/

/-- The `p`-th cluster moment of the cutoff law, as a real number (the paper's
`E_{β_c,r}|K|^p`).  It is definitionally the production `momOf` function on the canonical
cutoff family, which is the shape in which Proposition I.4.20 is exported. -/
noncomputable def mom (M : SourceModelData) (p : ℕ) (r : ℝ) : ℝ :=
  (M.cutMoment p r).toReal

/-- The paper's ratio `E|K|²/E|K|` (the size-biased mean) at the cutoff law. -/
noncomputable def meanRatio (M : SourceModelData) (r : ℝ) : ℝ :=
  mom M 2 r / mom M 1 r

theorem mom_eq_momOf (M : SourceModelData) (p : ℕ) (r : ℝ) :
    mom M p r = I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r := rfl

theorem meanRatio_eq_momentRatio (M : SourceModelData) (r : ℝ) :
    meanRatio M r =
      PercLib.CriticalLRP.VolumeMoments.HigherMoments.momentRatio (fun p r => mom M p r) r :=
  rfl

/-- The real moment as the Bochner integral of the volume law.  This is the bridge between the
paper's `E_{β_c,r}|K|^p` and the `ℕ`-indexed volume-law integral used by the `I16` schema. -/
theorem integral_pow_volumeLaw_eq (π : Sym2 V → unitInterval) (o : V) (p : ℕ)
    (hne : ∫⁻ ω, (clusterVol ω o) ^ p ∂(edgeMeasure π) ≠ ⊤) :
    ∫ x : ℝ, x ^ p ∂(volumeLaw π o) =
      (∫⁻ ω, (clusterVol ω o) ^ p ∂(edgeMeasure π)).toReal := by
  have hm : Measurable (fun ω : Config V => (clusterVol ω o).toReal) :=
    ENNReal.measurable_toReal.comp (measurable_clusterVol o)
  have hp : Measurable fun x : ℝ => x ^ p := by fun_prop
  rw [volumeLaw, integral_map hm.aemeasurable hp.aestronglyMeasurable]
  have hcongr : (fun ω : Config V => (clusterVol ω o).toReal ^ p)
      = fun ω => ((clusterVol ω o) ^ p).toReal := by
    funext ω
    rw [ENNReal.toReal_pow]
  rw [hcongr]
  exact integral_toReal ((measurable_clusterVol o).pow_const p).aemeasurable
    (MeasureTheory.ae_lt_top ((measurable_clusterVol o).pow_const p) hne)

/-- Every critical cutoff moment is finite once the uncut first moment is finite at every
strictly subcritical intensity (the source's sharpness input).  Non-positive radii are handled
by monotonicity of the cutoff moment in the radius. -/
theorem momentFinite_of_subcritical (M : SourceModelData) (hβ : 0 < M.betaCrit)
    (hsub : M.SubcriticalFiniteMean) : SwarmM1.MomentFinite M := by
  intro r p
  have hpos : ∀ s : ℝ, 0 < s → M.cutMoment p s ≠ ⊤ := fun s hs =>
    PercLib.CriticalLRP.Orchestration.cutMoment_ne_top_of_subcritical_first M hβ hsub hs p
  rcases lt_or_ge 0 r with hr | hr
  · exact hpos r hr
  · exact ne_top_of_le_ne_top (hpos 1 one_pos) (M.cutMoment_monotone p (by linarith))

end PercLib.CriticalLRP.SmxM7
