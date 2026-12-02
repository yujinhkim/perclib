/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

New work in Ultramath `smx5gfhw9`, member `m4`, direction `d8` (G).
Read-only production base: generated evidence commit
`3158e2e82c71ff04252e79ebef7e914f5d7bb76f` (same Lean sources as
`47cd9133991790fc2abc16eb7d473111006d9bca`).
-/
module

public import PercLib.CriticalLRP.MomentMonotonicity.ReducedCoefficients.Main
public import PercLib.CriticalLRP.Analysis.KernelPower.Model
public import PercLib.CriticalLRP.Correlation.I411.DiagramAssembly
public import PercLib.CriticalLRP.CountableProduct.FiniteFirstMoment

/-!
# The supercritical endpoint of the finite-mean intensity set

Source: Hutchcroft, *Critical long-range percolation I*, arXiv:2508.18807v1,
Definition I.1.5 and the sharpness input used in Lemma I.4.9.  The source's
critical parameter is a percolation threshold, not a susceptibility threshold.

For the actual translation-invariant source law, percolation gives divergence
of the expected cluster volume at **every** root.  The existing theorem
`exists_lintegral_clusterVol_law_eq_top_of_betaCrit_lt` proved this at an
existentially quantified root and explicitly left the root-form statement open.
Here `SourceModelData.kernel_shift` transfers that result to the origin, hence
to `SourceModelData.uncutMean`.

The consequences are deliberately scoped:

* a finite origin mean at `β` forces `β ≤ β_c`, provided the percolating set is
  nonempty;
* `finiteMeanIntensities ⊆ Set.Iic β_c`, and its part outside `Set.Iio β_c` is
  contained in `{β_c}`;
* if `SubcriticalFiniteMean` is supplied, the finite-mean set is exactly the
  strictly subcritical interval together with the critical point precisely
  when the critical mean is finite;
* the infimum of the infinite-mean intensities is at most `β_c`, and
  `SubcriticalFiniteMean` is equivalent to equality of these two thresholds.

This is the supercritical half of the first-moment threshold comparison.  It
is **not** a proof of `SubcriticalFiniteMean`: the missing statement is finiteness
at every `β < β_c`, which cannot be inferred from zero percolation probability.
No finite-window model, high-temperature bound, or critical-mean hypothesis is
used.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PercLib.CriticalLRP.Orchestration

open PercLib.CriticalLRP

namespace SourceModelData

variable (M : SourceModelData)

/-- Translation invariance identifies the expected cluster volume at every root
with the named uncut susceptibility at the origin. -/
theorem lintegral_clusterVol_law_eq_uncutMean (β : ℝ≥0) (v : M.V) :
    (∫⁻ ω, clusterVol ω v ∂(M.law β)) = M.uncutMean β := by
  simpa only [SourceModelData.uncutMean, SourceModelData.law] using
    lintegral_clusterVol_eq_origin (KernelPower.kernel_shift M) M.kernel_nonneg β v

/-- **Supercritical divergence at the origin.**  If the model percolates at
some finite intensity, then every intensity strictly above `β_c` has infinite
uncut first moment at the origin (and hence at every root). -/
theorem uncutMean_eq_top_of_betaCrit_lt
    (hne : (criticalBetaSet M.kernel M.kernel_nonneg).Nonempty) {β : ℝ≥0}
    (hβ : M.betaCrit < β) : M.uncutMean β = ⊤ := by
  have hmem : β ∈ criticalBetaSet M.kernel M.kernel_nonneg :=
    mem_of_criticalBeta_lt hne hβ
  rw [mem_criticalBetaSet_iff] at hmem
  by_contra hfin
  have hfin_all : ∀ v : M.V, (∫⁻ ω, clusterVol ω v ∂(M.law β)) < ⊤ := by
    intro v
    rw [M.lintegral_clusterVol_law_eq_uncutMean β v]
    exact lt_top_iff_ne_top.mpr hfin
  have hzero := infiniteClusterProb_eq_zero_of_forall_clusterVol_lintegral_lt_top hfin_all
  rw [hmem] at hzero
  exact one_ne_zero hzero

/-- Finiteness of the uncut mean at the origin forces the intensity to lie at
or below the percolation threshold. -/
theorem le_betaCrit_of_uncutMean_ne_top
    (hne : (criticalBetaSet M.kernel M.kernel_nonneg).Nonempty) {β : ℝ≥0}
    (hfin : M.uncutMean β ≠ ⊤) : β ≤ M.betaCrit := by
  by_contra hle
  exact hfin (M.uncutMean_eq_top_of_betaCrit_lt hne (lt_of_not_ge hle))

/-- The finite-mean intensity set is contained in the closed subcritical
interval.  This is an inclusion, not the missing reverse sharpness theorem. -/
theorem finiteMeanIntensities_subset_Iic
    (hne : (criticalBetaSet M.kernel M.kernel_nonneg).Nonempty) :
    M.finiteMeanIntensities ⊆ Set.Iic M.betaCrit := by
  intro β hβ
  exact M.le_betaCrit_of_uncutMean_ne_top hne hβ

/-- No finite-mean intensity outside the strictly subcritical interval can be
strictly supercritical: only the critical endpoint itself remains possible. -/
theorem finiteMeanIntensities_diff_Iio_subset_singleton
    (hne : (criticalBetaSet M.kernel M.kernel_nonneg).Nonempty) :
    M.finiteMeanIntensities \ Set.Iio M.betaCrit ⊆ {M.betaCrit} := by
  intro β hβ
  have hle : β ≤ M.betaCrit := M.finiteMeanIntensities_subset_Iic hne hβ.1
  have hnlt : ¬ β < M.betaCrit := hβ.2
  exact le_antisymm hle (not_lt.mp hnlt)

/-- `SubcriticalFiniteMean` is precisely the inclusion of the open
subcritical interval in the finite-mean intensity set. -/
theorem subcriticalFiniteMean_iff_Iio_subset :
    M.SubcriticalFiniteMean ↔ Set.Iio M.betaCrit ⊆ M.finiteMeanIntensities := by
  rfl

/-- **Exact endpoint description, conditional on subcritical sharpness.**  The
finite-mean intensities are the strictly subcritical intensities, plus `β_c`
exactly when its uncut mean is finite.  The hypothesis `hsub` is the genuinely
missing source input; this theorem does not manufacture it. -/
theorem finiteMeanIntensities_eq_Iio_or_critical
    (hne : (criticalBetaSet M.kernel M.kernel_nonneg).Nonempty)
    (hsub : M.SubcriticalFiniteMean) :
    M.finiteMeanIntensities =
      {β : ℝ≥0 | β < M.betaCrit ∨ (β = M.betaCrit ∧ M.uncutMean β ≠ ⊤)} := by
  ext β
  constructor
  · intro hfin
    rcases lt_or_eq_of_le (M.le_betaCrit_of_uncutMean_ne_top hne hfin) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, hfin⟩
  · intro hβ
    rcases hβ with hlt | ⟨rfl, hfin⟩
    · exact hsub β hlt
    · exact hfin


/-- The first infinite-mean intensity is at most the percolation threshold.
Strictly supercritical intensities are witnesses, even when the critical mean
itself is finite. -/
theorem sInf_uncutMean_eq_top_le_betaCrit
    (hne : (criticalBetaSet M.kernel M.kernel_nonneg).Nonempty) :
    sInf {β : ℝ≥0 | M.uncutMean β = ⊤} ≤ M.betaCrit := by
  by_contra hnot
  obtain ⟨γ, hγcrit, hγinf⟩ := exists_between (lt_of_not_ge hnot)
  have htop : M.uncutMean γ = ⊤ := M.uncutMean_eq_top_of_betaCrit_lt hne hγcrit
  have hle : sInf {β : ℝ≥0 | M.uncutMean β = ⊤} ≤ γ :=
    csInf_le ⟨0, fun _ _ => zero_le⟩ htop
  exact (not_le_of_gt hγinf) hle

/-- Subcritical finiteness gives the reverse comparison: no infinite mean can
occur strictly below `β_c`. -/
theorem betaCrit_le_sInf_of_subcritical
    (hne : (criticalBetaSet M.kernel M.kernel_nonneg).Nonempty)
    (hsub : M.SubcriticalFiniteMean) :
    M.betaCrit ≤ sInf {β : ℝ≥0 | M.uncutMean β = ⊤} := by
  apply le_csInf
  · refine ⟨M.betaCrit + 1, ?_⟩
    exact M.uncutMean_eq_top_of_betaCrit_lt hne (lt_add_of_pos_right _ zero_lt_one)
  · intro β hβ
    apply le_of_not_gt
    intro hlt
    exact hsub β hlt hβ

/-- **Susceptibility formulation of the missing sharpness theorem.**  Once the
percolating set is nonempty, finite first moments throughout the strictly
subcritical phase are equivalent to coincidence of the first infinite-mean
intensity with the percolation threshold. -/
theorem subcriticalFiniteMean_iff_sInf_uncutMean_eq_top
    (hne : (criticalBetaSet M.kernel M.kernel_nonneg).Nonempty) :
    M.SubcriticalFiniteMean ↔
      sInf {β : ℝ≥0 | M.uncutMean β = ⊤} = M.betaCrit := by
  constructor
  · intro hsub
    exact le_antisymm (M.sInf_uncutMean_eq_top_le_betaCrit hne)
      (M.betaCrit_le_sInf_of_subcritical hne hsub)
  · intro heq β hβ htop
    have hle : sInf {γ : ℝ≥0 | M.uncutMean γ = ⊤} ≤ β :=
      csInf_le ⟨0, fun _ _ => zero_le⟩ htop
    rw [heq] at hle
    exact (not_le_of_gt hβ) hle

end SourceModelData

namespace Witness

/-- The canonical power-law source witness has infinite uncut mean at every
strictly supercritical intensity, whenever its percolating set is nonempty. -/
theorem sourceModelWitness_uncutMean_eq_top_of_betaCrit_lt
    (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α)
    (hne : (criticalBetaSet (sourceModelWitness d hd α hα).kernel
      (sourceModelWitness d hd α hα).kernel_nonneg).Nonempty)
    {β : ℝ≥0} (hβ : (sourceModelWitness d hd α hα).betaCrit < β) :
    (sourceModelWitness d hd α hα).uncutMean β = ⊤ :=
  (sourceModelWitness d hd α hα).uncutMean_eq_top_of_betaCrit_lt hne hβ

end Witness


end PercLib.CriticalLRP.Orchestration

#print axioms
  PercLib.CriticalLRP.Orchestration.SourceModelData.sInf_uncutMean_eq_top_le_betaCrit
#print axioms
  PercLib.CriticalLRP.Orchestration.SourceModelData.betaCrit_le_sInf_of_subcritical
#print axioms
  PercLib.CriticalLRP.Orchestration.SourceModelData.subcriticalFiniteMean_iff_sInf_uncutMean_eq_top

#print axioms
  PercLib.CriticalLRP.Orchestration.SourceModelData.lintegral_clusterVol_law_eq_uncutMean
#print axioms
  PercLib.CriticalLRP.Orchestration.SourceModelData.uncutMean_eq_top_of_betaCrit_lt
#print axioms
  PercLib.CriticalLRP.Orchestration.SourceModelData.le_betaCrit_of_uncutMean_ne_top
#print axioms
  PercLib.CriticalLRP.Orchestration.SourceModelData.finiteMeanIntensities_subset_Iic
#print axioms
  PercLib.CriticalLRP.Orchestration.SourceModelData.finiteMeanIntensities_diff_Iio_subset_singleton
#print axioms
  PercLib.CriticalLRP.Orchestration.SourceModelData.subcriticalFiniteMean_iff_Iio_subset
#print axioms
  PercLib.CriticalLRP.Orchestration.SourceModelData.finiteMeanIntensities_eq_Iio_or_critical
#print axioms
  PercLib.CriticalLRP.Orchestration.Witness.sourceModelWitness_uncutMean_eq_top_of_betaCrit_lt
