/-
New work in Ultramath `smx57g043`, member `m3`, direction `d7`.
Read-only production base: commit `b56e2c8f51c01699db9fc84218e96eda518fb256`.
Source: Hutchcroft, arXiv:2508.18807v1, Proposition I.4.2 and Lemma I.4.3.
-/

module

public import PercLib.CriticalLRP.Analysis.Cutoff.PowerLawI42
public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.Case2Seven.Main

/-!
# Case-2 triangle inputs for the canonical first-moment asymptotic

The literal second `(HD)` disjunct already determines the two open-triangle inputs of
the triangle-route first-moment theorem: finiteness of the diagonal open triangle and
vanishing of its normalized-source radial tail.  We prove those two implications and
then specialize the canonical exact-power-law theorem.

The hypotheses `SubcriticalFiniteMean` and `uncutMean βc = ⊤` remain explicit.  They are
not derived from high-temperature estimates, from `Case2HD`, or from the conclusion.
No assertion is made that those two critical inputs hold for an arbitrary source model.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.Orchestration.SourceModelData

open PercLib.CriticalLRP Orchestration BallAverage PivotFlux CutoffDefect

/-- The second `(HD)` disjunct gives the literal uncut triangle condition. -/
theorem openTriangleSelf_lt_top_of_case2HD (M : SourceModelData)
    (hcase : M.Case2HD) :
    TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤ := by
  obtain ⟨C, hC, hHD⟩ :=
    M.exists_one_le_twoPoint_bound_of_case2HD hcase
  have hd6 : 6 < M.d := hcase.1
  have hC' : 1 ≤ C * CriticalLRPConv.srcLowerUnit M.S ^
      (-((M.d : ℝ) - 2)) := by
    have hpow := M.one_le_srcLowerUnit_rpow (show 2 < M.d by omega)
    nlinarith
  exact lt_top_iff_ne_top.mpr
    (Orchestration.HD.openTriangle_ne_top M.kernel_shift hcase.1 hC'
      (M.HD_to_supNorm hcase.1 hC hHD) 0)

/-- The second `(HD)` disjunct gives the exact radial-tail limit used in
`PowerLawI42`, not merely a real-valued shadow of an extended-real limit. -/
theorem tendsto_nablaSup_zero_of_case2HD (M : SourceModelData)
    (hcase : M.Case2HD) :
    Tendsto (fun r : ℝ => nablaSup M (openTriangleNabla M) r) atTop (𝓝 0) := by
  obtain ⟨C, hC, hHD⟩ :=
    M.exists_one_le_twoPoint_bound_of_case2HD hcase
  have htail := M.tendsto_nablaTail_zero_of_HD_case2 hcase.1 hC hHD
  simpa only [CutoffDefect.nablaSup_eq_nablaTail] using htail

/-- The two structural consequences of Case 2 used by the triangle route. -/
theorem case2HD_triangle_inputs (M : SourceModelData) (hcase : M.Case2HD) :
    TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤ ∧
      Tendsto (fun r : ℝ => nablaSup M (openTriangleNabla M) r) atTop (𝓝 0) :=
  ⟨M.openTriangleSelf_lt_top_of_case2HD hcase,
    M.tendsto_nablaSup_zero_of_case2HD hcase⟩

end PercLib.CriticalLRP.Orchestration.SourceModelData

namespace PercLib.CriticalLRP.PowerLawI42

open Orchestration BallAverage PivotFlux CutoffDefect

/-- **Canonical Proposition I.4.2, triangle route under literal Case 2 HD.**
The former triangle-condition and tail-decay premises are proved from `Case2HD`.
Only the named critical sharpness and critical-mean divergence inputs remain. -/
theorem sourceModelWitness_first_moment_asymptotic_of_case2HD_sharpness
    (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsub : (Witness.sourceModelWitness d hd α hα).SubcriticalFiniteMean)
    (htop : (Witness.sourceModelWitness d hd α hα).uncutMean
      (Witness.sourceModelWitness d hd α hα).betaCrit = ⊤)
    (hcase : (Witness.sourceModelWitness d hd α hα).Case2HD) :
    Tendsto (fun r => ((Witness.sourceModelWitness d hd α hα).cutMassAt r 0).toReal /
      (α / ((Witness.sourceModelWitness d hd α hα).betaCrit : ℝ) * r ^ α))
      atTop (𝓝 1) := by
  let M := Witness.sourceModelWitness d hd α hα
  change Tendsto (fun r => (M.cutMassAt r 0).toReal /
    (M.α / (M.betaCrit : ℝ) * r ^ M.α)) atTop (𝓝 1)
  exact sourceModelWitness_first_moment_asymptotic_of_sharpness_triangle
    d hd α hα hr₀ hsub htop
    (M.openTriangleSelf_lt_top_of_case2HD hcase)
    (M.tendsto_nablaSup_zero_of_case2HD hcase)

/-- The same canonical asymptotic in the `cutMoment 1` spelling consumed by the
optimized dimension-seven weighted-triangle theorem. -/
theorem sourceModelWitness_cutMoment_asymptotic_of_case2HD_sharpness
    (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsub : (Witness.sourceModelWitness d hd α hα).SubcriticalFiniteMean)
    (htop : (Witness.sourceModelWitness d hd α hα).uncutMean
      (Witness.sourceModelWitness d hd α hα).betaCrit = ⊤)
    (hcase : (Witness.sourceModelWitness d hd α hα).Case2HD) :
    Tendsto (fun r : ℝ =>
      ((Witness.sourceModelWitness d hd α hα).cutMoment 1 r).toReal /
      (α / ((Witness.sourceModelWitness d hd α hα).betaCrit : ℝ) * r ^ α))
      atTop (𝓝 1) := by
  have hP := sourceModelWitness_first_moment_asymptotic_of_case2HD_sharpness
    d hd α hα hr₀ hsub htop hcase
  simpa only [SourceModelData.cutMassAt_zero_eq_cutMoment] using hP

#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.openTriangleSelf_lt_top_of_case2HD
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.tendsto_nablaSup_zero_of_case2HD
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.case2HD_triangle_inputs
#print axioms sourceModelWitness_first_moment_asymptotic_of_case2HD_sharpness
#print axioms sourceModelWitness_cutMoment_asymptotic_of_case2HD_sharpness

end PercLib.CriticalLRP.PowerLawI42
