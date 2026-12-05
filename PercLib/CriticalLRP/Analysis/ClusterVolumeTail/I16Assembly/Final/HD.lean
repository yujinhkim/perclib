/-
Theorem I.1.6 on the paper's three (HD) alternatives.

This file composes the sharp moment assembly with the completed I.4.2
logarithmic-error producer and Lemma I.4.3's HD-to-triangle adapters.
-/
module

public import PercLib.CriticalLRP.Analysis.ClusterVolumeTail.I16Assembly.Final.Main
public import PercLib.CriticalLRP.Analysis.Cutoff.I42.Capstone.Main

/-! # Theorem I.1.6 at the HD alternatives -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.TheoremI16

open PercLib.CriticalLRP Orchestration

/-- **Theorem I.1.6 and the size-biased limit of Remark I.1.7.**

`hHD` is exactly Definition I.1.3's three-alternative `HD` predicate.  The
external analytic producer `hVolTail` is the source-cited triangle-condition
bound `P_{βc}(|K| ≥ n) ⪯ n⁻¹ᐟ²`; it is used only in HD(2)/(3), is an
up-to-constants uncut envelope rather than the theorem's asymptotic, and is
never assumed in HD(1).  `hsub` and `htop` are the named sharpness and
critical-mean-divergence inputs.  `hfin` is genuine almost-sure finiteness of
the uncut critical cluster (critical extinction), not a consequence claimed
from Burton--Keane uniqueness.

The same positive `A` occurs in the all-order real cutoff-moment asymptotic
(I.1.6) and the uncut volume-tail asymptotic (I.1.7).  The final conjunct is
Remark I.1.7's weak convergence of the actual normalized size-biased cutoff
volume laws to `Qinf = χ²₁`; it is reported here, not promoted as another
source-ledger row. -/
theorem theorem_I_1_6_of_HD (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hfin : ∀ᵐ ω ∂M.criticalLaw, clusterVol ω (0 : M.V) ≠ ⊤)
    (hHD : HD M)
    (hVolTail : TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤ →
      ∃ C : ℝ, 0 ≤ C ∧ M.CriticalVolumeTail C) :
    ∃ A : ℝ, 0 < A ∧
      (∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ => (M.cutMoment p r).toReal /
        I16rhs M A p r) atTop (𝓝 1)) ∧
      (∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ => M.cutMoment p r /
        ENNReal.ofReal (I16rhs M A p r)) atTop (𝓝 1)) ∧
      Tendsto (fun n : ℕ => M.tailProb n /
        (M.α / (M.betaCrit : ℝ) * Real.sqrt (2 / (Real.pi * A)) *
          (1 / Real.sqrt (n : ℝ)))) atTop (𝓝 1) ∧
      Tendsto (SwarmM1.modelSB M
        (SmxM7.momentFinite_of_subcritical M
          (PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop) hsub)) atTop
        (𝓝 (Measure.toProbabilityMeasure PercLib.CriticalLRP.Anchor.Qinf)) := by
  rcases hHD with hcase1 | hcase2 | hcase3
  · exact theorem_I_1_6_of_sharp_alternatives M hsub htop hfin (Or.inl hcase1)
  · have hcase : M.Case2HD := hcase2
    have hTri := M.openTriangleSelf_lt_top_of_case2HD hcase
    have hlogNabla := M.isLogErrorFunction_nablaTail_of_HD_case2_or_case3
      (Or.inl hcase2)
    have hlogH := PropositionI42Source.isLogErrorFunction_p2H_of_triangle_logTail
      M hsub htop hTri hlogNabla
    obtain ⟨C, hC, hTail⟩ := hVolTail hTri
    exact theorem_I_1_6_of_sharp_alternatives M hsub htop hfin
      (Or.inr ⟨hTri, hlogNabla, hlogH.1, C, hC, hTail⟩)
  · have hcase : M.Case3HD := hcase3
    have hTri := M.openTriangleSelf_lt_top_of_case3 hcase
    have hlogNabla := M.isLogErrorFunction_nablaTail_of_HD_case2_or_case3
      (Or.inr hcase3)
    have hlogH := PropositionI42Source.isLogErrorFunction_p2H_of_triangle_logTail
      M hsub htop hTri hlogNabla
    obtain ⟨C, hC, hTail⟩ := hVolTail hTri
    exact theorem_I_1_6_of_sharp_alternatives M hsub htop hfin
      (Or.inr ⟨hTri, hlogNabla, hlogH.1, C, hC, hTail⟩)

end PercLib.CriticalLRP.TheoremI16

set_option linter.hashCommand false
#print axioms PercLib.CriticalLRP.TheoremI16.theorem_I_1_6_of_HD
