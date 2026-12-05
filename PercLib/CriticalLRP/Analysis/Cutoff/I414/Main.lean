/-
Corollary I.4.14 of arXiv:2508.18807v1 at an arbitrary normalized source model.

The Case-1 normalized first-moment limit is consumed from the independently proved
`PropositionI42Source.caseOne` interface. The other branches use the actual critical
two-point bounds. In particular, no canonical-source witness, stronger Case2HD
premise, critical-tail hypothesis, or first-moment asymptotic premise is added here.
-/
module

public import PercLib.CriticalLRP.Analysis.Cutoff.I42.Cases12
public import PercLib.CriticalLRP.Analysis.Cutoff.I414.PrintedTail
public import PercLib.CriticalLRP.Analysis.Case3Hydro

/-!
# Corollary I.4.14 at an arbitrary normalized source model.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal
open PercLib.CriticalLRP PercLib.CriticalLRP.Percolation
open PercLib.CriticalLRP.Orchestration

namespace CriticalLRPI414

/-- Case 1 of Corollary I.4.14. The normalized first-moment limit is the second
clause of A's arbitrary-source Proposition-I.4.2 interface, not an additional premise. -/
theorem hydro_case1 (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : 3 * M.α < (M.d : ℝ)) : Hydro M := by
  obtain ⟨_hbound, hP, _hHlog⟩ :=
    PercLib.CriticalLRP.PropositionI42Source.caseOne M hd hsub htop
  have hβ : 0 < (M.betaCrit : ℝ) :=
    PercLib.CriticalLRP.PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hc : 0 < M.α / (M.betaCrit : ℝ) := div_pos M.hα hβ
  exact CaseOneTail.hydro_of_firstMoment_asymptotic M M.hα hd hc hP

/-- The literal strong all-natural-`n` cutoff tail in Case 1. The normalized limit
from A gives finiteness at every radius; no finite-window law or `n ≤ m` restriction
is used. The right-hand side retains the printed `sqrt 2 * m / n` prefactor. -/
theorem cutLaw_printed_tail_case1 (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : 3 * M.α < (M.d : ℝ)) (r : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (M.cutLaw r) {ω : Config M.V | (n : ℝ≥0∞) ≤ clusterVol ω (0 : M.V)} ≤
      ENNReal.ofReal ((Real.sqrt 2 * (M.cutMoment 1 r).toReal / n) *
        Real.exp (-((n : ℝ) / (4 * (M.cutMoment 1 r).toReal ^ 2)))) := by
  obtain ⟨_hbound, hP, _hHlog⟩ :=
    PercLib.CriticalLRP.PropositionI42Source.caseOne M hd hsub htop
  have hfin : ∀ s : ℝ, M.cutMoment 1 s ≠ ⊤ :=
    M.cutMoment_one_ne_top_of_asymptotic (c := M.α / (M.betaCrit : ℝ)) hP
  exact CriticalLRPI414Printed.cutLaw_printed_tail M r (hfin r) hn

/-- **Corollary I.4.14, all three source alternatives.** Sharpness and divergence of
the uncut critical mean are the only phase-transition inputs, and are used by the
Case-1 analysis. If HD(2) holds but Case 1 does not, then `6 < d ≤ 3α`, hence `2 < α`;
that remaining HD(2) branch is discharged by its actual critical two-point estimate.
The HD(3) branch uses its actual logarithmically corrected estimate directly. -/
theorem corollary_I_4_14 (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hHD : HD M) : Hydro M := by
  rcases hHD with h1 | h2 | h3
  · exact hydro_case1 M hsub htop h1
  · rcases h2 with ⟨hd6, C, hC, hb⟩
    by_cases hcase : 3 * M.α < (M.d : ℝ)
    · exact hydro_case1 M hsub htop hcase
    · have hdR : (6 : ℝ) < (M.d : ℝ) := by exact_mod_cast hd6
      have hle : (M.d : ℝ) ≤ 3 * M.α := le_of_not_gt hcase
      have hα : 2 < M.α := by linarith
      exact M5.hydro_of_case2 M hd6 hα C hC hb
  · exact M5.hydro_of_case3HD M h3

#print axioms CriticalLRPI414.hydro_case1
#print axioms CriticalLRPI414.cutLaw_printed_tail_case1
#print axioms CriticalLRPI414.corollary_I_4_14

end CriticalLRPI414
