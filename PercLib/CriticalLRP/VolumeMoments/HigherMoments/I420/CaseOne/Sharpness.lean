module
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I420.CaseOne.Main
public import PercLib.CriticalLRP.Analysis.Cutoff.I42.Cases12

/-! # Case-1 higher-moment asymptotics from the named sharpness inputs -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

@[expose] public section

namespace PercLib.CriticalLRP.CaseOne

open Filter Orchestration Topology

/-- Case 1 higher-moment asymptotics after applying the completed Case-1
first-moment producer from Proposition I.4.2. -/
theorem propositionI420_caseOne_of_sharpness (M : SourceModelData)
    (h3α : 3 * M.α < (M.d : ℝ)) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) :
    ∀ p : ℕ, 1 ≤ p →
      Tendsto (fun r => M.case1Mom p r /
        ((VolumeMoments.M (p - 1) : ℝ) *
          ((M.case1Mom 2 r / M.case1Mom 1 r) ^ ((p : ℝ) - 1) * M.case1Mom 1 r)))
        atTop (𝓝 1) ∧
      Analysis.RegularlyVaryingAtTop (fun r => M.case1Mom p r)
        ((2 * (p : ℝ) - 1) * M.α) := by
  obtain ⟨_, hP, hH⟩ := PropositionI42Source.caseOne M h3α hsub htop
  exact propositionI420_caseOne M h3α
    (by simpa only [SourceModelData.cutMassReal] using hP) hH.1

#print axioms propositionI420_caseOne
#print axioms propositionI420_caseOne_of_sharpness

end PercLib.CriticalLRP.CaseOne
