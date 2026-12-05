/-
Proposition I.4.20 at its three-alternative, named-input scope.

Only proof assembly appears here.  Case 1 and Case 2 use their completed
source-model capstones.  Case 3 retains the actual finite open triangle, its
vanishing tail, and the source-cited uncut critical volume-tail envelope.
-/
module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I420.CaseTwo.Basic
public import PercLib.CriticalLRP.Analysis.Cutoff.I42.CaseThree.Basic

/-! # Proposition I.4.20 at three named alternatives -/

@[expose] public section

noncomputable section

open Filter Topology

namespace PercLib.CriticalLRP.PropositionI420

open PercLib.CriticalLRP Orchestration
open PercLib.CriticalLRP.VolumeMoments.HigherMoments

/-- **Proposition I.4.20, all three alternatives.**

The common named criticality hypotheses are subcritical finite mean and
divergence of the uncut critical mean.  The alternatives are exactly
`3α < d`, `d = 3α` together with `(Hydro)`, or the triangle-condition package.
As in the accepted I.4.15 assembly, the third package makes the vanishing open
triangle tail and the cited uncut critical `n⁻¹ᐟ²` volume tail explicit.

For every integer `p ≥ 1`, the conclusion is the source's exact
`(2p-3)!! (E|K|²/E|K|)^(p-1) E|K|` ratio-one asymptotic, together with regular
variation of index `(2p-1)α`.  Here `VolumeMoments.M (p-1)` is `(2p-3)!!`, with
`M 0 = M 1 = 1`, and every moment is the real shadow of the actual source cutoff
moment.
-/
theorem propositionI420_of_three_alternatives (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hphase : 3 * M.α < (M.d : ℝ) ∨
      ((M.d : ℝ) = 3 * M.α ∧ Hydro M) ∨
      (TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤ ∧
        Tendsto (fun r : ℝ => (M.nablaTail r).toReal) atTop (𝓝 0) ∧
        ∃ C : ℝ, 0 ≤ C ∧ M.CriticalVolumeTail C)) :
    ∀ p : ℕ, 1 ≤ p →
      Tendsto (fun r => (M.cutMoment p r).toReal /
        ((VolumeMoments.M (p - 1) : ℝ) *
          (((M.cutMoment 2 r).toReal / (M.cutMoment 1 r).toReal) ^ ((p : ℝ) - 1) *
            (M.cutMoment 1 r).toReal)))
        atTop (𝓝 1) ∧
      Analysis.RegularlyVaryingAtTop (fun r => (M.cutMoment p r).toReal)
        ((2 * (p : ℝ) - 1) * M.α) := by
  rcases hphase with hcase1 | hcase2 | hcase3
  · simpa only [M.case1Mom_eq_toReal_cutMoment] using
      CaseTwo.propositionI420_cases12_of_sharpness M hsub htop (Or.inl hcase1)
  · simpa only [M.case1Mom_eq_toReal_cutMoment] using
      CaseTwo.propositionI420_cases12_of_sharpness M hsub htop (Or.inr hcase2)
  · obtain ⟨hTri, hTail, C, hC, hVolTail⟩ := hcase3
    intro p hp
    have h := HigherMomentRusso.case3_moment_asymptotic_all_of_triangleTail
      M hsub htop hTri hTail hC hVolTail p hp
    refine ⟨?_, ?_⟩
    · have hmom := h.1
      have hmom' : Tendsto (fun r => (M.cutMoment p r).toReal /
          mixedMoment p (fun m r => (M.cutMoment m r).toReal) r) atTop (𝓝 1) := by
        simpa only [I420Case3.momOf_cutProb_eq_toReal_cutMoment] using hmom
      refine hmom'.congr' ?_
      filter_upwards with r
      simp only [mixedMoment, momentRatio, dblFact]
      ring
    · simpa only [I420Case3.momOf_cutProb_eq_toReal_cutMoment] using h.2

end PercLib.CriticalLRP.PropositionI420
