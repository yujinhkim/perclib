module

public import PercLib.CriticalLRP.TreeExpansion.I416.Main
public import PercLib.CriticalLRP.Analysis.SecondMomentCase2.RegularVariation
public import PercLib.CriticalLRP.Analysis.Cutoff.I42.Cases12
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.Russo.Source
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I420.CaseOne.Sharpness

/-!
# Case 2 of Proposition I.4.20 from the completed generalized tree-graph bound

This packet specializes the current general Lemma I.4.16 to the normalized source
cutoff law at `q = 6`, `k = 2`, derives second-moment regular variation, and
feeds the existing all-order Case-2 induction. No diagram or coefficient proof
is repeated here.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.CaseTwo

open Orchestration
open PercLib.CriticalLRP.TreeExpansion

/-- The normalized cutoff instance of Lemma I.4.16 at `p = 6`, `k = 2`.
This is exactly the older named residual `CaseTwo.SixthMomentMixed`, now proved
from the completed general mixed tree-graph inequality. -/
theorem sixthMomentMixed_of_treeGraph (M : SourceModelData) : SixthMomentMixed M := by
  intro r _
  let π := M.cutProb r
  have htrans : ∀ v : M.V, ∃ g : M.V ≃ M.V,
      (∀ e : Sym2 M.V, π (Sym2.map g e) = π e) ∧ g (0 : M.V) = v := by
    intro v
    let g : M.V ≃ M.V := Equiv.addRight v
    refine ⟨g, ?_, ?_⟩
    · intro e
      induction e using Sym2.ind with
      | _ a b =>
          simpa only [Sym2.map_mk, Equiv.coe_addRight, g, π] using
            E1Sign.cutProb_shift_invariant M r v s(a, b)
    · simp [g]
  have h := CompressedAtlas.lintegral_cardFun_pow_le_generalized_of_transitive π
    (E1Sign.cutProb_lt_one M r) (q := 6) (k := 2) (by omega) (by omega)
      (0 : M.V) htrans
  have hfirst : FivePoint.firstMoment π (0 : M.V) = M.cutMoment 1 r := by
    rw [FivePoint.firstMoment, M.cutMoment_eq_lintegral_cardFun r 1 (0 : M.V)]
    simp only [pow_one, π]
  have hsecond : FivePoint.secondMoment π (0 : M.V) = M.cutMoment 2 r := by
    rw [FivePoint.secondMoment, M.cutMoment_eq_lintegral_cardFun r 2 (0 : M.V)]
  rw [hfirst, hsecond, ← M.cutMoment_eq_lintegral_cardFun r 6 (0 : M.V)] at h
  norm_num [VolumeMoments.M] at h
  exact h

/-- Case 2 of Proposition I.4.15 on an arbitrary normalized source model.
The first-moment limit, `d = 3α` and `(Hydro)` suffice: generalized I.4.16
provides the mixed sixth moment and the corner-spanning Russo package provides
compact absolute continuity and the a.e. second-moment derivative on a tail. -/
theorem regularlyVarying_two_of_firstMoment (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) :
    Analysis.RegularlyVaryingAtTop (fun r : ℝ => (M.cutMoment 2 r).toReal)
      (3 * M.α) := by
  obtain ⟨r₁, hAE⟩ :=
    SmwywszgoM5.ac_and_ae_hasDerivAt_toReal_two_of_cornerRadii_tail_no_meas M
  let r₀ := max r₁ 1
  have hr₁ : r₁ ≤ r₀ := le_max_left _ _
  have hr₀ : 0 < r₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have h1 : ∀ r : ℝ, M.cutMoment 1 r ≠ ⊤ :=
    M.cutMoment_one_ne_top_of_asymptotic (c := M.α / (M.betaCrit : ℝ)) hP
  have h2fin : ∀ R : ℝ, r₀ ≤ R → M.cutMoment 2 R ≠ ⊤ := by
    intro R _
    exact cutMoment_ne_top_of_one M R (h1 R) 2
  obtain ⟨hac, hae⟩ := hAE hr₁ hr₀ h2fin
    Percolation.edgeExhaustion Percolation.edgeExhaustion_mono
      Percolation.edgeExhaustion_cover
  have hκ : 0 < M.α / (M.betaCrit : ℝ) :=
    div_pos M.hα (M.betaCrit_pos_of_firstMoment_asymptotic hP)
  have h6 : SixthMomentMixed M := sixthMomentMixed_of_treeGraph M
  have h6ev : ∀ᶠ r : ℝ in atTop,
      M.cutMoment 6 r ≤ (945 : ℝ≥0∞) * (M.cutMoment 2 r) ^ 2 *
        (M.cutMoment 1 r) ^ 5 :=
    (eventually_ge_atTop (0 : ℝ)).mono fun r hr => h6 r hr
  exact M.regularlyVarying_two_of_caseTwo_of_hP M.hα hr₀ hκ hd hac hae hP hH h6ev

/-- **Case 2 of Proposition I.4.20**, for every integer `p ≥ 1`, from the
normalized first-moment limit and the source alternative `d = 3α` with
`(Hydro)`. Second-moment regular variation and all higher-order radial inputs
are derived internally. The conclusion is the paper's exact
double-factorial/moment-ratio display and regular variation of index
`(2p-1)α`. -/
theorem propositionI420_caseTwo (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) :
    ∀ p : ℕ, 1 ≤ p →
      Tendsto (fun r => M.case1Mom p r /
        ((VolumeMoments.M (p - 1) : ℝ) *
          ((M.case1Mom 2 r / M.case1Mom 1 r) ^ ((p : ℝ) - 1) * M.case1Mom 1 r)))
        atTop (𝓝 1) ∧
      Analysis.RegularlyVaryingAtTop (fun r => M.case1Mom p r)
        ((2 * (p : ℝ) - 1) * M.α) := by
  have h2RV := regularlyVarying_two_of_firstMoment M hP hd hH
  have h2 : Analysis.RegularlyVaryingAtTop
      (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) 2 r)
      (3 * M.α) := by
    simpa only [I420Case3.momOf_cutProb_eq_toReal_cutMoment] using h2RV
  obtain ⟨R, _, _, hall⟩ := HigherMomentRusso.exists_case2_moment_asymptotic_all_of_russo
    M hP h2 (r₀ := (1 : ℝ)) zero_lt_one hd hH
  intro p hp
  obtain ⟨hmom, hRV⟩ := hall p hp
  refine ⟨?_, ?_⟩
  · refine hmom.congr' ?_
    filter_upwards with r
    simp only [SourceModelData.case1Mom, VolumeMoments.HigherMoments.mixedMoment,
      VolumeMoments.HigherMoments.momentRatio, VolumeMoments.HigherMoments.dblFact,
      VolumeMoments.M]
    ring
  · simpa only [SourceModelData.case1Mom] using hRV

/-- The Case-2 capstone with the normalized first-moment limit produced by
`PropositionI42Source.caseTwo`. The two named phase-transition inputs remain
explicit here and are not derived from the dimensional alternative. -/
theorem propositionI420_caseTwo_of_sharpness (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) :
    ∀ p : ℕ, 1 ≤ p →
      Tendsto (fun r => M.case1Mom p r /
        ((VolumeMoments.M (p - 1) : ℝ) *
          ((M.case1Mom 2 r / M.case1Mom 1 r) ^ ((p : ℝ) - 1) * M.case1Mom 1 r)))
        atTop (𝓝 1) ∧
      Analysis.RegularlyVaryingAtTop (fun r => M.case1Mom p r)
        ((2 * (p : ℝ) - 1) * M.α) := by
  obtain ⟨_, _, hP⟩ := PropositionI42Source.caseTwo M hsub htop hd hH
  exact propositionI420_caseTwo M hP hd hH

/-- The second-moment regular-variation clause of Proposition I.4.15 in Case 2.
No positive constant power-law limit is asserted: that stronger conclusion is
not part of the paper's `d = 3α` alternative. -/
theorem propositionI415_caseTwo_of_sharpness (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) :
    Analysis.RegularlyVaryingAtTop (fun r : ℝ => (M.cutMoment 2 r).toReal)
      (3 * M.α) := by
  obtain ⟨_, _, hP⟩ := PropositionI42Source.caseTwo M hsub htop hd hH
  exact regularlyVarying_two_of_firstMoment M hP hd hH

/-- Proposition I.4.20 under either its first alternative (`d > 3α`) or its
second alternative (`d = 3α` and `(Hydro)`), with the two named phase inputs
kept explicit. The third, triangle-condition alternative is outside this
packet. -/
theorem propositionI420_cases12_of_sharpness (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hcase : 3 * M.α < (M.d : ℝ) ∨ ((M.d : ℝ) = 3 * M.α ∧ Hydro M)) :
    ∀ p : ℕ, 1 ≤ p →
      Tendsto (fun r => M.case1Mom p r /
        ((VolumeMoments.M (p - 1) : ℝ) *
          ((M.case1Mom 2 r / M.case1Mom 1 r) ^ ((p : ℝ) - 1) * M.case1Mom 1 r)))
        atTop (𝓝 1) ∧
      Analysis.RegularlyVaryingAtTop (fun r => M.case1Mom p r)
        ((2 * (p : ℝ) - 1) * M.α) := by
  rcases hcase with h1 | ⟨hd, hH⟩
  · exact CaseOne.propositionI420_caseOne_of_sharpness M h1 hsub htop
  · exact propositionI420_caseTwo_of_sharpness M hsub htop hd hH


end PercLib.CriticalLRP.CaseTwo
