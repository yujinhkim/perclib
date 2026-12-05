/- Corrected arbitrary-order compact/tail Russo interface for Lemma I.4.1. -/
module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.Russo.Source
public import PercLib.CriticalLRP.Analysis.Cutoff.I42.Capstone.Main

/-! # Arbitrary-p critical-law compact/tail Russo derivatives. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.hashCommand false

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.LemmaI41Corrected

open Orchestration HigherMomentRusso

/-- On an arbitrary positive compact interval, the genuine real arbitrary-order
cutoff moment is absolutely continuous and has the explicit binomial Russo
derivative almost everywhere.  The first-moment asymptotic is used only to
obtain finite higher moments through the ordinary tree bound. -/
theorem ac_and_ae_toReal_cutMoment_of_firstMoment_asymptotic
    (M : SourceModelData) {A : ℝ}
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal / (A * r ^ M.α))
      atTop (𝓝 1))
    (p : ℕ) (hp : 1 ≤ p) {r₀ R C : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ ≤ R)
    (hC0 : 0 ≤ C) (hC : ∀ r ∈ Set.Icc r₀ R, |M.coeffRHS r| ≤ C) :
    AbsolutelyContinuousOnInterval (fun r => (M.cutMoment p r).toReal) r₀ R ∧
      ∀ᵐ t ∂volume, t ∈ Set.Ioo r₀ R →
        HasDerivAt (fun r => (M.cutMoment p r).toReal)
          (((M.betaCrit : ℝ) * |deriv M.K t|) *
            ∑ ℓ ∈ Finset.range p, ((p.choose ℓ : ℕ) : ℝ) *
              I420Case1.mixedExclR (M.cutProb t) (0 : M.V) (ℓ + 1) (p - ℓ)
                (E1Sign.ballF M t)) t := by
  let := Encodable.ofCountable (Sym2 M.V)
  have hfin : M.cutMoment (p + 2) (R + 1) ≠ ⊤ :=
    cutMoment_add_two_ne_top_of_firstMoment_asymptotic M p hP (R + 1) (by linarith)
  obtain ⟨hac, hae⟩ := ac_and_ae_cutMomentReal M p hp hr₀ hR
    Percolation.edgeExhaustion Percolation.edgeExhaustion_mono
    Percolation.edgeExhaustion_cover hfin hC0 hC
  refine ⟨?_, ?_⟩
  · simpa only [SourceModelData.cutMomentReal] using hac
  · filter_upwards [hae] with t ht hmem
    have htpos : 0 < t := hr₀.trans hmem.1
    have hft : M.cutMoment (p + 2) t ≠ ⊤ :=
      cutMoment_add_two_ne_top_of_firstMoment_asymptotic M p hP t htpos
    have ht' : HasDerivAt (fun r => M.cutMomentReal p r) (markedDeriv M p t) t := by
      rw [markedDeriv_eq_rhsScalar M p htpos hft]
      exact ht hmem
    simpa only [SourceModelData.cutMomentReal, markedDeriv, excludedSumReal] using ht'

/-- The same compact corrected Lemma-I.4.1 interface on a positive tail.  The
returned threshold and all subsequent compact intervals are supplied by the
actual coefficient-bound and exhaustive-window packages. -/
theorem exists_toReal_cutMoment_regularity_tail_of_firstMoment_asymptotic
    (M : SourceModelData) {A : ℝ}
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal / (A * r ^ M.α))
      atTop (𝓝 1))
    (p : ℕ) (hp : 1 ≤ p) :
    ∃ R : ℝ, 0 < R ∧ ∀ r₀ : ℝ, R ≤ r₀ → 0 < r₀ →
      Measurable (markedDeriv M p) ∧
        Analysis.AE.AbsolutelyContinuousOnTail
          (fun r => (M.cutMoment p r).toReal) r₀ ∧
        ∀ᵐ t ∂(volume.restrict (Set.Ici r₀)),
          HasDerivAt (fun r => (M.cutMoment p r).toReal)
            (((M.betaCrit : ℝ) * |deriv M.K t|) *
              ∑ ℓ ∈ Finset.range p, ((p.choose ℓ : ℕ) : ℝ) *
                I420Case1.mixedExclR (M.cutProb t) (0 : M.V) (ℓ + 1) (p - ℓ)
                  (E1Sign.ballF M t)) t := by
  obtain ⟨R, hRpos, htail⟩ :=
    exists_momOf_regularity_tail_of_firstMoment_asymptotic M p hp hP
  refine ⟨R, hRpos, fun r₀ hR₀ hr₀ => ?_⟩
  obtain ⟨hm, hac, hae⟩ := htail r₀ hR₀ hr₀
  refine ⟨hm, ?_, ?_⟩
  · simpa only [I420Case3.momOf_cutProb_eq_toReal_cutMoment,
      SourceModelData.cutMomentReal] using hac
  · simpa only [I420Case3.momOf_cutProb_eq_toReal_cutMoment,
      SourceModelData.cutMomentReal, markedDeriv, excludedSumReal] using hae

/-- Compact corrected Lemma I.4.1 from the visible sharpness, critical
infinite-mean, and phase/triangle-tail inputs of Proposition I.4.2.  The hP
used for higher-moment finiteness is the first component of that proposition;
no Proposition-I.4.20 result is invoked. -/
theorem ac_and_ae_toReal_cutMoment_of_phase_disjunction
    (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hphase : 3 * M.α < (M.d : ℝ) ∨
      (((M.d : ℝ) = 3 * M.α ∧ Hydro M) ∨
        (TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤ ∧
          Tendsto (fun r : ℝ => (M.nablaTail r).toReal) atTop (𝓝 0))))
    (p : ℕ) (hp : 1 ≤ p) {r₀ R C : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ ≤ R)
    (hC0 : 0 ≤ C) (hC : ∀ r ∈ Set.Icc r₀ R, |M.coeffRHS r| ≤ C) :
    AbsolutelyContinuousOnInterval (fun r => (M.cutMoment p r).toReal) r₀ R ∧
      ∀ᵐ t ∂volume, t ∈ Set.Ioo r₀ R →
        HasDerivAt (fun r => (M.cutMoment p r).toReal)
          (((M.betaCrit : ℝ) * |deriv M.K t|) *
            ∑ ℓ ∈ Finset.range p, ((p.choose ℓ : ℕ) : ℝ) *
              I420Case1.mixedExclR (M.cutProb t) (0 : M.V) (ℓ + 1) (p - ℓ)
                (E1Sign.ballF M t)) t := by
  have hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) := by
    simpa only [SourceModelData.cutMassReal] using
      (PropositionI42Source.propositionI42_of_phase_disjunction M hsub htop hphase).1
  exact ac_and_ae_toReal_cutMoment_of_firstMoment_asymptotic M hP p hp hr₀ hR hC0 hC

/-- Tail version of the phase-input wrapper, retaining exactly the same visible
phase disjunction as the source Proposition-I.4.2 capstone. -/
theorem exists_toReal_cutMoment_regularity_tail_of_phase_disjunction
    (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hphase : 3 * M.α < (M.d : ℝ) ∨
      (((M.d : ℝ) = 3 * M.α ∧ Hydro M) ∨
        (TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤ ∧
          Tendsto (fun r : ℝ => (M.nablaTail r).toReal) atTop (𝓝 0))))
    (p : ℕ) (hp : 1 ≤ p) :
    ∃ R : ℝ, 0 < R ∧ ∀ r₀ : ℝ, R ≤ r₀ → 0 < r₀ →
      Measurable (markedDeriv M p) ∧
        Analysis.AE.AbsolutelyContinuousOnTail
          (fun r => (M.cutMoment p r).toReal) r₀ ∧
        ∀ᵐ t ∂(volume.restrict (Set.Ici r₀)),
          HasDerivAt (fun r => (M.cutMoment p r).toReal)
            (((M.betaCrit : ℝ) * |deriv M.K t|) *
              ∑ ℓ ∈ Finset.range p, ((p.choose ℓ : ℕ) : ℝ) *
                I420Case1.mixedExclR (M.cutProb t) (0 : M.V) (ℓ + 1) (p - ℓ)
                  (E1Sign.ballF M t)) t := by
  have hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) := by
    simpa only [SourceModelData.cutMassReal] using
      (PropositionI42Source.propositionI42_of_phase_disjunction M hsub htop hphase).1
  exact exists_toReal_cutMoment_regularity_tail_of_firstMoment_asymptotic M hP p hp

#check ac_and_ae_toReal_cutMoment_of_firstMoment_asymptotic
#check exists_toReal_cutMoment_regularity_tail_of_firstMoment_asymptotic
#check ac_and_ae_toReal_cutMoment_of_phase_disjunction
#check exists_toReal_cutMoment_regularity_tail_of_phase_disjunction
#print axioms ac_and_ae_toReal_cutMoment_of_firstMoment_asymptotic
#print axioms exists_toReal_cutMoment_regularity_tail_of_firstMoment_asymptotic
#print axioms ac_and_ae_toReal_cutMoment_of_phase_disjunction
#print axioms exists_toReal_cutMoment_regularity_tail_of_phase_disjunction

end PercLib.CriticalLRP.LemmaI41Corrected
