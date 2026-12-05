/- Source-model instantiation of higher-moment integrated Russo regularity. -/
module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.Russo.HigherConsumer
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.Russo.Corner

/-!
# Higher-moment integrated Russo analysis: Source.
-/

@[expose] public section

noncomputable section

set_option linter.hashCommand false

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.HigherMomentRusso

open Orchestration

variable (M : SourceModelData)

/-- Every higher cutoff moment is finite from the first-moment asymptotic and
the ordinary tree moment bound. -/
theorem cutMoment_add_two_ne_top_of_firstMoment_asymptotic {A : ℝ} (p : ℕ)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal / (A * r ^ M.α)) atTop (𝓝 1)) :
    ∀ x : ℝ, 0 < x → M.cutMoment (p + 2) x ≠ ⊤ := by
  have h1 : ∀ r : ℝ, M.cutMoment 1 r ≠ ⊤ := M.cutMoment_one_ne_top_of_asymptotic hP
  intro x hx
  exact cutMoment_ne_top_of_one M x (h1 x) (p + 2)

/-- The exact higher-moment regularity package from the source first-moment
asymptotic alone, using the canonical edge exhaustion. -/
theorem exists_momOf_regularity_tail_of_firstMoment_asymptotic {A : ℝ} (p : ℕ) (hp : 1 ≤ p)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal / (A * r ^ M.α)) atTop (𝓝 1)) :
    ∃ R : ℝ, 0 < R ∧ ∀ r₀ : ℝ, R ≤ r₀ → 0 < r₀ →
      Measurable (markedDeriv M p) ∧
        Analysis.AE.AbsolutelyContinuousOnTail
          (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r) r₀ ∧
        ∀ᵐ t ∂(volume.restrict (Set.Ici r₀)),
          HasDerivAt (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r)
            (markedDeriv M p t) t := by
  let := Encodable.ofCountable (Sym2 M.V)
  exact exists_momOf_regularity_tail M p hp
    (cutMoment_add_two_ne_top_of_firstMoment_asymptotic M p hP)
    Percolation.edgeExhaustion Percolation.edgeExhaustion_mono Percolation.edgeExhaustion_cover

/-- Case 2 of the higher-moment induction with all integrated Russo regularity
inputs discharged.  The only retained inputs are the actual first-moment
asymptotic, second-moment regular variation, `d = 3α`, and `(Hydro)`. -/
theorem exists_case2_moment_asymptotic_all_of_russo (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (h2 : Analysis.RegularlyVaryingAtTop
      (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) 2 r) (3 * M.α))
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) :
    ∃ R : ℝ, r₀ ≤ R ∧ 0 < R ∧
      ∀ p : ℕ, 1 ≤ p →
        Tendsto (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r /
          VolumeMoments.HigherMoments.mixedMoment p (fun m r =>
            I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) m r) r)
          atTop (𝓝 1) ∧
        Analysis.RegularlyVaryingAtTop
          (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r)
          ((2 * (p : ℝ) - 1) * M.α) := by
  let := Encodable.ofCountable (Sym2 M.V)
  obtain ⟨R, hR⟩ := Orchestration.Smwyvlg99M1.exists_coeffRHS_bound_of_deriv_decay M
  refine ⟨max R r₀, le_max_right _ _, by positivity, ?_⟩
  have hr₀' : R ≤ max R r₀ := le_max_left _ _
  have hrmax : 0 < max R r₀ := by positivity
  apply Orchestration.case2_moment_asymptotic_all_of_derivative M hP h2 hrmax ?_ ?_ ?_ hd hH
  · intro p hp3
    obtain ⟨Q, hQpos, hQ⟩ := exists_momOf_regularity_tail M p (by omega)
      (cutMoment_add_two_ne_top_of_firstMoment_asymptotic M p hP)
      Percolation.edgeExhaustion Percolation.edgeExhaustion_mono Percolation.edgeExhaustion_cover
    have hmarked := (hQ (max Q (max R r₀)) (le_max_left _ _) (by positivity)).1
    change Measurable (markedDeriv M p)
    exact hmarked
  · rintro p hp3 R' hR'
    obtain ⟨C, hC0, hC⟩ := hR (max R r₀) R' hr₀' hrmax hR'
    have h := (ac_and_ae_cutMomentReal M p (by omega) hrmax hR'
      Percolation.edgeExhaustion Percolation.edgeExhaustion_mono Percolation.edgeExhaustion_cover
      (cutMoment_add_two_ne_top_of_firstMoment_asymptotic M p hP (R' + 1)
        (lt_of_lt_of_le hrmax hR' |>.trans_le (by linarith))) hC0 hC).1
    simpa only [I420Case3.momOf_cutProb_eq_toReal_cutMoment,
      SourceModelData.cutMomentReal] using h
  · intro p hp3
    have hall : ∀ n : ℕ, ∀ᵐ t ∂volume, t ∈ Set.Ioo (max R r₀) (max R r₀ + n) →
        HasDerivAt (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r)
          ((markedDeriv M p) t) t := by
      intro n
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
      have hn : max R r₀ ≤ max R r₀ + (n : ℝ) := by linarith
      obtain ⟨C, hC0, hC⟩ := hR (max R r₀) (max R r₀ + n) hr₀' hrmax hn
      have hae := (ac_and_ae_cutMomentReal M p (by omega) hrmax hn
        Percolation.edgeExhaustion Percolation.edgeExhaustion_mono Percolation.edgeExhaustion_cover
        (cutMoment_add_two_ne_top_of_firstMoment_asymptotic M p hP (max R r₀ + n + 1)
          (by positivity)) hC0 hC).2
      filter_upwards [hae] with t ht hmem
      have hpos : 0 < t := lt_trans hrmax hmem.1
      have hft : M.cutMoment (p + 2) t ≠ ⊤ :=
        cutMoment_add_two_ne_top_of_firstMoment_asymptotic M p hP t hpos
      rw [markedDeriv_eq_rhsScalar M p hpos hft]
      simpa only [I420Case3.momOf_cutProb_eq_toReal_cutMoment,
        SourceModelData.cutMomentReal] using ht hmem
    rw [ae_restrict_iff' measurableSet_Ici]
    have hne : ∀ᵐ t : ℝ, t ≠ max R r₀ := by
      rw [ae_iff]
      simp
    filter_upwards [MeasureTheory.ae_all_iff.mpr hall, hne] with t ht htr hmem
    have hlt : max R r₀ < t := lt_of_le_of_ne hmem (Ne.symm htr)
    obtain ⟨n, hn⟩ := exists_nat_gt (t - max R r₀)
    exact ht n ⟨hlt, by linarith⟩

#print axioms cutMoment_add_two_ne_top_of_firstMoment_asymptotic
#print axioms exists_momOf_regularity_tail_of_firstMoment_asymptotic
#print axioms exists_case2_moment_asymptotic_all_of_russo

end PercLib.CriticalLRP.HigherMomentRusso
