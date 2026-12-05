/-
Integrated from `.ultramath/smx9el7t1/m7/Final.lean` after
independent strict coordinator compilation at base
02feb43807cc159ad3ae2fb37bae8b8dfab7a480; these are reviewed I.1.15 components.
-/
module

public import PercLib.CriticalLRP.Analysis.CriticalDimension.MomentFactor.Main

/-!
ENNReal transport and the named Case-2 package for the critical-dimension
cutoff-moment factor.
-/

set_option linter.hashCommand false

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.TheoremI115

open PercLib.CriticalLRP Orchestration
open PercLib.CriticalLRP.VolumeMoments.HigherMoments

/-- The frozen `ENNReal` form of the same cutoff moment asymptotic. All
numerators and denominators are proved finite and positive before the real
limit is transported through `ENNReal.ofReal`. -/
theorem ennreal_moment_asymptotic (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (h420 : ∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ =>
      SmxM7.mom M p r / mixedMoment p (SmxM7.mom M) r) atTop (𝓝 1))
    {R : ℝ} (hR : 0 < R) :
    ∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ => M.cutMoment p r /
      ENNReal.ofReal (I116rhs M (factor M R) p r)) atTop (𝓝 1) := by
  have hβ : 0 < (M.betaCrit : ℝ) := M.betaCrit_pos_of_firstMoment_asymptotic hP
  have hreal := real_moment_asymptotic M hP h420 hR
  intro p hp
  have hbr : ∀ᶠ r : ℝ in atTop,
      M.cutMoment p r / ENNReal.ofReal (I116rhs M (factor M R) p r) =
        ENNReal.ofReal ((M.cutMoment p r).toReal / I116rhs M (factor M R) p r) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hI : 0 < I116rhs M (factor M R) p r :=
      I116rhs_pos_of_pos M (factor_pos_of_firstMoment M hP hR) hβ p hr
    have hEq : M.cutMoment p r = ENNReal.ofReal ((M.cutMoment p r).toReal) :=
      (ENNReal.ofReal_toReal (moment_ne_top_of_firstMoment M hP p r)).symm
    conv_lhs => rw [hEq]
    rw [← ENNReal.ofReal_div_of_pos hI]
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal ((M.cutMoment p r).toReal /
      I116rhs M (factor M R) p r)) atTop (𝓝 (ENNReal.ofReal 1)) :=
    (ENNReal.continuous_ofReal.tendsto (1 : ℝ)).comp (hreal p hp)
  have hlim' : Tendsto (fun r : ℝ => ENNReal.ofReal ((M.cutMoment p r).toReal /
      I116rhs M (factor M R) p r)) atTop (𝓝 1) := by simpa using hlim
  exact hlim'.congr' (hbr.mono fun _ h => h.symm)

/-- **The complete cutoff-moment half of Theorem I.1.15 in Case 2.** The named
inputs are exactly the source phase-transition inputs, `d = 3α`, and Hydro.
The output also records the unmodified scale on `[R,∞)`, so a downstream
inverse construction cannot silently replace it by an arbitrary regularly
varying function. No tail or inverse property is assumed. -/
theorem criticalDimension_caseTwo_moment_package (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) :
    ∃ (R : ℝ) (A : ℝ → ℝ), 1 ≤ R ∧ A = factor M R ∧
      BoundedFun A ∧ Measurable A ∧ Analysis.SlowlyVaryingAtTop A ∧
      (∀ r : ℝ, 0 < A r) ∧
      (∀ r : ℝ, R ≤ r → scaleMap M.α A r = SmxM7.meanRatio M r) ∧
      (∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ => (M.cutMoment p r).toReal /
        I116rhs M A p r) atTop (𝓝 1)) ∧
      (∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ => M.cutMoment p r /
        ENNReal.ofReal (I116rhs M A p r)) atTop (𝓝 1)) := by
  have hI42 := PropositionI42Source.caseTwo M hsub htop hd hH
  obtain ⟨R, hR, hbound₀⟩ := hI42.1
  have hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) := by
    simpa only [SourceModelData.cutMassReal] using hI42.2.2
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hβ : 0 < (M.betaCrit : ℝ) := M.betaCrit_pos_of_firstMoment_asymptotic hP
  let B : ℝ := 2 * M.α / (M.betaCrit : ℝ)
  have hB : 0 < B := by
    change 0 < 2 * M.α / (M.betaCrit : ℝ)
    exact div_pos (mul_pos (by norm_num) M.hα) hβ
  have hbound : ∀ r : ℝ, R ≤ r → M.cutMassReal r ≤ B * r ^ M.α := by
    intro r hr
    exact (hbound₀ r hr).2
  have hRV2 := CaseTwo.regularlyVarying_two_of_firstMoment M hP hd hH
  have h420 := TheoremI16.h420_of_three_alternatives M hsub htop
    (Or.inr (Or.inl ⟨hd, hH⟩))
  refine ⟨R, factor M R, hR, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact factor_bounded_of_momentBound M hP hR hB hbound
  · exact factor_measurable_of_firstMoment M hP R
  · exact factor_slowlyVarying (rawFactor_slowlyVarying M hP hRV2)
  · exact factor_pos_of_firstMoment M hP hRpos
  · intro r hr
    exact scaleMap_factor_of_le hr (hRpos.trans_le hr)
  · exact real_moment_asymptotic M hP h420 hRpos
  · exact ennreal_moment_asymptotic M hP h420 hRpos

end PercLib.CriticalLRP.TheoremI115

#print axioms PercLib.CriticalLRP.TheoremI115.real_moment_asymptotic
#print axioms PercLib.CriticalLRP.TheoremI115.ennreal_moment_asymptotic
#print axioms PercLib.CriticalLRP.TheoremI115.criticalDimension_caseTwo_moment_package
#print axioms PercLib.CriticalLRP.TheoremI115.rawFactor_slowlyVarying
#print axioms PercLib.CriticalLRP.TheoremI115.rawFactor_abs_le_of_momentBound
#print axioms PercLib.CriticalLRP.TheoremI115.factor_bounded_of_momentBound
