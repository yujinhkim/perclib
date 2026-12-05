/-
Integrated from `.ultramath/smx9fpg1a/m4/I115Final.lean` after
independent strict coordinator compilation of the full dependency chain at
base 02feb43807cc159ad3ae2fb37bae8b8dfab7a480.
-/
/-
Theorem I.1.15: final Case-2 assembly over an exact scale regularization.

The regularizer is an explicit input to this file. It receives the actual
bounded early-glued cutoff-moment factor produced from I.4.2 and I.4.20, and
returns a bounded measurable slowly varying positive pair with literal mutual
inversion and a ratio-one scale replacement. Thus this file neither asserts
the outstanding homeomorphism construction nor weakens exact inversion to a
generalized-inverse asymptotic.

Given that input, the theorem below derives the normalized first moment and
all-order ratio propositions from the real source alternatives, transports
both real and `ENNReal` (I.1.16), and applies restoration and the right-inverse
comparison to obtain the actual uncut tail. Subcritical finite mean, infinite
uncut critical mean, genuine critical extinction, `d = 3α`, and `Hydro` remain
visible hypotheses.
-/
module

public import PercLib.CriticalLRP.Analysis.CriticalDimension.MomentFactor.Final
public import PercLib.CriticalLRP.Analysis.CriticalDimension.MomentBridge
public import PercLib.CriticalLRP.Analysis.CriticalDimension.Transport

/-!
# Final Case-2 assembly for Theorem I.1.15

Transport of actual source moments and restoration through an exact
regularizer, with genuine critical extinction explicit.
-/

set_option linter.hashCommand false

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.I115Final

open PercLib.CriticalLRP Orchestration Analysis
open PercLib.CriticalLRP.I17
open PercLib.CriticalLRP.VolumeMoments.HigherMoments

/-- **Case-2 final assembly for Theorem I.1.15, relative to an exact pair
constructor.** The hypothesis `hreg` is deliberately a construction theorem,
not an eventual-equality or tail hypothesis: it must produce the bounded
slowly varying pair and prove literal inversion for the particular original
factor supplied by the actual Case-2 moment construction.

The conclusion contains all source-domain analytical clauses: boundedness,
measurability, slow variation and global positivity of both functions, exact
`MutuallyInverse`, all real and `ENNReal` moments for every natural `p ≥ 1`,
and the uncut model tail. -/
theorem exists_exact_pair_moments_tail_caseTwo_of_regularization
    (M : Orchestration.SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hfin : ∀ᵐ ω ∂M.criticalLaw, clusterVol ω (0 : M.V) ≠ ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M)
    (hreg : ∀ A₀ : ℝ → ℝ, BoundedFun A₀ → Measurable A₀ →
      SlowlyVaryingAtTop A₀ → (∀ r : ℝ, 0 < A₀ r) →
      ∃ A Astar : ℝ → ℝ,
        BoundedFun A ∧ BoundedFun Astar ∧
        Measurable A ∧ Measurable Astar ∧
        SlowlyVaryingAtTop A ∧ SlowlyVaryingAtTop Astar ∧
        (∀ r : ℝ, 0 < A r) ∧ (∀ n : ℝ, 0 < Astar n) ∧
        Tendsto (fun r : ℝ => scaleMap M.α A r / scaleMap M.α A₀ r)
          atTop (𝓝 1) ∧
        MutuallyInverse M.α A Astar ∧
        Tendsto (invScaleMap M.α Astar) atTop atTop) :
    ∃ A Astar : ℝ → ℝ,
      BoundedFun A ∧ BoundedFun Astar ∧
      Measurable A ∧ Measurable Astar ∧
      SlowlyVaryingAtTop A ∧ SlowlyVaryingAtTop Astar ∧
      (∀ r : ℝ, 0 < A r) ∧ (∀ n : ℝ, 0 < Astar n) ∧
      MutuallyInverse M.α A Astar ∧
      (∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ => (M.cutMoment p r).toReal /
        I116rhs M A p r) atTop (𝓝 1)) ∧
      (∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ => M.cutMoment p r /
        ENNReal.ofReal (I116rhs M A p r)) atTop (𝓝 1)) ∧
      Tendsto (fun n : ℕ => M.tailProb n /
        (M.α / (M.betaCrit : ℝ) * Real.sqrt (2 / (Real.pi * Astar n)) *
          (1 / Real.sqrt (n : ℝ)))) atTop (𝓝 1) := by
  obtain ⟨R, A₀, hR, hA₀eq, hA₀bounded, hA₀measurable, hA₀slow,
      hA₀pos, hscale₀, hreal₀, hennreal₀⟩ :=
    TheoremI115.criticalDimension_caseTwo_moment_package M hsub htop hd hH
  obtain ⟨A, Astar, hAbounded, hStarbounded, hAmeasurable, hStarmeasurable,
      hAslow, hStarslow, hApos, hStarpos, hratio, hinv, hg⟩ :=
    hreg A₀ hA₀bounded hA₀measurable hA₀slow hA₀pos
  have hβ : 0 < (M.betaCrit : ℝ) :=
    PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hβnn : 0 < M.betaCrit := by exact_mod_cast hβ
  have hnePow := SmxM7.momentFinite_of_subcritical M hβnn hsub
  have hreal : ∀ p : ℕ, 1 ≤ p → Tendsto
      (fun r : ℝ => (M.cutMoment p r).toReal / I116rhs M A p r)
      atTop (𝓝 1) :=
    CriticalDimension.tendsto_cutMoment_toReal_i116rhs_of_scaleMap_div
      M A₀ A hβ (Eventually.of_forall hA₀pos) (Eventually.of_forall hApos)
      hratio hreal₀
  have hennreal : ∀ p : ℕ, 1 ≤ p → Tendsto
      (fun r : ℝ => M.cutMoment p r / ENNReal.ofReal (I116rhs M A p r))
      atTop (𝓝 1) :=
    CriticalDimension.tendsto_cutMoment_i116rhs_of_scaleMap_div
      M A₀ A hβ hnePow (Eventually.of_forall hA₀pos)
      (Eventually.of_forall hApos) hratio hreal₀
  have h1 : Tendsto (fun r : ℝ => SmxM7.mom M 1 r /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) := by
    have h := (PropositionI42Source.caseTwo M hsub htop hd hH).2.2
    simpa only [SmxM7.mom, SourceModelData.cutMassReal,
      M.cutMassAt_zero_eq_cutMoment] using h
  have h420 : ∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ => SmxM7.mom M p r /
      mixedMoment p (SmxM7.mom M) r) atTop (𝓝 1) := by
    intro p hp
    have h := (PropositionI420.propositionI420_of_three_alternatives M hsub htop
      (Or.inr (Or.inl ⟨hd, hH⟩)) p hp).1
    refine h.congr' (Eventually.of_forall fun r => ?_)
    simp only [mixedMoment, momentRatio, SmxM7.mom, dblFact]
    ring
  have hreciprocal : Tendsto
      (fun r : ℝ => scaleMap M.α A₀ r / scaleMap M.α A r) atTop (𝓝 1) := by
    have h := hratio.inv₀ one_ne_zero
    simpa only [inv_div, inv_one] using h
  have hρ : Tendsto (fun r : ℝ => SmxM7.meanRatio M r /
      scaleMap M.α A r) atTop (𝓝 1) := by
    refine hreciprocal.congr' ?_
    filter_upwards [eventually_ge_atTop R] with r hr
    rw [hscale₀ r hr]
  have hmeas : Measurable (scaleMap M.α A) := hAmeasurable.mul (by fun_prop)
  have hrv : RegularlyVaryingAtTop (scaleMap M.α A) (2 * M.α) := by
    have h := hAslow.mul (Analysis.regularlyVaryingAtTop_rpow (2 * M.α))
    change RegularlyVaryingAtTop (fun r : ℝ => A r * r ^ (2 * M.α)) (2 * M.α)
    simpa only [zero_add] using h
  have htail : Tendsto (fun n : ℕ => M.tailProb n /
      (I17const (M.α / (M.betaCrit : ℝ)) (Astar n) *
        (1 / Real.sqrt (n : ℝ)))) atTop (𝓝 1) :=
    I115Transport.model_tendsto_tail_I115_of_moment_propositions
      M A Astar hβ hsub hfin hmeas hrv hg hinv
      (Eventually.of_forall hStarpos) h1 hρ h420
  exact ⟨A, Astar, hAbounded, hStarbounded, hAmeasurable, hStarmeasurable,
    hAslow, hStarslow, hApos, hStarpos, hinv, hreal, hennreal, htail⟩

end PercLib.CriticalLRP.I115Final

#print axioms
  PercLib.CriticalLRP.I115Final.exists_exact_pair_moments_tail_caseTwo_of_regularization
