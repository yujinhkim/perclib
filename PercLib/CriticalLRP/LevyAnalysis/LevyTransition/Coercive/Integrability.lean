/-
Accepted and independently rebuilt from Ultramath `smx55p1yd`, member `m1`.
Production review base `deb0ac22d0d6f02ea59b04ca385bde26cf2a619c`;
current integration base `d815821c3bab8ba642a7df757c35b6f3bf54bcc9`.
Reviewed scratch sources in `.ultramath/smx55p1yd/m1/`.
-/


module

public import PercLib.CriticalLRP.LevyAnalysis.LevyTransition.Coercive.Basic

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Positive-time Fourier integrability of the `PiOne` characteristic function

The high-frequency coercive bound gives decay faster than every negative power of the
frequency norm.  We compare it with the integrable Japanese bracket on a finite-dimensional
inner-product space.  Continuous characteristic functions are locally integrable for the
given additive Haar measure, whose bounded measurable sets have finite measure.  Thus the
high-frequency estimate and the bounded-frequency estimate combine into global integrability.
No Fourier inversion, transition density, or absolute-continuity assertion is made here.

Provenance: new source in Ultramath `smx55p1yd`, member `m2`, based on production review base
`deb0ac22d0d6f02ea59b04ca385bde26cf2a619c` and the accepted `Coercive/Basic` component.
Source comparison: Hutchcroft, arXiv:2508.18807v1, Lemma I.5.17 obtains positive-time
absolute continuity from Sato's Theorem 27.7.  This packet instead proves the genuine global
Fourier-integrability input available from the accepted coercive estimate.  It neither
formalizes Sato's criterion nor claims Fourier inversion, a transition density, or Lemma
I.5.17's absolute-continuity conclusion.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex Asymptotics
open scoped ENNReal NNReal Topology Pointwise BigOperators

namespace PercLib.CriticalLRP.LevyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Subexponential radial decay of every positive order is integrable against an arbitrary
additive Haar measure on a nonzero finite-dimensional real inner-product space. -/
theorem integrable_exp_neg_mul_norm_rpow (μ : Measure E) [μ.IsAddHaarMeasure]
    {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    Integrable (fun u : E => Real.exp (-c * ‖u‖ ^ α)) μ := by
  let r : ℝ := (finrank ℝ E : ℝ) + 1
  have hr : (finrank ℝ E : ℝ) < r := by simp [r]
  have hr0 : 0 < r := (Nat.cast_nonneg _).trans_lt hr
  have hloc : LocallyIntegrable (fun u : E => Real.exp (-c * ‖u‖ ^ α)) μ := by
    apply Continuous.locallyIntegrable
    fun_prop
  apply hloc.integrable_of_isBigO_cocompact
    (g := fun u : E => (1 + ‖u‖) ^ (-r)) _
    ((integrable_one_add_norm hr).integrableAtFilter (cocompact E))
  have hdecay := (isLittleO_exp_neg_mul_rpow_atTop hc (-r / α)).comp_tendsto
    ((tendsto_rpow_atTop hα).comp (tendsto_norm_cocompact_atTop (E := E)))
  have hpow : (fun u : E => Real.exp (-c * ‖u‖ ^ α)) =o[cocompact E]
      (fun u : E => ‖u‖ ^ (-r)) := by
    apply hdecay.congr (fun _ => rfl)
    intro u
    change (‖u‖ ^ α) ^ (-r / α) = ‖u‖ ^ (-r)
    rw [← Real.rpow_mul (norm_nonneg u)]
    congr 1
    field_simp
  apply hpow.isBigO.trans
  apply IsBigO.of_bound (2 ^ r)
  filter_upwards [tendsto_norm_cocompact_atTop (E := E) (eventually_ge_atTop 1)] with u hu
  change 1 ≤ ‖u‖ at hu
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg u) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  calc
    ‖u‖ ^ (-r) = 2 ^ r * (2 * ‖u‖) ^ (-r) := by
      rw [Real.mul_rpow (by norm_num) (norm_nonneg u), ← mul_assoc,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      simp
    _ ≤ 2 ^ r * (1 + ‖u‖) ^ (-r) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
      apply Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
      exact neg_nonpos.mpr hr0.le

/-- At positive time, the modulus of the actual `PiOne` transition characteristic function is
globally integrable with respect to the same additive Haar measure used for its Levy density. -/
theorem integrable_norm_charFun_piOneTransition (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) {t : ℝ≥0} (ht : 0 < t) :
    Integrable (fun u : E => ‖charFun (piOneTransition μ hα hα2 t : Measure E) u‖) μ := by
  let C : ℝ := (2 / Real.pi ^ 2) * (α / ((finrank ℝ E : ℝ) + α) / 2) *
    ((2 + (finrank ℝ E : ℝ)) / (2 - α)) * (piOneAngularMoment μ).toReal
  let c : ℝ := (t : ℝ) * C
  have hd : (0 : ℝ) < (finrank ℝ E : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  have hJ : 0 < (piOneAngularMoment μ).toReal :=
    ENNReal.toReal_pos (piOneAngularMoment_pos μ).ne' (piOneAngularMoment_ne_top μ)
  have hC : 0 < C := by dsimp [C]; positivity
  have hc : 0 < c := mul_pos (by exact_mod_cast ht) hC
  have hloc : LocallyIntegrable
      (fun u : E => ‖charFun (piOneTransition μ hα hα2 t : Measure E) u‖) μ :=
    continuous_charFun.norm.locallyIntegrable
  apply hloc.integrable_of_isBigO_cocompact
    (g := fun u : E => Real.exp (-c * ‖u‖ ^ α)) _
    ((integrable_exp_neg_mul_norm_rpow μ hc hα).integrableAtFilter (cocompact E))
  apply IsBigO.of_bound 1
  filter_upwards [tendsto_norm_cocompact_atTop (E := E) (eventually_ge_atTop 2)] with u hu
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
  have h := norm_charFun_piOneTransition_coercive_uniform μ hα hα2 t hu
  have heq : -c * ‖u‖ ^ α = -(t : ℝ) * (((2 / Real.pi ^ 2) *
      (α / ((finrank ℝ E : ℝ) + α) / 2) *
      ((2 + (finrank ℝ E : ℝ)) / (2 - α)) * ‖u‖ ^ α) *
        (piOneAngularMoment μ).toReal) := by
    dsimp [c, C]
    ring
  rw [heq]
  exact h

/-- The complex-valued positive-time `PiOne` characteristic function is itself globally
integrable, not merely its pointwise modulus. -/
theorem integrable_charFun_piOneTransition (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) {t : ℝ≥0} (ht : 0 < t) :
    Integrable (fun u : E => charFun (piOneTransition μ hα hα2 t : Measure E) u) μ := by
  exact (integrable_norm_iff continuous_charFun.aestronglyMeasurable).mp
    (integrable_norm_charFun_piOneTransition μ hα hα2 ht)

#print axioms integrable_exp_neg_mul_norm_rpow
#print axioms integrable_norm_charFun_piOneTransition
#print axioms integrable_charFun_piOneTransition

end PercLib.CriticalLRP.LevyAnalysis
