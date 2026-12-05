/-
Integrated from `.ultramath/smx9el7t1/m5/Defs.lean` after
independent strict coordinator compilation at base
02feb43807cc159ad3ae2fb37bae8b8dfab7a480; these are reviewed I.1.15 components.
-/
/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Positive bounded normalization for Hutchcroft I, Theorem I.1.15.

Regular variation at top is unchanged by modification below any fixed threshold.
This file makes the corresponding global positive, measurable, bounded replacement
explicit.  The source's `BoundedFun` is only an absolute upper bound: no positive
lower bound is asserted or smuggled into the construction.  Eventual positivity
and an eventual upper bound are genuine hypotheses; regular variation alone does
not supply them.
-/
module

public import PercLib.CriticalLRP.Orchestration.Defs

/-!
# Positive bounded normalization

Eventual-value normalization of measurable slowly varying factors, with
necessary boundedness hypotheses and no inverse-scale conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

noncomputable section

open Filter Set MeasureTheory Topology
open scoped Topology

namespace PercLib.CriticalLRP.Analysis.PositiveBoundedNormalization

open PercLib.CriticalLRP.Orchestration

/-- Replace values outside `(0, C]` by `1`.  Unlike a two-sided clamp, this does
not alter a positive sequence tending to zero. -/
def positiveBoundedPart (f : ℝ → ℝ) (C : ℝ) : ℝ → ℝ :=
  fun x => if 0 < f x ∧ f x ≤ C then f x else 1

variable {f : ℝ → ℝ} {C x : ℝ}

@[simp] theorem positiveBoundedPart_of_mem (hx : 0 < f x ∧ f x ≤ C) :
    positiveBoundedPart f C x = f x := by
  simp [positiveBoundedPart, hx]

@[simp] theorem positiveBoundedPart_of_not_mem (hx : ¬ (0 < f x ∧ f x ≤ C)) :
    positiveBoundedPart f C x = 1 := by
  simp [positiveBoundedPart, hx]

theorem positive_positiveBoundedPart (f : ℝ → ℝ) (C : ℝ) (x : ℝ) :
    0 < positiveBoundedPart f C x := by
  unfold positiveBoundedPart
  split_ifs with h
  · exact h.1
  · exact zero_lt_one

theorem positiveBoundedPart_le_max (f : ℝ → ℝ) (C : ℝ) (x : ℝ) :
    positiveBoundedPart f C x ≤ max C 1 := by
  unfold positiveBoundedPart
  split_ifs with h
  · exact h.2.trans (le_max_left _ _)
  · exact le_max_right _ _

theorem boundedFun_positiveBoundedPart (f : ℝ → ℝ) (C : ℝ) :
    BoundedFun (positiveBoundedPart f C) := by
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x => ?_⟩
  rw [abs_of_pos (positive_positiveBoundedPart f C x)]
  exact positiveBoundedPart_le_max f C x

theorem measurable_positiveBoundedPart (hf : Measurable f) (C : ℝ) :
    Measurable (positiveBoundedPart f C) := by
  apply Measurable.ite
  · exact (measurableSet_lt measurable_const hf).inter
      (measurableSet_le hf measurable_const)
  · exact hf
  · exact measurable_const

theorem eventuallyEq_positiveBoundedPart
    (hf : ∀ᶠ x in atTop, 0 < f x ∧ f x ≤ C) :
    positiveBoundedPart f C =ᶠ[atTop] f := by
  filter_upwards [hf] with x hx
  exact positiveBoundedPart_of_mem hx

/-- Eventual equality preserves regular variation at every index. -/
theorem regularlyVarying_congr_eventuallyEq {f g : ℝ → ℝ} {a : ℝ}
    (hf : RegularlyVaryingAtTop f a) (hfg : f =ᶠ[atTop] g) :
    RegularlyVaryingAtTop g a := by
  constructor
  · filter_upwards [hf.1, hfg] with x hx heq
    rwa [← heq]
  · intro l hl
    have hscale : Tendsto (fun x : ℝ => l * x) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hl).mpr tendsto_id
    apply (hf.2 l hl).congr'
    filter_upwards [hfg, hscale.eventually hfg] with x hx hlx
    rw [hx, hlx]

theorem regularlyVaryingAtTop_positiveBoundedPart {a : ℝ}
    (hf : RegularlyVaryingAtTop f a)
    (hb : ∀ᶠ x in atTop, 0 < f x ∧ f x ≤ C) :
    RegularlyVaryingAtTop (positiveBoundedPart f C) a :=
  regularlyVarying_congr_eventuallyEq hf (eventuallyEq_positiveBoundedPart hb).symm

theorem slowlyVaryingAtTop_positiveBoundedPart
    (hf : SlowlyVaryingAtTop f)
    (hb : ∀ᶠ x in atTop, 0 < f x ∧ f x ≤ C) :
    SlowlyVaryingAtTop (positiveBoundedPart f C) :=
  regularlyVaryingAtTop_positiveBoundedPart hf hb

/-- The replacement and the original have asymptotic ratio one. -/
theorem tendsto_positiveBoundedPart_div
    (hb : ∀ᶠ x in atTop, 0 < f x ∧ f x ≤ C) :
    Tendsto (fun x => positiveBoundedPart f C x / f x) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventuallyEq_positiveBoundedPart hb, hb] with x heq hx
  rw [heq, div_self hx.1.ne']

/-- Exact normalization package used to globalize a positive eventually bounded
slowly varying factor.  Only the source's one-sided `BoundedFun` conclusion is
claimed; the separate pointwise positivity field supports inversion. -/
theorem exists_positive_bounded_measurable_slowlyVarying
    (hmeas : Measurable f) (hsv : SlowlyVaryingAtTop f)
    (hb : ∀ᶠ x in atTop, 0 < f x ∧ f x ≤ C) :
    ∃ g : ℝ → ℝ, BoundedFun g ∧ Measurable g ∧ (∀ x, 0 < g x) ∧
      SlowlyVaryingAtTop g ∧ g =ᶠ[atTop] f ∧
      Tendsto (fun x => g x / f x) atTop (𝓝 1) := by
  refine ⟨positiveBoundedPart f C, boundedFun_positiveBoundedPart f C,
    measurable_positiveBoundedPart hmeas C, positive_positiveBoundedPart f C,
    slowlyVaryingAtTop_positiveBoundedPart hsv hb,
    eventuallyEq_positiveBoundedPart hb, tendsto_positiveBoundedPart_div hb⟩

/-- The same package at an arbitrary regular-variation index. -/
theorem exists_positive_bounded_measurable_regularlyVarying {a : ℝ}
    (hmeas : Measurable f) (hrv : RegularlyVaryingAtTop f a)
    (hb : ∀ᶠ x in atTop, 0 < f x ∧ f x ≤ C) :
    ∃ g : ℝ → ℝ, BoundedFun g ∧ Measurable g ∧ (∀ x, 0 < g x) ∧
      RegularlyVaryingAtTop g a ∧ g =ᶠ[atTop] f ∧
      Tendsto (fun x => g x / f x) atTop (𝓝 1) := by
  refine ⟨positiveBoundedPart f C, boundedFun_positiveBoundedPart f C,
    measurable_positiveBoundedPart hmeas C, positive_positiveBoundedPart f C,
    regularlyVaryingAtTop_positiveBoundedPart hrv hb,
    eventuallyEq_positiveBoundedPart hb, tendsto_positiveBoundedPart_div hb⟩

/-- The eventual upper-bound premise is necessary, not an artifact of the
chosen construction. -/
theorem eventually_pos_le_of_positive_bounded_eventuallyEq {g : ℝ → ℝ}
    (hgpos : ∀ x, 0 < g x) (hg : BoundedFun g) (hgf : g =ᶠ[atTop] f) :
    ∃ C : ℝ, ∀ᶠ x in atTop, 0 < f x ∧ f x ≤ C := by
  obtain ⟨C, hC, hgC⟩ := hg
  refine ⟨C, ?_⟩
  filter_upwards [hgf] with x hx
  rw [← hx]
  refine ⟨hgpos x, ?_⟩
  calc
    g x = |g x| := (abs_of_pos (hgpos x)).symm
    _ ≤ C := hgC x

/-- Exact characterization of when a globally positive bounded eventual
replacement exists. -/
theorem exists_positive_bounded_eventuallyEq_iff :
    (∃ g : ℝ → ℝ, (∀ x, 0 < g x) ∧ BoundedFun g ∧ g =ᶠ[atTop] f) ↔
      ∃ C : ℝ, ∀ᶠ x in atTop, 0 < f x ∧ f x ≤ C := by
  constructor
  · rintro ⟨g, hgpos, hg, hgf⟩
    exact eventually_pos_le_of_positive_bounded_eventuallyEq hgpos hg hgf
  · rintro ⟨C, hb⟩
    exact ⟨positiveBoundedPart f C, positive_positiveBoundedPart f C,
      boundedFun_positiveBoundedPart f C, eventuallyEq_positiveBoundedPart hb⟩

/-- A generic scalar obstruction only: `log` is slowly varying but unbounded.
This says nothing about the actual percolation prefactor, whose eventual upper
bound must come from moment estimates. -/
theorem slowlyVarying_log : SlowlyVaryingAtTop Real.log := by
  constructor
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact (Real.log_pos hx).ne'
  · intro l hl
    have h0 : Tendsto (fun x : ℝ => Real.log l / Real.log x) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds Real.tendsto_log_atTop
    have h1 : Tendsto (fun x : ℝ => Real.log l / Real.log x + 1) atTop (𝓝 1) := by
      simpa using h0.add tendsto_const_nhds
    have hmain : Tendsto (fun x : ℝ => Real.log (l * x) / Real.log x) atTop (𝓝 1) := by
      apply h1.congr'
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hx0 : x ≠ 0 := (lt_trans zero_lt_one hx).ne'
      have hlogx : Real.log x ≠ 0 := (Real.log_pos hx).ne'
      rw [Real.log_mul hl.ne' hx0]
      field_simp
    simpa using hmain

theorem not_boundedFun_log : ¬ BoundedFun Real.log := by
  rintro ⟨C, hC, hbound⟩
  obtain ⟨x, hx⟩ := (Real.tendsto_log_atTop.eventually
    (eventually_gt_atTop C)).exists
  have hlog : 0 ≤ Real.log x := by linarith
  have hle := hbound x
  rw [abs_of_nonneg hlog] at hle
  linarith

/-- In particular, no theorem asserts `SlowlyVaryingAtTop → BoundedFun`. -/
theorem not_slowlyVarying_boundedFun :
    ¬ ∀ f : ℝ → ℝ, SlowlyVaryingAtTop f → BoundedFun f := by
  intro h
  exact not_boundedFun_log (h Real.log slowlyVarying_log)

/-- Eventual modification of the slowly varying factor changes neither scale
map at large arguments. -/
theorem scaleMap_eventuallyEq {A B : ℝ → ℝ} (α : ℝ) (hAB : A =ᶠ[atTop] B) :
    scaleMap α A =ᶠ[atTop] scaleMap α B := by
  filter_upwards [hAB] with r hr
  simp only [scaleMap, hr]

/-- Eventual modification preserves the literal I.1.16 right-hand side. -/
theorem i116rhs_eventuallyEq (M : SourceModelData) {A B : ℝ → ℝ}
    (hAB : A =ᶠ[atTop] B) (p : ℕ) :
    I116rhs M A p =ᶠ[atTop] I116rhs M B p := by
  filter_upwards [hAB] with r hr
  simp only [I116rhs, hr]

/-- Consequently, an I.1.16 asymptotic proved for the raw factor is inherited by
its positive bounded eventual replacement. -/
theorem tendsto_cutMoment_i116rhs_congr (M : SourceModelData) {A B : ℝ → ℝ}
    (hAB : A =ᶠ[atTop] B) {p : ℕ}
    (h : Tendsto (fun r : ℝ => M.cutMoment p r / ENNReal.ofReal (I116rhs M A p r))
      atTop (𝓝 1)) :
    Tendsto (fun r : ℝ => M.cutMoment p r / ENNReal.ofReal (I116rhs M B p r))
      atTop (𝓝 1) := by
  apply h.congr'
  filter_upwards [i116rhs_eventuallyEq M hAB p] with r hr
  rw [hr]

end PercLib.CriticalLRP.Analysis.PositiveBoundedNormalization

#print axioms PercLib.CriticalLRP.Analysis.PositiveBoundedNormalization.boundedFun_positiveBoundedPart
#print axioms PercLib.CriticalLRP.Analysis.PositiveBoundedNormalization.measurable_positiveBoundedPart
#print axioms PercLib.CriticalLRP.Analysis.PositiveBoundedNormalization.regularlyVaryingAtTop_positiveBoundedPart
#print axioms PercLib.CriticalLRP.Analysis.PositiveBoundedNormalization.tendsto_positiveBoundedPart_div
#print axioms PercLib.CriticalLRP.Analysis.PositiveBoundedNormalization.exists_positive_bounded_measurable_slowlyVarying
#print axioms PercLib.CriticalLRP.Analysis.PositiveBoundedNormalization.exists_positive_bounded_measurable_regularlyVarying
#print axioms PercLib.CriticalLRP.Analysis.PositiveBoundedNormalization.eventually_pos_le_of_positive_bounded_eventuallyEq
#print axioms PercLib.CriticalLRP.Analysis.PositiveBoundedNormalization.exists_positive_bounded_eventuallyEq_iff
#print axioms PercLib.CriticalLRP.Analysis.PositiveBoundedNormalization.scaleMap_eventuallyEq
#print axioms PercLib.CriticalLRP.Analysis.PositiveBoundedNormalization.i116rhs_eventuallyEq
#print axioms PercLib.CriticalLRP.Analysis.PositiveBoundedNormalization.tendsto_cutMoment_i116rhs_congr
#print axioms PercLib.CriticalLRP.Analysis.PositiveBoundedNormalization.slowlyVarying_log
#print axioms PercLib.CriticalLRP.Analysis.PositiveBoundedNormalization.not_boundedFun_log
#print axioms PercLib.CriticalLRP.Analysis.PositiveBoundedNormalization.not_slowlyVarying_boundedFun
