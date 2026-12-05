/-
Integrated from `.ultramath/smx9fpg1a/m1/ExactScale/Defs.lean` after
independent strict coordinator compilation of the full dependency chain at
base 02feb43807cc159ad3ae2fb37bae8b8dfab7a480.
-/
/-
Exact homeomorphic regularization of a positive-index regularly varying scale.

The construction first adds a sublinear power strictification to a continuous
monotone regularization, then replaces the part before radius one by an exact power and
the nonpositive part by the identity.  The resulting function is continuous,
strictly increasing, and onto the real line.  No inverse factor or tail
statement is asserted here.
-/
module

public import PercLib.CriticalLRP.Analysis.CriticalDimension.RVRegularization.Defs
public import PercLib.CriticalLRP.Analysis.I32Endpoint

/-!
## The patched scale and its order isomorphism

Only generic real-analysis consequences are proved in this module.  The bounded
slowly varying factor and its inverse are constructed elsewhere.
-/

set_option linter.hashCommand false

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace PercLib.CriticalLRP.Analysis.ExactScale

open PercLib.CriticalLRP.Analysis
open PercLib.CriticalLRP.I32Endpoint

variable {f : ℝ → ℝ}

/-- Patch a late scale `v` by `v 1 * r ^ ρ` on `(0,1)` and by the identity on
`(-∞,0]`.  The outer branch uses `v` at radius one. -/
noncomputable def patchedScale (v : ℝ → ℝ) (ρ : ℝ) (r : ℝ) : ℝ :=
  if 1 ≤ r then v r else if r ≤ 0 then r else v 1 * r ^ ρ

/-- A continuous strictly increasing correction which has power growth at
`+∞` and is the identity at `-∞`. -/
noncomputable def strictifier (q : ℝ) (r : ℝ) : ℝ := if r ≤ 0 then r else r ^ q

/-- Strictification with asymptotically negligible growth whenever `q < ρ`.
The linear function is the special case `q = 1`; using `q = ρ / 2` removes the
extra index restriction of the linear construction. -/
noncomputable def sublinearShift (u : ℝ → ℝ) (q : ℝ) (r : ℝ) : ℝ :=
  u r + strictifier q r + 1

namespace strictifier

variable {q ρ : ℝ}

theorem continuous (hq : 0 < q) : Continuous (strictifier q) := by
  apply Continuous.if_le continuous_id
    (Real.continuous_rpow_const hq.le) continuous_id continuous_const
  intro x hx
  change x = 0 at hx
  subst x
  simp [Real.zero_rpow hq.ne']

theorem strictMono (hq : 0 < q) : StrictMono (strictifier q) := by
  intro x y hxy
  by_cases hy : y ≤ 0
  · have hx : x ≤ 0 := hxy.le.trans hy
    simp only [strictifier, ite_eq_left hx, ite_eq_left hy]
    exact hxy
  · have hypos : 0 < y := lt_of_not_ge hy
    by_cases hx : x ≤ 0
    · simp only [strictifier, ite_eq_left hx, ite_eq_right hy]
      exact lt_of_le_of_lt hx (Real.rpow_pos_of_pos hypos q)
    · have hxpos : 0 < x := lt_of_not_ge hx
      simp only [strictifier, ite_eq_right hx, ite_eq_right hy]
      exact Real.rpow_lt_rpow hxpos.le hxy hq

theorem nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ strictifier q r := by
  by_cases hr0 : r = 0
  · subst r
    simp [strictifier]
  · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    simp [strictifier, show ¬r ≤ 0 by linarith, (Real.rpow_pos_of_pos hrpos q).le]

theorem pos {r : ℝ} (hr : 0 < r) : 0 < strictifier q r := by
  simp only [strictifier, ite_eq_right (show ¬r ≤ 0 by linarith)]
  exact Real.rpow_pos_of_pos hr q

theorem tendsto_atTop (hq : 0 < q) : Tendsto (strictifier q) atTop atTop := by
  apply (tendsto_rpow_atTop hq).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  simp [strictifier, show ¬r ≤ 0 by linarith]

theorem tendsto_atBot : Tendsto (strictifier q) atBot atBot := by
  apply tendsto_id.congr'
  filter_upwards [eventually_le_atBot (0 : ℝ)] with r hr
  simp [strictifier, hr]

/-- The correction is dominated by a regularly varying function of larger index. -/
theorem tendsto_div (D : RVPosData f ρ) (hqρ : q < ρ) :
    Tendsto (fun r => strictifier q r / f r) atTop (𝓝 0) := by
  have hrec : Tendsto (fun r : ℝ => (f r)⁻¹ / r ^ (-q)) atTop (𝓝 0) :=
    tendsto_div_rpow_zero_of_regularlyVarying D.measurable_f.inv D.rv.inv (by linarith)
  apply hrec.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  simp [strictifier, show ¬r ≤ 0 by linarith, Real.rpow_neg hr.le,
    div_eq_mul_inv, mul_comm]

end strictifier

namespace sublinearShift

variable {u : ℝ → ℝ} {q : ℝ}

theorem continuous (hq : 0 < q) (hu : Continuous u) : Continuous (sublinearShift u q) := by
  exact (hu.add (strictifier.continuous hq)).add continuous_const

theorem strictMono (hq : 0 < q) (hu : Monotone u) : StrictMono (sublinearShift u q) := by
  intro x y hxy
  have hu' : u x ≤ u y := hu hxy.le
  have hs := strictifier.strictMono hq hxy
  dsimp [sublinearShift]
  linarith

theorem pos (hu : ∀ r, 0 ≤ u r) {r : ℝ} (hr : 0 < r) : 0 < sublinearShift u q r := by
  have hu' := hu r
  have hs : 0 ≤ strictifier q r := strictifier.nonneg hr.le
  dsimp [sublinearShift]
  linarith

theorem one_pos (hu : ∀ r, 0 ≤ u r) : 0 < sublinearShift u q 1 := pos hu (by norm_num)

theorem tendsto_atTop (hq : 0 < q) (hu : ∀ r, 0 ≤ u r) :
    Tendsto (sublinearShift u q) atTop atTop := by
  have hbase : Tendsto (fun r : ℝ => strictifier q r + 1) atTop atTop :=
    (strictifier.tendsto_atTop hq).atTop_add tendsto_const_nhds
  apply tendsto_atTop_mono' atTop _ hbase
  filter_upwards with r
  have hur := hu r
  dsimp [sublinearShift]
  linarith

theorem tendsto_atBot (hu : Monotone u) : Tendsto (sublinearShift u q) atBot atBot := by
  have hlin : Tendsto (fun r : ℝ => r + (u 0 + 1)) atBot atBot :=
    tendsto_atBot_add_const_right atBot (u 0 + 1) tendsto_id
  apply tendsto_atBot_mono' atBot _ hlin
  filter_upwards [eventually_le_atBot (0 : ℝ)] with r hr
  have hur : u r ≤ u 0 := hu hr
  simp [sublinearShift, strictifier, hr]
  linarith

/-- The corrected shift preserves ratio one for every index larger than `q`. -/
theorem tendsto_div {ρ : ℝ} (D : RVPosData f ρ) (hqρ : q < ρ)
    (hu : Tendsto (fun r => u r / f r) atTop (𝓝 1)) :
    Tendsto (fun r => sublinearShift u q r / f r) atTop (𝓝 1) := by
  have hone : Tendsto (fun r : ℝ => (1 : ℝ) / f r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop D.tendsto_atTop_self
  have hsmall := (strictifier.tendsto_div D hqρ).add hone
  rw [zero_add] at hsmall
  have h := hu.add hsmall
  rw [add_zero] at h
  apply h.congr'
  filter_upwards with r
  dsimp [sublinearShift]
  rw [← add_div]
  ring

end sublinearShift

namespace patchedScale

variable {v : ℝ → ℝ} {ρ : ℝ} {r : ℝ}

theorem of_one_le (hr : 1 ≤ r) : patchedScale v ρ r = v r := by
  simp [patchedScale, hr]

theorem of_nonpos (hr : r ≤ 0) : patchedScale v ρ r = r := by
  have hr1 : ¬1 ≤ r := by linarith
  simp [patchedScale, hr1, hr]

theorem of_pos_lt_one (hr : 0 < r) (hr1 : r < 1) :
    patchedScale v ρ r = v 1 * r ^ ρ := by
  have hn1 : ¬1 ≤ r := by linarith
  have hn0 : ¬r ≤ 0 := by linarith
  simp [patchedScale, hn1, hn0]

@[simp] theorem zero : patchedScale v ρ 0 = 0 := by
  exact of_nonpos le_rfl

@[simp] theorem one : patchedScale v ρ 1 = v 1 := by
  exact of_one_le le_rfl

/-- On the full early interval `(0,1]`, including its right endpoint, the scale
is exactly the required power. -/
theorem early (hr : 0 < r) (hr1 : r ≤ 1) :
    patchedScale v ρ r = patchedScale v ρ 1 * r ^ ρ := by
  rcases eq_or_lt_of_le hr1 with rfl | hlt
  · simp
  · rw [of_pos_lt_one hr hlt, one]

theorem continuous (hρ : 0 < ρ) (hv : Continuous v) : Continuous (patchedScale v ρ) := by
  have hpow : Continuous (fun r : ℝ => v 1 * r ^ ρ) :=
    continuous_const.mul (Real.continuous_rpow_const hρ.le)
  have hinner : Continuous (fun r : ℝ => if r ≤ 0 then r else v 1 * r ^ ρ) := by
    apply Continuous.if_le continuous_id hpow continuous_id continuous_const
    intro x hx
    change x = 0 at hx
    subst x
    simp [Real.zero_rpow hρ.ne']
  apply Continuous.if_le hv hinner continuous_const continuous_id
  intro x hx
  change 1 = x at hx
  subst x
  simp

theorem strictMono (hρ : 0 < ρ) (hv : StrictMono v) (hv1 : 0 < v 1) :
    StrictMono (patchedScale v ρ) := by
  intro x y hxy
  by_cases hy1 : 1 ≤ y
  · by_cases hx1 : 1 ≤ x
    · rw [of_one_le hx1, of_one_le hy1]
      exact hv hxy
    · have hxlt : x < 1 := lt_of_not_ge hx1
      have hright : patchedScale v ρ 1 ≤ patchedScale v ρ y := by
        rw [one, of_one_le hy1]
        exact hv.monotone hy1
      apply lt_of_lt_of_le _ hright
      by_cases hx0 : x ≤ 0
      · rw [of_nonpos hx0, one]
        exact lt_of_le_of_lt hx0 hv1
      · have hxpos : 0 < x := lt_of_not_ge hx0
        rw [of_pos_lt_one hxpos hxlt, one]
        have hpow : x ^ ρ < (1 : ℝ) ^ ρ := Real.rpow_lt_rpow hxpos.le hxlt hρ
        rw [Real.one_rpow] at hpow
        simpa using mul_lt_mul_of_pos_left hpow hv1
  · have hylt : y < 1 := lt_of_not_ge hy1
    have hxlt : x < 1 := hxy.trans hylt
    have hx1 : ¬1 ≤ x := by linarith
    by_cases hy0 : y ≤ 0
    · have hx0 : x ≤ 0 := hxy.le.trans hy0
      rw [of_nonpos hx0, of_nonpos hy0]
      exact hxy
    · have hypos : 0 < y := lt_of_not_ge hy0
      by_cases hx0 : x ≤ 0
      · rw [of_nonpos hx0, of_pos_lt_one hypos hylt]
        exact lt_of_le_of_lt hx0 (mul_pos hv1 (Real.rpow_pos_of_pos hypos ρ))
      · have hxpos : 0 < x := lt_of_not_ge hx0
        rw [of_pos_lt_one hxpos hxlt, of_pos_lt_one hypos hylt]
        exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hxpos.le hxy hρ) hv1

theorem pos (hρ : 0 < ρ) (hv : StrictMono v) (hv1 : 0 < v 1)
    {r : ℝ} (hr : 0 < r) : 0 < patchedScale v ρ r := by
  have hstrict := strictMono hρ hv hv1
  have h := hstrict hr
  rwa [zero] at h

theorem tendsto_atTop (hv : Tendsto v atTop atTop) :
    Tendsto (patchedScale v ρ) atTop atTop := by
  apply hv.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  exact (of_one_le hr).symm

theorem tendsto_atBot : Tendsto (patchedScale v ρ) atBot atBot := by
  apply tendsto_id.congr'
  filter_upwards [eventually_le_atBot (0 : ℝ)] with r hr
  exact (of_nonpos hr).symm

theorem surjective (hρ : 0 < ρ) (hvc : Continuous v) (hvt : Tendsto v atTop atTop) :
    Function.Surjective (patchedScale v ρ) :=
  (continuous hρ hvc).surjective (f := patchedScale v ρ)
    (patchedScale.tendsto_atTop hvt) patchedScale.tendsto_atBot

/-- The patched scale is an exact order isomorphism of the real line whenever
the late scale diverges. -/
noncomputable def orderIso (hρ : 0 < ρ) (hvc : Continuous v) (hvs : StrictMono v)
    (hv1 : 0 < v 1) (hvt : Tendsto v atTop atTop) : ℝ ≃o ℝ :=
  (strictMono hρ hvs hv1).orderIsoOfSurjective _ (surjective hρ hvc hvt)

@[simp] theorem orderIso_apply (hρ : 0 < ρ) (hvc : Continuous v) (hvs : StrictMono v)
    (hv1 : 0 < v 1) (hvt : Tendsto v atTop atTop) (r : ℝ) :
    orderIso hρ hvc hvs hv1 hvt r = patchedScale v ρ r := rfl

theorem orderIso_symm_apply_apply (hρ : 0 < ρ) (hvc : Continuous v) (hvs : StrictMono v)
    (hv1 : 0 < v 1) (hvt : Tendsto v atTop atTop) (r : ℝ) :
    (orderIso hρ hvc hvs hv1 hvt).symm (patchedScale v ρ r) = r :=
  (orderIso hρ hvc hvs hv1 hvt).symm_apply_apply r

theorem orderIso_apply_symm_apply (hρ : 0 < ρ) (hvc : Continuous v) (hvs : StrictMono v)
    (hv1 : 0 < v 1) (hvt : Tendsto v atTop atTop) (n : ℝ) :
    patchedScale v ρ ((orderIso hρ hvc hvs hv1 hvt).symm n) = n :=
  (orderIso hρ hvc hvs hv1 hvt).apply_symm_apply n

/-- Ratio one with the original scale: the early patch is invisible at `+∞`. -/
theorem tendsto_div (hf : Tendsto (fun r => v r / f r) atTop (𝓝 1)) :
    Tendsto (fun r => patchedScale v ρ r / f r) atTop (𝓝 1) := by
  apply hf.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  rw [of_one_le hr]

/-- The patched scale has the same regular-variation index as the original. -/
theorem regularlyVaryingAtTop (hv : RegularlyVaryingAtTop f ρ)
    (hf : Tendsto (fun r => v r / f r) atTop (𝓝 1)) :
    RegularlyVaryingAtTop (patchedScale v ρ) ρ :=
  hv.of_tendsto_div (tendsto_div hf)

/-- A continuous patched scale is norm-bounded on every compact interval. -/
theorem exists_norm_le_on_Icc (hρ : 0 < ρ) (hvc : Continuous v) (a b : ℝ) :
    ∃ C : ℝ, ∀ r ∈ Icc a b, ‖patchedScale v ρ r‖ ≤ C :=
  isCompact_Icc.exists_bound_of_continuousOn (continuous hρ hvc).continuousOn

end patchedScale

end PercLib.CriticalLRP.Analysis.ExactScale

namespace PercLib.CriticalLRP.Analysis.RVPosData

open PercLib.CriticalLRP.Analysis PercLib.CriticalLRP.Analysis.ExactScale

variable {f : ℝ → ℝ} {ρ : ℝ} (D : RVPosData f ρ)

/-- The continuous nonnegative average used before strictification. -/
theorem nonneg_unitAverage_clampedFutureInf (r : ℝ) :
    0 ≤ unitAverage D.clampedFutureInf r := by
  apply intervalIntegral.integral_nonneg (by linarith)
  intro t _ht
  exact D.nonneg_clampedFutureInf t

/-- The continuous, strictly increasing, unbounded-below and unbounded-above
late scale. -/
noncomputable def lateScale (D : RVPosData f ρ) : ℝ → ℝ :=
  sublinearShift (unitAverage D.clampedFutureInf) (ρ / 2)

theorem continuous_lateScale : Continuous D.lateScale :=
  sublinearShift.continuous (by linarith [D.pos_index])
    (continuous_unitAverage_of_monotone D.monotone_clampedFutureInf)

theorem strictMono_lateScale : StrictMono D.lateScale :=
  sublinearShift.strictMono (by linarith [D.pos_index])
    (monotone_unitAverage_of_monotone D.monotone_clampedFutureInf)

theorem pos_lateScale {r : ℝ} (hr : 0 < r) : 0 < D.lateScale r :=
  sublinearShift.pos D.nonneg_unitAverage_clampedFutureInf hr

theorem lateScale_one_pos : 0 < D.lateScale 1 := D.pos_lateScale one_pos

theorem tendsto_lateScale_atTop : Tendsto D.lateScale atTop atTop :=
  sublinearShift.tendsto_atTop (by linarith [D.pos_index])
    D.nonneg_unitAverage_clampedFutureInf

theorem tendsto_lateScale_atBot : Tendsto D.lateScale atBot atBot :=
  sublinearShift.tendsto_atBot
    (monotone_unitAverage_of_monotone D.monotone_clampedFutureInf)

theorem tendsto_lateScale_div :
    Tendsto (fun r => D.lateScale r / f r) atTop (𝓝 1) :=
  sublinearShift.tendsto_div D (by linarith [D.pos_index])
    D.tendsto_unitAverage_clampedFutureInf_div

/-- The exact homeomorphic scale.  It is `lateScale` from radius one onward. -/
noncomputable def exactScale (D : RVPosData f ρ) : ℝ → ℝ :=
  patchedScale D.lateScale ρ

theorem exactScale_def : D.exactScale = patchedScale D.lateScale ρ := rfl

theorem exactScale_of_one_le {r : ℝ} (hr : 1 ≤ r) : D.exactScale r = D.lateScale r :=
  patchedScale.of_one_le hr

theorem exactScale_of_nonpos {r : ℝ} (hr : r ≤ 0) : D.exactScale r = r :=
  patchedScale.of_nonpos hr

theorem exactScale_early {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    D.exactScale r = D.exactScale 1 * r ^ ρ :=
  patchedScale.early hr hr1

@[simp] theorem exactScale_zero : D.exactScale 0 = 0 := patchedScale.zero

theorem exactScale_pos {r : ℝ} (hr : 0 < r) : 0 < D.exactScale r :=
  patchedScale.pos D.pos_index D.strictMono_lateScale D.lateScale_one_pos hr

theorem continuous_exactScale : Continuous D.exactScale :=
  patchedScale.continuous D.pos_index D.continuous_lateScale

theorem strictMono_exactScale : StrictMono D.exactScale :=
  patchedScale.strictMono D.pos_index D.strictMono_lateScale D.lateScale_one_pos

theorem surjective_exactScale : Function.Surjective D.exactScale :=
  patchedScale.surjective D.pos_index D.continuous_lateScale D.tendsto_lateScale_atTop

theorem tendsto_exactScale_atTop : Tendsto D.exactScale atTop atTop :=
  patchedScale.tendsto_atTop D.tendsto_lateScale_atTop

theorem tendsto_exactScale_atBot : Tendsto D.exactScale atBot atBot :=
  patchedScale.tendsto_atBot

theorem tendsto_exactScale_div :
    Tendsto (fun r => D.exactScale r / f r) atTop (𝓝 1) :=
  patchedScale.tendsto_div D.tendsto_lateScale_div

theorem regularlyVaryingAtTop_exactScale :
    RegularlyVaryingAtTop D.exactScale ρ :=
  D.rv.of_tendsto_div D.tendsto_exactScale_div

/-- The exact scale as an order isomorphism of the whole real line. -/
noncomputable def exactScaleOrderIso (D : RVPosData f ρ) : ℝ ≃o ℝ :=
  patchedScale.orderIso D.pos_index D.continuous_lateScale D.strictMono_lateScale
    D.lateScale_one_pos D.tendsto_lateScale_atTop

@[simp] theorem exactScaleOrderIso_apply (r : ℝ) :
    D.exactScaleOrderIso r = D.exactScale r := rfl

@[simp] theorem exactScaleOrderIso_symm_apply_apply (r : ℝ) :
    D.exactScaleOrderIso.symm (D.exactScale r) = r :=
  D.exactScaleOrderIso.symm_apply_apply r

@[simp] theorem exactScale_apply_symm_apply (n : ℝ) :
    D.exactScale (D.exactScaleOrderIso.symm n) = n :=
  D.exactScaleOrderIso.apply_symm_apply n

/-- Compact-interval bounds used to control the factor on the transition region. -/
theorem exists_exactScale_norm_le_on_Icc (a b : ℝ) :
    ∃ C : ℝ, ∀ r ∈ Icc a b, ‖D.exactScale r‖ ≤ C :=
  isCompact_Icc.exists_bound_of_continuousOn D.continuous_exactScale.continuousOn

end PercLib.CriticalLRP.Analysis.RVPosData

set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.Analysis.ExactScale.strictifier.continuous
#print axioms PercLib.CriticalLRP.Analysis.ExactScale.strictifier.strictMono
#print axioms PercLib.CriticalLRP.Analysis.ExactScale.strictifier.tendsto_atTop
#print axioms PercLib.CriticalLRP.Analysis.ExactScale.strictifier.tendsto_atBot
#print axioms PercLib.CriticalLRP.Analysis.ExactScale.strictifier.tendsto_div
#print axioms PercLib.CriticalLRP.Analysis.ExactScale.sublinearShift.continuous
#print axioms PercLib.CriticalLRP.Analysis.ExactScale.sublinearShift.strictMono
#print axioms PercLib.CriticalLRP.Analysis.ExactScale.sublinearShift.tendsto_atTop
#print axioms PercLib.CriticalLRP.Analysis.ExactScale.sublinearShift.tendsto_atBot
#print axioms PercLib.CriticalLRP.Analysis.ExactScale.sublinearShift.tendsto_div
#print axioms PercLib.CriticalLRP.Analysis.ExactScale.patchedScale.continuous
#print axioms PercLib.CriticalLRP.Analysis.ExactScale.patchedScale.strictMono
#print axioms PercLib.CriticalLRP.Analysis.ExactScale.patchedScale.pos
#print axioms PercLib.CriticalLRP.Analysis.ExactScale.patchedScale.tendsto_atTop
#print axioms PercLib.CriticalLRP.Analysis.ExactScale.patchedScale.tendsto_atBot
#print axioms PercLib.CriticalLRP.Analysis.ExactScale.patchedScale.surjective
#print axioms PercLib.CriticalLRP.Analysis.ExactScale.patchedScale.orderIso
#print axioms
  PercLib.CriticalLRP.Analysis.ExactScale.patchedScale.orderIso_symm_apply_apply
#print axioms
  PercLib.CriticalLRP.Analysis.ExactScale.patchedScale.orderIso_apply_symm_apply
#print axioms PercLib.CriticalLRP.Analysis.ExactScale.patchedScale.tendsto_div
#print axioms
  PercLib.CriticalLRP.Analysis.ExactScale.patchedScale.regularlyVaryingAtTop
#print axioms
  PercLib.CriticalLRP.Analysis.ExactScale.patchedScale.exists_norm_le_on_Icc
#print axioms
  PercLib.CriticalLRP.Analysis.RVPosData.nonneg_unitAverage_clampedFutureInf
#print axioms PercLib.CriticalLRP.Analysis.RVPosData.continuous_lateScale
#print axioms PercLib.CriticalLRP.Analysis.RVPosData.strictMono_lateScale
#print axioms PercLib.CriticalLRP.Analysis.RVPosData.tendsto_lateScale_atTop
#print axioms PercLib.CriticalLRP.Analysis.RVPosData.tendsto_lateScale_atBot
#print axioms PercLib.CriticalLRP.Analysis.RVPosData.tendsto_lateScale_div
#print axioms PercLib.CriticalLRP.Analysis.RVPosData.exactScale_early
#print axioms PercLib.CriticalLRP.Analysis.RVPosData.exactScale_pos
#print axioms PercLib.CriticalLRP.Analysis.RVPosData.continuous_exactScale
#print axioms PercLib.CriticalLRP.Analysis.RVPosData.strictMono_exactScale
#print axioms PercLib.CriticalLRP.Analysis.RVPosData.surjective_exactScale
#print axioms PercLib.CriticalLRP.Analysis.RVPosData.tendsto_exactScale_div
#print axioms
  PercLib.CriticalLRP.Analysis.RVPosData.regularlyVaryingAtTop_exactScale
#print axioms PercLib.CriticalLRP.Analysis.RVPosData.tendsto_exactScale_atTop
#print axioms PercLib.CriticalLRP.Analysis.RVPosData.tendsto_exactScale_atBot
#print axioms PercLib.CriticalLRP.Analysis.RVPosData.exactScaleOrderIso
#print axioms
  PercLib.CriticalLRP.Analysis.RVPosData.exactScaleOrderIso_symm_apply_apply
#print axioms
  PercLib.CriticalLRP.Analysis.RVPosData.exactScale_apply_symm_apply
#print axioms
  PercLib.CriticalLRP.Analysis.RVPosData.exists_exactScale_norm_le_on_Icc
