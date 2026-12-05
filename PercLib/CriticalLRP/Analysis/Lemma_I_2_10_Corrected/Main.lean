module

public import PercLib.CriticalLRP.Analysis.KaramataGlobal

/-! # Corrected Karamata I.2.10 branches and literal counterexamples -/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology

namespace HutchcroftI.KaramataI210Audit

open PercLib.CriticalLRP.Analysis

set_option autoImplicit false
set_option linter.hashCommand false

/-- An `(x - 1)⁻²` singularity on `(1,2]` prevents interval integrability.
This is the early-endpoint obstruction omitted by the published RV-alone wording. -/
theorem not_intervalIntegrable_one_two_of_eq_singular {f : ℝ → ℝ}
    (hf : EqOn f (fun x : ℝ => ((x - 1) ^ 2)⁻¹) (Ioc 1 2)) :
    ¬ IntervalIntegrable f volume 1 2 := by
  intro hfi
  have hq : IntervalIntegrable (fun x : ℝ => ((x - 1) ^ 2)⁻¹) volume 1 2 := by
    apply hfi.congr
    intro x hx
    apply hf
    simpa [uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hx
  have hinv : IntervalIntegrable (fun x : ℝ => (x - 1)⁻¹) volume 1 2 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hq ⊢
    refine hq.mono' ((measurable_id.sub measurable_const).inv.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hd : 0 < x - 1 := sub_pos.2 hx.1
    have hd1 : x - 1 ≤ 1 := by linarith [hx.2]
    have hp : 0 < (x - 1) ^ 2 := sq_pos_of_pos hd
    have hsquare : (x - 1) ^ 2 ≤ x - 1 := by nlinarith
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos hd]
    simpa [one_div] using one_div_le_one_div_of_le hp hsquare
  have hc := (intervalIntegrable_sub_inv_iff (a := (1 : ℝ)) (b := 2) (c := 1)).1 hinv
  norm_num [uIcc_of_le] at hc

/-- RV of index zero does not imply the literal from-one primitive asymptotic.
The obstruction is entirely below the fixed cutoff `2`; the late tail is exactly `1`. -/
theorem primitive_counterexample :
    ∃ f : ℝ → ℝ, Measurable f ∧ RegularlyVaryingAtTop f 0 ∧
      ¬ Tendsto (fun R => (∫ s in 1..R, f s) / (R * f R)) atTop
        (𝓝 (1 / ((0 : ℝ) + 1))) := by
  let f : ℝ → ℝ := fun x => if x ≤ 2 then ((x - 1) ^ 2)⁻¹ else 1
  have hmeas : Measurable f := by
    apply Measurable.ite
    · exact measurableSet_le measurable_id measurable_const
    · exact ((measurable_id.sub measurable_const).pow_const 2).inv
    · exact measurable_const
  have hrv : RegularlyVaryingAtTop f 0 := by
    constructor
    · filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
      simp [f, not_le_of_gt hx]
    · intro l hl
      have hscale : Tendsto (fun x : ℝ => l * x) atTop atTop :=
        (tendsto_const_mul_atTop_of_pos hl).2 tendsto_id
      have heq : (fun x => f (l * x) / f x) =ᶠ[atTop] fun _ => (1 : ℝ) := by
        filter_upwards [eventually_gt_atTop (2 : ℝ),
          hscale.eventually (eventually_gt_atTop (2 : ℝ))] with x hx hlx
        simp [f, not_le_of_gt hx, not_le_of_gt hlx]
      have hlim : Tendsto (fun x => f (l * x) / f x) atTop (𝓝 1) :=
        tendsto_const_nhds.congr' heq.symm
      simpa using hlim
  have hnot : ∀ R : ℝ, 2 ≤ R → ¬ IntervalIntegrable f volume 1 R := by
    intro R hR hfi
    apply not_intervalIntegrable_one_two_of_eq_singular
      (f := f) (fun x hx => by simp [f, hx.2])
    apply hfi.mono_set
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2),
      uIcc_of_le (by linarith : (1 : ℝ) ≤ R)]
    exact Icc_subset_Icc_right hR
  have hzero : Tendsto (fun R => (∫ s in 1..R, f s) / (R * f R)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    symm
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
    rw [intervalIntegral.integral_undef (hnot R hR), zero_div]
  refine ⟨f, hmeas, hrv, fun hlim => ?_⟩
  have h01 := tendsto_nhds_unique hzero hlim
  norm_num at h01

/-- RV of index `-2` does not imply integrability from every positive radius.
Again the late tail is an exact power and the only bad interval is below `2`. -/
theorem tail_integrability_counterexample :
    ∃ f : ℝ → ℝ, Measurable f ∧ RegularlyVaryingAtTop f (-2) ∧
      ¬ IntegrableOn f (Ioi 1) volume := by
  let f : ℝ → ℝ := fun x => if x ≤ 2 then ((x - 1) ^ 2)⁻¹ else (x ^ 2)⁻¹
  have hmeas : Measurable f := by
    apply Measurable.ite
    · exact measurableSet_le measurable_id measurable_const
    · exact ((measurable_id.sub measurable_const).pow_const 2).inv
    · exact (measurable_id.pow_const 2).inv
  have hrv : RegularlyVaryingAtTop f (-2) := by
    constructor
    · filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
      have hx0 : x ≠ 0 := by linarith
      simp [f, not_le_of_gt hx, hx0]
    · intro l hl
      have hscale : Tendsto (fun x : ℝ => l * x) atTop atTop :=
        (tendsto_const_mul_atTop_of_pos hl).2 tendsto_id
      have heq : (fun x => f (l * x) / f x) =ᶠ[atTop] fun _ => l ^ (-2 : ℝ) := by
        filter_upwards [eventually_gt_atTop (2 : ℝ),
          hscale.eventually (eventually_gt_atTop (2 : ℝ))] with x hx hlx
        have hx0 : x ≠ 0 := by linarith
        have hl0 : l ≠ 0 := ne_of_gt hl
        simp only [f, not_le_of_gt hx, not_le_of_gt hlx, ↓reduceIte, mul_pow]
        rw [show l ^ (-2 : ℝ) = (l ^ (2 : ℕ))⁻¹ by
          rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hl.le]
          simp]
        field_simp
      exact tendsto_const_nhds.congr' heq.symm
  refine ⟨f, hmeas, hrv, fun hi => ?_⟩
  apply not_intervalIntegrable_one_two_of_eq_singular
    (f := f) (fun x hx => by simp [f, hx.2])
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  exact hi.mono_set Ioc_subset_Ioi_self

/-- Corrected primitive branch with its minimal fixed-endpoint regularity premise.
Regular variation supplies the tail sign and tail-local integrability; no positivity
or separate Potter-bounds premise is assumed. -/
theorem corrected_primitive_from_one {f : ℝ → ℝ} {α : ℝ} (hα : -1 < α)
    (hmeas : Measurable f) (hrv : RegularlyVaryingAtTop f α)
    (hloc : ∀ x y : ℝ, 1 ≤ x → x ≤ y → IntervalIntegrable f volume x y) :
    Tendsto (fun R => (∫ s in 1..R, f s) / (R * f R)) atTop
      (𝓝 (1 / (α + 1))) :=
  KaramataSourceAudit.primitive_from_one hα hmeas hrv hloc

/-- Corrected negative-index branch. The global positive-axis local-integrability
premise is used only to make the tails integrable at every `R > 0`; the ratio
limit itself needs just a sufficiently large initial tail. -/
theorem corrected_tail {f : ℝ → ℝ} {α : ℝ} (hα : α < -1)
    (hmeas : Measurable f) (hloc : LocallyIntegrableOn f (Ioi 0))
    (hrv : RegularlyVaryingAtTop f α) :
    (∀ R : ℝ, 0 < R → IntegrableOn f (Ioi R)) ∧
      Tendsto (fun R => (∫ s in Ioi R, f s) / (R * f R)) atTop
        (𝓝 (-1 / (α + 1))) :=
  KaramataSourceAudit.tail_global hα hmeas hloc hrv

#check not_intervalIntegrable_one_two_of_eq_singular
#check primitive_counterexample
#check tail_integrability_counterexample
#check corrected_primitive_from_one
#check corrected_tail

#print axioms not_intervalIntegrable_one_two_of_eq_singular
#print axioms primitive_counterexample
#print axioms tail_integrability_counterexample
#print axioms corrected_primitive_from_one
#print axioms corrected_tail

end HutchcroftI.KaramataI210Audit
