module

public import PercLib.CriticalLRP.Analysis.Lemma_I_5_6_Counterexample.Basic

/-! # Consequences for the literal logarithmic specialization -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

@[expose] public section

open Filter Set MeasureTheory Real
open scoped Topology

namespace PercLib.CriticalLRP.Analysis.I56Literal

open PercLib.CriticalLRP.Analysis.I56Driver

/-- The same literal counterexample also refutes the last sentence of Lemma
I.5.6.  Its driver is h(r)=r ∼ 1*r^1, but the normalized solution tends to 2,
not 1.  There is no restriction on the initial radius in this statement. -/
theorem literal_unconstrained_delta_two_log_false :
    ∃ (f f' h δ₁ δ₂ : ℝ → ℝ) (a A : ℝ),
      0 < a ∧ 0 < A ∧ Measurable h ∧ RegularlyVaryingAtTop h a ∧
      (∀ x : ℝ, 0 < x → 0 < h x) ∧
      (∀ x : ℝ, 0 < x → 0 < f x) ∧
      (∀ x : ℝ, 0 < x → HasDerivAt f (f' x) x) ∧
      IsLogErrorFunction δ₁ ∧ Measurable δ₂ ∧
      Tendsto δ₂ atTop (𝓝 (-1)) ∧
      (∀ x : ℝ, 0 < x →
        f' x = ((1 - δ₁ x) * a * f x + (1 - δ₂ x) * h x) / x) ∧
      Tendsto (fun r => h r / (A * r ^ a)) atTop (𝓝 1) ∧
      Tendsto (fun r => f r / (A * r ^ a * Real.log r)) atTop (𝓝 2) ∧
      ¬ Tendsto (fun r => f r / (A * r ^ a * Real.log r)) atTop (𝓝 1) := by
  let f : ℝ → ℝ := fun r => 2 * r * Real.log r + 3
  let f' : ℝ → ℝ := fun r => 2 * Real.log r + 2
  let h : ℝ → ℝ := fun r => r
  let δ₁ : ℝ → ℝ := fun _ => 0
  let δ₂ : ℝ → ℝ := fun r => -1 + 3 / r
  have hδ₁ : IsLogErrorFunction δ₁ := by
    refine ⟨⟨measurable_const, 1, one_pos, ?_⟩, tendsto_const_nhds⟩
    have hzero : (fun r : ℝ => |δ₁ r| / r) = (fun _ => (0 : ℝ)) := by
      funext r
      simp [δ₁]
    rw [hzero]
    exact integrableOn_zero
  have hδ₂m : Measurable δ₂ :=
    measurable_const.add (measurable_const.div measurable_id)
  have hδ₂lim : Tendsto δ₂ atTop (𝓝 (-1)) := by
    have ht : Tendsto (fun r : ℝ => (-1 : ℝ) + 3 / r) atTop (𝓝 (-1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    simpa [δ₂] using ht
  have hhA : Tendsto (fun r => h r / ((1 : ℝ) * r ^ (1 : ℝ))) atTop (𝓝 1) := by
    simpa [h] using tendsto_counter_h_div
  have hprod : Tendsto (fun r : ℝ => r * Real.log r) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop
  have hzero : Tendsto (fun r : ℝ => 3 / (r * Real.log r)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hprod
  have htwo : Tendsto (fun r => f r / ((1 : ℝ) * r ^ (1 : ℝ) * Real.log r))
      atTop (𝓝 2) := by
    have heq : (fun r => f r / ((1 : ℝ) * r ^ (1 : ℝ) * Real.log r)) =ᶠ[atTop]
        (fun r : ℝ => 2 + 3 / (r * Real.log r)) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
      have hr0 : 0 < r := zero_lt_one.trans hr
      have hlog : Real.log r ≠ 0 := ne_of_gt (Real.log_pos hr)
      dsimp [f]
      rw [Real.rpow_one]
      field_simp [hr0.ne', hlog]
    have hlim : Tendsto (fun r : ℝ => 2 + 3 / (r * Real.log r)) atTop (𝓝 (2 + 0)) :=
      tendsto_const_nhds.add hzero
    rw [add_zero] at hlim
    exact hlim.congr' heq.symm
  have hone : ¬ Tendsto (fun r => f r / ((1 : ℝ) * r ^ (1 : ℝ) * Real.log r))
      atTop (𝓝 1) := by
    intro hlim
    have heq : (1 : ℝ) = 2 := tendsto_nhds_unique hlim htwo
    norm_num at heq
  refine ⟨f, f', h, δ₁, δ₂, 1, 1, one_pos, one_pos, measurable_id,
    regularlyVaryingAtTop_id_one, ?_, ?_, ?_, hδ₁, hδ₂m, hδ₂lim, ?_, hhA, htwo, hone⟩
  · intro x hx
    exact hx
  · intro x hx
    exact counter_f_pos x hx
  · intro x hx
    exact counter_hasDerivAt x hx
  · intro x hx
    dsimp [f, f', h, δ₁, δ₂]
    field_simp [hx.ne']
    ring

/-- The proposed shifted, constant-δ₂ model is a counterexample under the
project's eventual-positivity convention for h.  The global-positive model in
`literal_unconstrained_delta_two_false` is needed only if "positive h" is read
as positivity at every positive radius. -/
theorem proposed_shifted_constant_delta_two_log_false :
    ∃ (f f' h δ₁ δ₂ : ℝ → ℝ) (a A : ℝ),
      0 < a ∧ 0 < A ∧ Measurable h ∧ RegularlyVaryingAtTop h a ∧
      (∀ᶠ x in atTop, 0 < h x) ∧
      (∀ x : ℝ, 0 < x → 0 < f x) ∧
      (∀ x : ℝ, 0 < x → HasDerivAt f (f' x) x) ∧
      IsLogErrorFunction δ₁ ∧ Measurable δ₂ ∧
      Tendsto δ₂ atTop (𝓝 (-1)) ∧
      (∀ x : ℝ, 0 < x →
        f' x = ((1 - δ₁ x) * a * f x + (1 - δ₂ x) * h x) / x) ∧
      (∀ᶠ x in atTop, 0 < (1 - δ₂ x) * h x) ∧
      ¬ LogarithmicallyIntegrable (fun r => h r / r ^ a) ∧
      ¬ LogarithmicallyIntegrable (fun r => (1 - δ₂ r) * h r / r ^ a) ∧
      Tendsto (fun r => h r / (A * r ^ a)) atTop (𝓝 1) ∧
      Tendsto (fun r => f r / (A * r ^ a * Real.log r)) atTop (𝓝 2) ∧
      ¬ Tendsto (fun r => f r / (A * r ^ a * Real.log r)) atTop (𝓝 1) := by
  let f : ℝ → ℝ := fun r => 2 * r * Real.log r + 3
  let f' : ℝ → ℝ := fun r => 2 * Real.log r + 2
  let h : ℝ → ℝ := fun r => r - 3 / 2
  let δ₁ : ℝ → ℝ := fun _ => 0
  let δ₂ : ℝ → ℝ := fun _ => -1
  have hdiv : Tendsto (fun r => h r / r ^ (1 : ℝ)) atTop (𝓝 1) := by
    have heq : (fun r => h r / r ^ (1 : ℝ)) =ᶠ[atTop]
        (fun r : ℝ => 1 - (3 / 2) / r) := by
      filter_upwards [eventually_ne_atTop (0 : ℝ)] with r hr
      dsimp [h]
      rw [Real.rpow_one]
      field_simp [hr]
    have hlim : Tendsto (fun r : ℝ => 1 - (3 / 2) / r) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero] at hlim
    exact hlim.congr' heq.symm
  have hrv : RegularlyVaryingAtTop h 1 := by
    apply RegularlyVaryingAtTop.of_tendsto_div regularlyVaryingAtTop_id_one
    simpa only [Real.rpow_one] using hdiv
  have hnot : ¬ LogarithmicallyIntegrable (fun r => h r / r ^ (1 : ℝ)) :=
    not_logarithmicallyIntegrable_of_tendsto_pos one_pos hdiv
  have hnotH : ¬ LogarithmicallyIntegrable
      (fun r => (1 - δ₂ r) * h r / r ^ (1 : ℝ)) := by
    have hlim : Tendsto (fun r => (1 - δ₂ r) * h r / r ^ (1 : ℝ)) atTop (𝓝 2) := by
      apply tendsto_counter_driver_div.congr'
      filter_upwards with r
      dsimp [h, δ₂]
      rw [Real.rpow_one]
      ring
    exact not_logarithmicallyIntegrable_of_tendsto_pos two_pos hlim
  have hδ₁ : IsLogErrorFunction δ₁ := by
    refine ⟨⟨measurable_const, 1, one_pos, ?_⟩, tendsto_const_nhds⟩
    have hzero : (fun r : ℝ => |δ₁ r| / r) = (fun _ => (0 : ℝ)) := by
      funext r
      simp [δ₁]
    rw [hzero]
    exact integrableOn_zero
  have hprod : Tendsto (fun r : ℝ => r * Real.log r) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop
  have hzero : Tendsto (fun r : ℝ => 3 / (r * Real.log r)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hprod
  have htwo : Tendsto (fun r => f r / ((1 : ℝ) * r ^ (1 : ℝ) * Real.log r))
      atTop (𝓝 2) := by
    have heq : (fun r => f r / ((1 : ℝ) * r ^ (1 : ℝ) * Real.log r)) =ᶠ[atTop]
        (fun r : ℝ => 2 + 3 / (r * Real.log r)) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
      have hr0 : 0 < r := zero_lt_one.trans hr
      have hlog : Real.log r ≠ 0 := ne_of_gt (Real.log_pos hr)
      dsimp [f]
      rw [Real.rpow_one]
      field_simp [hr0.ne', hlog]
    have hlim : Tendsto (fun r : ℝ => 2 + 3 / (r * Real.log r)) atTop (𝓝 (2 + 0)) :=
      tendsto_const_nhds.add hzero
    rw [add_zero] at hlim
    exact hlim.congr' heq.symm
  have hone : ¬ Tendsto (fun r => f r / ((1 : ℝ) * r ^ (1 : ℝ) * Real.log r))
      atTop (𝓝 1) := by
    intro hlim
    have heq : (1 : ℝ) = 2 := tendsto_nhds_unique hlim htwo
    norm_num at heq
  refine ⟨f, f', h, δ₁, δ₂, 1, 1, one_pos, one_pos,
    measurable_id.sub measurable_const, hrv, ?_, ?_, ?_, hδ₁, measurable_const,
    tendsto_const_nhds, ?_, ?_, hnot, hnotH, ?_, htwo, hone⟩
  · filter_upwards [eventually_gt_atTop ((3 : ℝ) / 2)] with r hr
    dsimp [h]
    linarith
  · intro x hx
    exact counter_f_pos x hx
  · intro x hx
    exact counter_hasDerivAt x hx
  · intro x hx
    dsimp [f, f', h, δ₁, δ₂]
    field_simp [hx.ne']
    ring
  · filter_upwards [eventually_gt_atTop ((3 : ℝ) / 2)] with r hr
    dsimp [h, δ₂]
    linarith
  · simpa using hdiv

end PercLib.CriticalLRP.Analysis.I56Literal
