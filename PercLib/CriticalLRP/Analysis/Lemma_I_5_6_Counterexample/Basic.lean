/-
Adversarial audit of Hutchcroft Lemma I.5.6.

The literal statement imposes no hypothesis on the second error δ₂. This file
packages a counterexample with all the remaining analytic hypotheses, global
positivity of h on (0, ∞), measurable δ₂, and the explicit limit δ₂ → -1.
The analytic calculations are reused from the checked production obstruction.
-/
module

public import PercLib.CriticalLRP.Analysis.Lemma_I_5_6_Obstruction

/-! # A literal two-error counterexample to Lemma I.5.6 -/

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

/-- The literal unconstrained-second-error reading of the divergent branch of
Lemma I.5.6 is false, even if δ₂ is required to be measurable and to have a
finite limit. The witness has h(r)=r>0 for every r>0, δ₁=0,
δ₂(r)=-1+3/r → -1, and f(r)=2r log(r)+3>0 for every r>0.

Every displayed source hypothesis other than the omitted vanishing condition
on δ₂ holds. Nevertheless, for every positive choice of the initial radius,
the ratio asserted to tend to 1 tends instead to 2. -/
theorem literal_unconstrained_delta_two_false :
    ∃ (f f' h δ₁ δ₂ : ℝ → ℝ) (a : ℝ),
      0 < a ∧ Measurable h ∧ RegularlyVaryingAtTop h a ∧
      (∀ x : ℝ, 0 < x → 0 < h x) ∧
      (∀ x : ℝ, 0 < x → 0 < f x) ∧
      (∀ x : ℝ, 0 < x → HasDerivAt f (f' x) x) ∧
      IsLogErrorFunction δ₁ ∧ Measurable δ₂ ∧
      Tendsto δ₂ atTop (𝓝 (-1)) ∧
      (∀ x : ℝ, 0 < x →
        f' x = ((1 - δ₁ x) * a * f x + (1 - δ₂ x) * h x) / x) ∧
      (∀ᶠ x in atTop, 0 < (1 - δ₂ x) * h x) ∧
      RegularlyVaryingAtTop (fun x => (1 - δ₂ x) * h x) a ∧
      (LogarithmicallyIntegrable (fun r => (1 - δ₂ r) * h r / r ^ a) ↔
        LogarithmicallyIntegrable (fun r => h r / r ^ a)) ∧
      ¬ LogarithmicallyIntegrable (fun r => h r / r ^ a) ∧
      ∀ r₀ : ℝ, 0 < r₀ → ¬ Tendsto (fun r => f r / (r ^ a *
        ∫ s in r₀..r, h s / s ^ (a + 1))) atTop (𝓝 1) := by
  let f : ℝ → ℝ := fun r => 2 * r * Real.log r + 3
  let f' : ℝ → ℝ := fun r => 2 * Real.log r + 2
  let h : ℝ → ℝ := fun r => r
  let δ₁ : ℝ → ℝ := fun _ => 0
  let δ₂ : ℝ → ℝ := fun r => -1 + 3 / r
  let H : ℝ → ℝ := fun r => 2 * r - 3
  have hdriver : ∀ x : ℝ, 0 < x → (1 - δ₂ x) * h x = H x := by
    intro x hx
    dsimp [δ₂, h, H]
    field_simp [hx.ne']
    ring
  have hδ₁ : IsLogErrorFunction δ₁ := by
    refine ⟨⟨?_, 1, one_pos, ?_⟩, tendsto_const_nhds⟩
    · exact measurable_const
    · have hzero : (fun r : ℝ => |δ₁ r| / r) = (fun _ => (0 : ℝ)) := by
        funext r
        simp [δ₁]
      rw [hzero]
      exact integrableOn_zero
  have hδ₂m : Measurable δ₂ := by
    exact measurable_const.add (measurable_const.div measurable_id)
  have hδ₂lim : Tendsto δ₂ atTop (𝓝 (-1)) := by
    have ht : Tendsto (fun r : ℝ => (-1 : ℝ) + 3 / r) atTop (𝓝 (-1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    simpa [δ₂] using ht
  have hHpos : ∀ᶠ x in atTop, 0 < H x := by
    filter_upwards [eventually_gt_atTop ((3 : ℝ) / 2)] with x hx
    dsimp [H]
    linarith
  have hneH : ¬ LogarithmicallyIntegrable (fun r : ℝ => H r / r ^ (1 : ℝ)) :=
    not_logarithmicallyIntegrable_of_tendsto_pos two_pos tendsto_counter_driver_div
  have hneh : ¬ LogarithmicallyIntegrable (fun r : ℝ => h r / r ^ (1 : ℝ)) := by
    exact not_logarithmicallyIntegrable_of_tendsto_pos one_pos tendsto_counter_h_div
  have hode : ∀ x : ℝ, 0 < x →
      f' x = ((1 - δ₁ x) * (1 : ℝ) * f x + (1 - δ₂ x) * h x) / x := by
    intro x hx
    rw [hdriver x hx]
    exact counter_ode x hx
  refine ⟨f, f', h, δ₁, δ₂, 1, one_pos, measurable_id,
    regularlyVaryingAtTop_id_one, ?_, ?_, ?_, hδ₁, hδ₂m, hδ₂lim, hode, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact hx
  · intro x hx
    exact counter_f_pos x hx
  · intro x hx
    exact counter_hasDerivAt x hx
  · filter_upwards [hHpos, eventually_gt_atTop (0 : ℝ)] with x hHx hx
    rw [hdriver x hx]
    exact hHx
  · refine ⟨?_, fun l hl => ?_⟩
    · filter_upwards [hHpos, eventually_gt_atTop (0 : ℝ)] with x hHx hx
      rw [hdriver x hx]
      exact hHx.ne'
    · have hlim := regularlyVaryingAtTop_two_mul_sub.2 l hl
      apply hlim.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [hdriver (l * x) (mul_pos hl hx), hdriver x hx]
  · constructor
    · intro hlog
      have heq : (fun r : ℝ => (1 - δ₂ r) * h r / r ^ (1 : ℝ)) =ᶠ[atTop]
          (fun r => H r / r ^ (1 : ℝ)) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [hdriver x hx]
      have hm : Measurable (fun r : ℝ => H r / r ^ (1 : ℝ)) :=
        ((measurable_const.mul measurable_id).sub measurable_const).div (by fun_prop)
      have hlogH := hlog.congr_of_eventuallyEq heq hm
      exact (hneH hlogH).elim
    · intro hlog
      exact (hneh hlog).elim
  · exact hneh
  · intro r₀ hr₀ hlim
    have htwo := tendsto_counter_ratio (r₀ := r₀) hr₀
    have heq : (1 : ℝ) = 2 := tendsto_nhds_unique hlim htwo
    norm_num at heq

end PercLib.CriticalLRP.Analysis.I56Literal
