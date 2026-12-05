/-
Integrated from `.ultramath/smx9fpg1a/m1/RVMonotoneRegularization/Defs.lean` after
independent strict coordinator compilation of the full dependency chain at
base 02feb43807cc159ad3ae2fb37bae8b8dfab7a480.
-/
/-
Generic monotone regularization of a positive-index regularly varying function.
The running infimum over the future is monotone above the positivity threshold and
is asymptotic to the original function. No continuity or exact inverse is asserted.
-/
module

public import PercLib.CriticalLRP.Analysis.GeneralInverse
public import PercLib.CriticalLRP.Analysis.UniformConvergence
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Running-infimum regularization of positive-index regular variation -/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace PercLib.CriticalLRP.Analysis

/-- The infimum of all future values. Properties are proved above the threshold
carried by `RVPosData`. -/
noncomputable def RVPosData.futureInf {f : ℝ → ℝ} {ρ : ℝ}
    (_D : RVPosData f ρ) (x : ℝ) : ℝ :=
  sInf (f '' Ici x)

namespace RVPosData
variable {f : ℝ → ℝ} {ρ : ℝ} (D : RVPosData f ρ)

/-- Future values above the threshold are bounded below by zero. -/
theorem bddBelow_image_Ioi_tail {x : ℝ} (hx : D.threshold ≤ x) :
    BddBelow (f '' Ici x) := by
  refine ⟨0, ?_⟩
  rintro z ⟨t, ht, rfl⟩
  exact (D.pos_above t (le_trans hx ht)).le

/-- The running infimum is nonnegative above the threshold. -/
theorem zero_le_futureInf {x : ℝ} (hx : D.threshold ≤ x) :
    0 ≤ D.futureInf x := by
  rw [futureInf]
  exact le_csInf (nonempty_Ici.image f) (fun z hz => by
    obtain ⟨t, ht, rfl⟩ := hz
    exact (D.pos_above t (le_trans hx ht)).le)

/-- The running infimum is at most the current value. -/
theorem futureInf_le_self {x : ℝ} (hx : D.threshold ≤ x) :
    D.futureInf x ≤ f x := by
  rw [futureInf]
  exact csInf_le (D.bddBelow_image_Ioi_tail hx) (mem_image_of_mem f (mem_Ici.mpr le_rfl))

/-- The running infimum is nondecreasing above the threshold. -/
theorem monotoneOn_futureInf : MonotoneOn D.futureInf (Ici D.threshold) := by
  intro x hx y _hxy hy
  rw [futureInf, futureInf]
  apply csInf_le_csInf (D.bddBelow_image_Ioi_tail hx) (nonempty_Ici.image f)
  exact image_mono (Ici_subset_Ici.mpr hy)

/-- On the tail, the future infimum is bounded below by any common lower bound
for all later values. -/
theorem le_futureInf_of_forall {x b : ℝ} (_hx : D.threshold ≤ x)
    (h : ∀ t : ℝ, x ≤ t → b ≤ f t) : b ≤ D.futureInf x := by
  rw [futureInf]
  apply le_csInf (nonempty_Ici.image f)
  rintro z ⟨t, ht, rfl⟩
  exact h t ht

/-- **Monotone regular variation.** The running infimum over the future is
asymptotic to a measurable, eventually positive function which is regularly
varying of positive index. -/
theorem tendsto_futureInf_div (D : RVPosData f ρ) :
    Tendsto (fun x : ℝ => D.futureInf x / f x) atTop (𝓝 1) := by
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < f x :=
    eventually_atTop.2 ⟨D.threshold, fun _ hx => D.pos_above _ hx⟩
  have hq : 0 < ρ - D.eps := sub_pos.mpr D.eps_lt
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · let η : ℝ := (1 - b) / 2
    have hη : 0 < η := by dsimp [η]; linarith
    let L : ℝ := max 2 ((2 / (1 - D.eps)) ^ (1 / (ρ - D.eps)))
    have hL : 2 ≤ L := le_max_left _ _
    have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL
    have hLp : (2 / (1 - D.eps)) ^ (1 / (ρ - D.eps)) ≤ L := le_max_right _ _
    have hc : 0 < 1 - D.eps := by linarith [D.eps_le_half]
    have hLpow : 2 / (1 - D.eps) ≤ L ^ (ρ - D.eps) := by
      calc
        2 / (1 - D.eps) = ((2 / (1 - D.eps)) ^ (1 / (ρ - D.eps))) ^ (ρ - D.eps) := by
          rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 / (1 - D.eps)),
            one_div_mul_cancel hq.ne', Real.rpow_one]
        _ ≤ L ^ (ρ - D.eps) := Real.rpow_le_rpow (by positivity) hLp hq.le
    have hcoef : 2 ≤ (1 - D.eps) * L ^ (ρ - D.eps) := by
      have heq := (div_le_iff₀ hc).mp hLpow
      nlinarith
    obtain ⟨X, hX1, hX⟩ := hasLocalUniformRatio_of_regularlyVarying
      D.measurable_f D.rv hpos (L - 1) (by linarith) η hη
    filter_upwards [eventually_ge_atTop (max D.threshold X), hpos] with x hx hfx
    have hxT : D.threshold ≤ x := le_trans (le_max_left _ _) hx
    have hxX : X ≤ x := le_trans (le_max_right _ _) hx
    have hx0 : 0 < x := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one D.one_le_threshold) hxT
    have hbound : ∀ t : ℝ, x ≤ t → (1 - η) * f x ≤ f t := by
      intro t hxt
      rcases le_or_gt t (L * x) with htn | htf
      · let l : ℝ := t / x
        have hl : l ∈ Icc (1 : ℝ) L := by
          refine ⟨(one_le_div hx0).mpr hxt, (div_le_iff₀ hx0).mpr htn⟩
        have hu := hX x hxX l (by simpa using hl)
        have hlu : -η ≤ f (l * x) / f x - l ^ ρ := neg_le_of_abs_le hu
        have hlpow : (1 : ℝ) ≤ l ^ ρ := Real.one_le_rpow hl.1 D.pos_index.le
        have heq : l * x = t := by dsimp [l]; exact div_mul_cancel₀ t hx0.ne'
        rw [heq] at hlu
        have hratio : 1 - η ≤ f t / f x := by linarith
        exact (le_div_iff₀ hfx).mp hratio
      · have hLxt : L * x ≤ t := htf.le
        have hp := (D.potter t x hxT hxt).1
        rw [abs_of_pos (D.pos_above x hxT),
          abs_of_pos (D.pos_above t (le_trans hxT hxt))] at hp
        have hLratio : L ≤ t / x := (le_div_iff₀ hx0).mpr hLxt
        have hpow : L ^ (ρ - D.eps) ≤ (t / x) ^ (ρ - D.eps) :=
          Real.rpow_le_rpow hLpos.le hLratio hq.le
        have hprod : 2 ≤ (1 - D.eps) * (t / x) ^ (ρ - D.eps) := by nlinarith
        have hfx0 : 0 ≤ f x := hfx.le
        have hone : 1 - η ≤ 2 := by dsimp [η]; linarith
        calc
          (1 - η) * f x ≤ 2 * f x := mul_le_mul_of_nonneg_right hone hfx0
          _ ≤ ((1 - D.eps) * (t / x) ^ (ρ - D.eps)) * f x :=
            mul_le_mul_of_nonneg_right hprod hfx0
          _ = (1 - D.eps) * (t / x) ^ (ρ - D.eps) * f x := by ring
          _ ≤ f t := hp
    have hinf := D.le_futureInf_of_forall hxT hbound
    rw [lt_div_iff₀ hfx]
    have hbetter : b < 1 - η := by dsimp [η]; linarith
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hbetter hfx) hinf
  · filter_upwards [eventually_ge_atTop D.threshold, hpos] with x hx hfx
    have hle := D.futureInf_le_self hx
    rw [div_lt_iff₀ hfx]
    exact lt_of_le_of_lt hle (by nlinarith [lt_mul_of_one_lt_right hfx hb])

/-- The monotone regularization is eventually positive. -/
theorem eventually_pos_futureInf : ∀ᶠ x : ℝ in atTop, 0 < D.futureInf x := by
  have h := D.tendsto_futureInf_div.eventually (eventually_gt_nhds zero_lt_one)
  filter_upwards [h, eventually_ge_atTop D.threshold] with x hx hxT
  have hfx : 0 < f x := D.pos_above x hxT
  by_contra hnot
  have hfi : D.futureInf x = 0 := le_antisymm (le_of_not_gt hnot) (D.zero_le_futureInf hxT)
  rw [hfi, zero_div] at hx
  exact (lt_irrefl (0 : ℝ)) hx

/-- The running infimum itself is regularly varying with the same index. -/
theorem regularlyVaryingAtTop_futureInf :
    RegularlyVaryingAtTop D.futureInf ρ :=
  D.rv.of_tendsto_div D.tendsto_futureInf_div

end RVPosData
end PercLib.CriticalLRP.Analysis

set_option linter.hashCommand false
#print axioms PercLib.CriticalLRP.Analysis.RVPosData.monotoneOn_futureInf
#print axioms PercLib.CriticalLRP.Analysis.RVPosData.tendsto_futureInf_div
#print axioms PercLib.CriticalLRP.Analysis.RVPosData.eventually_pos_futureInf
#print axioms PercLib.CriticalLRP.Analysis.RVPosData.regularlyVaryingAtTop_futureInf


namespace PercLib.CriticalLRP.Analysis
open Filter Set MeasureTheory
open scoped Topology

/-- The unit interval moving average of a real function. -/
noncomputable def unitAverage (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in x..x + 1, f t

namespace RVPosData
variable {f : ℝ → ℝ} {ρ : ℝ} (D : RVPosData f ρ)

/-- Clamp the future infimum to its initial value below the threshold. -/
noncomputable def clampedFutureInf (D : RVPosData f ρ) (x : ℝ) : ℝ :=
  D.futureInf (max x D.threshold)

theorem clampedFutureInf_eq {x : ℝ} (hx : D.threshold ≤ x) :
    D.clampedFutureInf x = D.futureInf x := by
  simp [clampedFutureInf, max_eq_left hx]

theorem monotone_clampedFutureInf : Monotone D.clampedFutureInf := by
  intro x y hxy
  exact D.monotoneOn_futureInf (le_max_right _ _) (le_max_right _ _)
    (max_le_max hxy le_rfl)

theorem measurable_clampedFutureInf : Measurable D.clampedFutureInf :=
  D.monotone_clampedFutureInf.measurable

theorem nonneg_clampedFutureInf (x : ℝ) : 0 ≤ D.clampedFutureInf x :=
  D.zero_le_futureInf (le_max_right _ _)

theorem tendsto_clampedFutureInf_div :
    Tendsto (fun x : ℝ => D.clampedFutureInf x / f x) atTop (𝓝 1) := by
  apply D.tendsto_futureInf_div.congr'
  filter_upwards [eventually_ge_atTop D.threshold] with x hx
  rw [D.clampedFutureInf_eq hx]

theorem eventually_pos_clampedFutureInf : ∀ᶠ x : ℝ in atTop, 0 < D.clampedFutureInf x := by
  filter_upwards [D.eventually_pos_futureInf, eventually_ge_atTop D.threshold] with x hx hxT
  rw [D.clampedFutureInf_eq hxT]
  exact hx

theorem regularlyVaryingAtTop_clampedFutureInf :
    RegularlyVaryingAtTop D.clampedFutureInf ρ :=
  D.rv.of_tendsto_div D.tendsto_clampedFutureInf_div

end RVPosData

/-- A monotone function is interval integrable on every bounded interval. -/
theorem intervalIntegrable_of_monotone {f : ℝ → ℝ} (hf : Monotone f) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  hf.intervalIntegrable (μ := (volume : Measure ℝ)) (a := a) (b := b)

/-- Rewrite a unit average as a difference of primitives. -/
theorem unitAverage_eq_primitive_sub {f : ℝ → ℝ} (hf : Monotone f) (x : ℝ) :
    unitAverage f x = (∫ t in 0..x + 1, f t) - ∫ t in 0..x, f t := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_monotone hf 0 x)
    (intervalIntegrable_of_monotone hf x (x + 1))
  rw [unitAverage]
  rw [← h]
  ring

/-- The unit average of a monotone function is continuous. -/
theorem continuous_unitAverage_of_monotone {f : ℝ → ℝ} (hf : Monotone f) :
    Continuous (unitAverage f) := by
  have hp : Continuous (fun x : ℝ => ∫ t in 0..x, f t) :=
    intervalIntegral.continuous_primitive
      (fun a b => hf.intervalIntegrable (μ := (volume : Measure ℝ)) (a := a) (b := b)) 0
  have heq : unitAverage f = fun x : ℝ =>
      (∫ t in 0..x + 1, f t) - ∫ t in 0..x, f t := by
    funext x
    exact unitAverage_eq_primitive_sub hf x
  rw [heq]
  exact (hp.comp (continuous_id.add continuous_const)).sub hp

/-- Current values lie below their unit averages for a nondecreasing function. -/
theorem le_unitAverage_of_monotone {f : ℝ → ℝ} (hf : Monotone f) (x : ℝ) :
    f x ≤ unitAverage f x := by
  have hi := intervalIntegral.integral_mono_on (a := x) (b := x + 1) (by linarith)
    (intervalIntegrable_const (μ := volume) (c := f x))
    (intervalIntegrable_of_monotone hf x (x + 1)) (fun t ht => hf ht.1)
  simpa [unitAverage] using hi

/-- Unit averages lie below values at the right endpoint. -/
theorem unitAverage_le_of_monotone {f : ℝ → ℝ} (hf : Monotone f) (x : ℝ) :
    unitAverage f x ≤ f (x + 1) := by
  have hi := intervalIntegral.integral_mono_on (a := x) (b := x + 1) (by linarith)
    (intervalIntegrable_of_monotone hf x (x + 1))
    (intervalIntegrable_const (μ := volume) (c := f (x + 1)))
    (fun t ht => hf ht.2)
  simpa [unitAverage] using hi

/-- The unit average of a nondecreasing function is nondecreasing. -/
theorem monotone_unitAverage_of_monotone {f : ℝ → ℝ} (hf : Monotone f) :
    Monotone (unitAverage f) := by
  intro x y hxy
  have hshift : Monotone (fun t => f (t + (y - x))) := by
    intro a b hab
    exact hf (by linarith)
  have hi := intervalIntegral.integral_mono_on (a := x) (b := x + 1) (by linarith)
    (intervalIntegrable_of_monotone hf x (x + 1))
    (intervalIntegrable_of_monotone hshift x (x + 1))
    (fun t _ht => hf (show t ≤ t + (y - x) by linarith))
  rw [intervalIntegral.integral_comp_add_right] at hi
  have heq : x + 1 + (y - x) = y + 1 := by ring
  have heq' : x + (y - x) = y := by ring
  rw [heq, heq'] at hi
  simpa only [unitAverage] using hi

/-- A fixed additive shift is negligible for a measurable eventually positive
regularly varying function. -/
theorem tendsto_div_add_one_self_of_regularlyVarying {f : ℝ → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hmeas : Measurable f) (hrv : RegularlyVaryingAtTop f ρ)
    (hpos : ∀ᶠ x : ℝ in atTop, 0 < f x) :
    Tendsto (fun x : ℝ => f (x + 1) / f x) atTop (𝓝 1) := by
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · let η : ℝ := (1 - b) / 2
    let δ : ℝ := 1
    have hη : 0 < η := by dsimp [η]; linarith
    have hδ : 0 < δ := by dsimp [δ]; norm_num
    obtain ⟨X, hX1, hX⟩ := hasLocalUniformRatio_of_regularlyVarying hmeas hrv hpos δ hδ η hη
    filter_upwards [eventually_ge_atTop (max X (1 / δ)), hpos] with x hx hfx
    have hxX : X ≤ x := le_trans (le_max_left _ _) hx
    have hxδ : 1 / δ ≤ x := le_trans (le_max_right _ _) hx
    have hx1 : 1 ≤ x := le_trans hX1 hxX
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    let l : ℝ := (x + 1) / x
    have hl1 : 1 ≤ l := by dsimp [l]; exact (one_le_div hx0).mpr (by linarith)
    have hl2 : l ≤ 1 + δ := by
      dsimp [l, δ]
      rw [add_div, div_self hx0.ne']
      have hi : 1 / x ≤ 1 := (div_le_iff₀ hx0).mpr (by linarith)
      linarith
    have hu := hX x hxX l ⟨hl1, hl2⟩
    have hlu : -η ≤ f (l * x) / f x - l ^ ρ := neg_le_of_abs_le hu
    have hlpow : (1 : ℝ) ≤ l ^ ρ := Real.one_le_rpow hl1 hρ.le
    have heq : l * x = x + 1 := by dsimp [l]; field_simp
    rw [heq] at hlu
    rw [lt_div_iff₀ hfx]
    have hratio : b < f (x + 1) / f x := by dsimp [η] at hlu; linarith
    exact (lt_div_iff₀ hfx).mp hratio
  · let q : ℝ := b ^ (1 / ρ)
    let δ : ℝ := (q - 1) / 2
    let P : ℝ := (1 + δ) ^ ρ
    have hq : 1 < q := Real.one_lt_rpow hb (by positivity)
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hlq : 1 + δ < q := by dsimp [δ]; linarith
    have hPb : P < b := by
      calc
        P < q ^ ρ := Real.rpow_lt_rpow (by positivity) hlq hρ
        _ = b := by
          dsimp [q]
          rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ b),
            one_div_mul_cancel hρ.ne', Real.rpow_one]
    let η : ℝ := (b - P) / 2
    have hη : 0 < η := by dsimp [η]; linarith
    obtain ⟨X, hX1, hX⟩ := hasLocalUniformRatio_of_regularlyVarying hmeas hrv hpos δ hδ η hη
    filter_upwards [eventually_ge_atTop (max X (1 / δ)), hpos] with x hx hfx
    have hxX : X ≤ x := le_trans (le_max_left _ _) hx
    have hxδ : 1 / δ ≤ x := le_trans (le_max_right _ _) hx
    have hx1 : 1 ≤ x := le_trans hX1 hxX
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hxδpos : 0 < x * δ := mul_pos hx0 hδ
    let l : ℝ := (x + 1) / x
    have hl1 : 1 ≤ l := by dsimp [l]; exact (one_le_div hx0).mpr (by linarith)
    have hl2 : l ≤ 1 + δ := by
      dsimp [l]
      rw [add_div, div_self hx0.ne']
      have hi' : 1 ≤ x * δ := (div_le_iff₀ hδ).mp hxδ
      have hi : 1 / x ≤ δ := (div_le_iff₀ hx0).mpr (by nlinarith)
      linarith
    have hu := hX x hxX l ⟨hl1, hl2⟩
    have hhu : f (l * x) / f x - l ^ ρ ≤ η := le_of_abs_le hu
    have hlpow : l ^ ρ ≤ P := by
      dsimp [P]
      exact Real.rpow_le_rpow (by linarith) hl2 hρ.le
    have heq : l * x = x + 1 := by dsimp [l]; field_simp
    rw [heq] at hhu
    rw [div_lt_iff₀ hfx]
    have hratio : f (x + 1) / f x < b := by dsimp [η] at hhu; linarith
    exact (div_lt_iff₀ hfx).mp hratio

namespace RVPosData
variable {f : ℝ → ℝ} {ρ : ℝ} (D : RVPosData f ρ)

/-- The unit average of the clamped running infimum is asymptotic to `f`. -/
theorem tendsto_unitAverage_clampedFutureInf_div :
    Tendsto (fun x : ℝ => unitAverage D.clampedFutureInf x / f x) atTop (𝓝 1) := by
  have hshift : Tendsto (fun x : ℝ => D.clampedFutureInf (x + 1) /
      D.clampedFutureInf x) atTop (𝓝 1) :=
    tendsto_div_add_one_self_of_regularlyVarying D.pos_index
      D.measurable_clampedFutureInf D.regularlyVaryingAtTop_clampedFutureInf
      D.eventually_pos_clampedFutureInf
  have hleft := D.tendsto_clampedFutureInf_div
  have hright : Tendsto (fun x : ℝ => D.clampedFutureInf (x + 1) / f x) atTop (𝓝 1) := by
    have h := hshift.mul D.tendsto_clampedFutureInf_div
    have h' : Tendsto (fun x : ℝ => D.clampedFutureInf (x + 1) /
        D.clampedFutureInf x * (D.clampedFutureInf x / f x)) atTop (𝓝 1) := by
      simpa using h
    apply h'.congr'
    filter_upwards [D.eventually_pos_clampedFutureInf] with x hx
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hleft hright
  · filter_upwards [D.eventually_pos_clampedFutureInf,
      eventually_ge_atTop D.threshold] with x hx hxT
    have hfx : 0 < f x := D.pos_above x hxT
    exact div_le_div_of_nonneg_right
      (le_unitAverage_of_monotone D.monotone_clampedFutureInf x) hfx.le
  · filter_upwards [D.eventually_pos_clampedFutureInf,
      eventually_ge_atTop D.threshold] with x hx hxT
    have hfx : 0 < f x := D.pos_above x hxT
    exact div_le_div_of_nonneg_right
      (unitAverage_le_of_monotone D.monotone_clampedFutureInf x) hfx.le

/-- The continuous monotone regularization is eventually positive. -/
theorem eventually_pos_unitAverage_clampedFutureInf :
    ∀ᶠ x : ℝ in atTop, 0 < unitAverage D.clampedFutureInf x := by
  filter_upwards [D.tendsto_unitAverage_clampedFutureInf_div.eventually
    (eventually_gt_nhds zero_lt_one), eventually_ge_atTop D.threshold] with x hx hxT
  have hfx : 0 < f x := D.pos_above x hxT
  rcases div_pos_iff.1 hx with h | h
  · exact h.1
  · exact False.elim (by linarith)

/-- The continuous monotone regularization has index `ρ`. -/
theorem regularlyVaryingAtTop_unitAverage_clampedFutureInf :
    RegularlyVaryingAtTop (unitAverage D.clampedFutureInf) ρ :=
  D.rv.of_tendsto_div D.tendsto_unitAverage_clampedFutureInf_div

end RVPosData
end PercLib.CriticalLRP.Analysis

set_option linter.hashCommand false
#print axioms PercLib.CriticalLRP.Analysis.RVPosData.tendsto_clampedFutureInf_div
#print axioms PercLib.CriticalLRP.Analysis.continuous_unitAverage_of_monotone
#print axioms PercLib.CriticalLRP.Analysis.monotone_unitAverage_of_monotone
#print axioms
  PercLib.CriticalLRP.Analysis.tendsto_div_add_one_self_of_regularlyVarying
#print axioms PercLib.CriticalLRP.Analysis.RVPosData.tendsto_unitAverage_clampedFutureInf_div
#print axioms
  PercLib.CriticalLRP.Analysis.RVPosData.regularlyVaryingAtTop_unitAverage_clampedFutureInf
