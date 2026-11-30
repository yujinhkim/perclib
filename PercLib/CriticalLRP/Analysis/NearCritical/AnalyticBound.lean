/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.
-/

module

public import Mathlib

/-!
# An integrated near-critical susceptibility bound

Analytic integration step in Corollary 1.2 of T. Hutchcroft,
*On the derivation of mean-field percolation critical exponents from the
triangle condition* (arXiv:2106.06400v3), with a uniform triangle bound.
The differential inequality and finite, smooth real susceptibility are explicit
hypotheses; this file does not prove classical sharpness.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace PercLib.CriticalLRP.NearCritical

lemma integral_one_div_sq_of_pos {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    (∫ x in β..γ, 1 / x ^ 2) = β⁻¹ - γ⁻¹ := by
  have h := integral_zpow (a := β) (b := γ) (n := (-2 : ℤ))
    (Or.inr ⟨by norm_num, notMem_uIcc_of_lt hβ hγ⟩)
  norm_num [zpow_neg, zpow_ofNat, one_div] at h ⊢
  convert h using 1
  ring

/-- Divide Hutchcroft's differential inequality by `χ²` and use
`1 ≤ Δ ≤ D`, `Δ ≥ 1`, and a lower endpoint `χ₀ ≤ χ`. -/
lemma normalized_derivative_lower_bound {x χ Δ χ' D χ₀ : ℝ}
    (hx : 0 < x) (hΔ₁ : 1 ≤ Δ) (hΔD : Δ ≤ D)
    (hχ₀ : 1 ≤ χ₀) (hχ₀χ : χ₀ ≤ χ)
    (hderiv : χ * (χ - Δ) / (3 * x ^ 2 * Δ ^ 2) ≤ χ') :
    (1 / (3 * D ^ 2) - 1 / (3 * χ₀)) * (1 / x ^ 2) ≤ χ' / χ ^ 2 := by
  have hx0 : x ≠ 0 := hx.ne'
  have hΔpos : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ₁
  have hχ₀pos : 0 < χ₀ := lt_of_lt_of_le zero_lt_one hχ₀
  have hχpos : 0 < χ := hχ₀pos.trans_le hχ₀χ
  have hΔ0 : Δ ≠ 0 := hΔpos.ne'
  have hχ0 : χ ≠ 0 := hχpos.ne'
  have hquot : 1 / (3 * x ^ 2 * Δ ^ 2) - 1 / (3 * x ^ 2 * Δ * χ) ≤ χ' / χ ^ 2 := by
    have h := div_le_div_of_nonneg_right hderiv (sq_nonneg χ)
    convert h using 1
    field_simp
  have hA : 1 / (3 * D ^ 2 * x ^ 2) ≤ 1 / (3 * x ^ 2 * Δ ^ 2) := by
    apply one_div_le_one_div_of_le (by positivity)
    have hs : Δ ^ 2 ≤ D ^ 2 := (sq_le_sq₀ hΔpos.le (hΔpos.le.trans hΔD)).2 hΔD
    calc
      3 * x ^ 2 * Δ ^ 2 = 3 * Δ ^ 2 * x ^ 2 := by ring
      _ ≤ 3 * D ^ 2 * x ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) (sq_nonneg x)
  have hχ₀_le : 1 / (3 * x ^ 2 * χ) ≤ 1 / (3 * x ^ 2 * χ₀) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left hχ₀χ (by positivity : (0 : ℝ) ≤ 3 * x ^ 2)
  have hB : 1 / (3 * x ^ 2 * Δ * χ) ≤ 1 / (3 * x ^ 2 * χ) := by
    apply one_div_le_one_div_of_le (by positivity)
    calc
      3 * x ^ 2 * χ = 3 * x ^ 2 * (1 * χ) := by ring
      _ ≤ 3 * x ^ 2 * (Δ * χ) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hΔ₁ hχpos.le) (by positivity)
      _ = 3 * x ^ 2 * Δ * χ := by ring
  calc
    (1 / (3 * D ^ 2) - 1 / (3 * χ₀)) * (1 / x ^ 2)
        = 1 / (3 * D ^ 2 * x ^ 2) - 1 / (3 * χ₀ * x ^ 2) := by ring
    _ = 1 / (3 * D ^ 2 * x ^ 2) - 1 / (3 * x ^ 2 * χ₀) := by ring
    _ ≤ 1 / (3 * D ^ 2 * x ^ 2) - 1 / (3 * x ^ 2 * χ) := sub_le_sub_left hχ₀_le _
    _ ≤ 1 / (3 * x ^ 2 * Δ ^ 2) - 1 / (3 * x ^ 2 * Δ * χ) := sub_le_sub hA hB
    _ ≤ χ' / χ ^ 2 := hquot

/-- The closed near-critical bound obtained from the limiting reciprocal-gap
inequality.  This is real algebra: no statement about percolation is assumed. -/
lemma susceptibility_le_of_reciprocal_gap {χ β bc D : ℝ}
    (hβ : 0 < β) (hβbc : β < bc) (hχ : 1 ≤ χ) (hD : 1 ≤ D)
    (hrec : (1 / (3 * D ^ 2) - 1 / (3 * χ)) * (β⁻¹ - bc⁻¹) ≤ χ⁻¹) :
    χ ≤ (D ^ 2 * (3 * bc ^ 2 + bc)) / (bc - β) := by
  have hbc : 0 < bc := hβ.trans hβbc
  have hχpos : 0 < χ := zero_lt_one.trans_le hχ
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hε : 0 < bc - β := sub_pos.mpr hβbc
  have hδ : 0 < β⁻¹ - bc⁻¹ := sub_pos.mpr ((inv_lt_inv₀ hbc hβ).2 hβbc)
  have hA : 0 < 1 / (3 * D ^ 2) := by positivity
  have hrec' : (1 / (3 * D ^ 2)) * (β⁻¹ - bc⁻¹) ≤
      (1 + (β⁻¹ - bc⁻¹) / 3) / χ := by
    have h := add_le_add_right hrec ((β⁻¹ - bc⁻¹) / (3 * χ))
    calc
      (1 / (3 * D ^ 2)) * (β⁻¹ - bc⁻¹) =
          (1 / (3 * D ^ 2) - 1 / (3 * χ)) * (β⁻¹ - bc⁻¹) +
            (β⁻¹ - bc⁻¹) / (3 * χ) := by ring
      _ ≤ χ⁻¹ + (β⁻¹ - bc⁻¹) / (3 * χ) := by simpa only [add_comm] using h
      _ = (1 + (β⁻¹ - bc⁻¹) / 3) / χ := by ring
  have hmul := (le_div_iff₀ hχpos).1 hrec'
  have hχbound : χ ≤ (1 + (β⁻¹ - bc⁻¹) / 3) /
      ((1 / (3 * D ^ 2)) * (β⁻¹ - bc⁻¹)) := by
    apply (le_div_iff₀ (mul_pos hA hδ)).2
    calc
      χ * ((1 / (3 * D ^ 2)) * (β⁻¹ - bc⁻¹)) =
          ((1 / (3 * D ^ 2)) * (β⁻¹ - bc⁻¹)) * χ := by ring
      _ ≤ 1 + (β⁻¹ - bc⁻¹) / 3 := hmul
  have hχbound' : χ ≤ 3 * D ^ 2 * β * bc / (bc - β) + D ^ 2 := by
    calc
      χ ≤ (1 + (β⁻¹ - bc⁻¹) / 3) /
          ((1 / (3 * D ^ 2)) * (β⁻¹ - bc⁻¹)) := hχbound
      _ = 3 * D ^ 2 * β * bc / (bc - β) + D ^ 2 := by
        field_simp [hDpos.ne', hβ.ne', hbc.ne', hε.ne']
  have hfirst : 3 * D ^ 2 * β * bc / (bc - β) ≤
      3 * D ^ 2 * bc ^ 2 / (bc - β) := by
    apply div_le_div_of_nonneg_right _ hε.le
    have hb : 3 * D ^ 2 * β * bc ≤ 3 * D ^ 2 * bc * bc := by
      gcongr
    convert hb using 1
    ring
  have hsecond : D ^ 2 ≤ D ^ 2 * bc / (bc - β) := by
    have hεbc : bc - β ≤ bc := by linarith
    have hone : (1 : ℝ) ≤ bc / (bc - β) := by
      rw [le_div_iff₀ hε]
      simpa using hεbc
    calc
      D ^ 2 = D ^ 2 * 1 := by ring
      _ ≤ D ^ 2 * (bc / (bc - β)) := mul_le_mul_of_nonneg_left hone (sq_nonneg D)
      _ = D ^ 2 * bc / (bc - β) := by ring
  calc
    χ ≤ 3 * D ^ 2 * β * bc / (bc - β) + D ^ 2 := hχbound'
    _ ≤ 3 * D ^ 2 * bc ^ 2 / (bc - β) + D ^ 2 * bc / (bc - β) :=
      add_le_add hfirst hsecond
    _ = (D ^ 2 * (3 * bc ^ 2 + bc)) / (bc - β) := by ring

/-- Finite-interval form of the integration argument in Corollary 1.2 of
arXiv:2106.06400v3, using the uniform envelope `1 ≤ Δ ≤ D`. -/
lemma reciprocal_gap_lower_bound_on_interval {χ Δ χ' : ℝ → ℝ} {β γ D : ℝ}
    (hβ : 0 < β) (hβγ : β < γ)
    (hχ : ∀ x ∈ Icc β γ, 1 ≤ χ x)
    (hmono : MonotoneOn χ (Icc β γ))
    (hΔ : ∀ x ∈ Icc β γ, 1 ≤ Δ x ∧ Δ x ≤ D)
    (hderiv : ∀ x ∈ Icc β γ, HasDerivAt χ (χ' x) x)
    (hbound : ∀ x ∈ Icc β γ,
      χ x * (χ x - Δ x) / (3 * x ^ 2 * (Δ x) ^ 2) ≤ χ' x)
    (hcont : ContinuousOn χ' (Icc β γ)) :
    (1 / (3 * D ^ 2) - 1 / (3 * χ β)) * (β⁻¹ - γ⁻¹) ≤
      (χ β)⁻¹ - (χ γ)⁻¹ := by
  have hχpos : ∀ x ∈ Icc β γ, χ x ≠ 0 := fun x hx =>
    (lt_of_lt_of_le zero_lt_one (hχ x hx)).ne'
  have hχcont : ContinuousOn χ (Icc β γ) := fun x hx =>
    (hderiv x hx).continuousAt.continuousWithinAt
  let F : ℝ → ℝ := fun x => (χ x)⁻¹
  let F' : ℝ → ℝ := fun x => -χ' x / (χ x) ^ 2
  have hFderiv : ∀ x ∈ uIcc β γ, HasDerivAt F (F' x) x := by
    intro x hx
    rw [uIcc_of_le hβγ.le] at hx
    refine ((hderiv x hx).inv (hχpos x hx)).congr_of_eventuallyEq
      (Eventually.of_forall (fun y => ?_))
    simp only [F, Pi.inv_apply]
  have hF'cont : ContinuousOn F' (Icc β γ) := by
    exact hcont.neg.div (hχcont.pow 2) (fun x hx => pow_ne_zero 2 (hχpos x hx))
  have hF'int : IntervalIntegrable F' volume β γ := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hβγ.le] using hF'cont
  have hftc : (∫ x in β..γ, F' x) = F γ - F β :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hFderiv hF'int
  have hpoint : ∀ x ∈ Icc β γ,
      (1 / (3 * D ^ 2) - 1 / (3 * χ β)) * (1 / x ^ 2) ≤ χ' x / (χ x) ^ 2 := by
    intro x hx
    have hxpos : 0 < x := hβ.trans_le hx.1
    exact normalized_derivative_lower_bound hxpos (hΔ x hx).1 (hΔ x hx).2
      (hχ β (left_mem_Icc.2 hβγ.le)) (hmono (left_mem_Icc.2 hβγ.le) hx hx.1)
      (hbound x hx)
  have hgcont : ContinuousOn (fun x : ℝ =>
      (1 / (3 * D ^ 2) - 1 / (3 * χ β)) * (1 / x ^ 2)) (Icc β γ) := by
    apply ContinuousOn.const_mul
    refine ContinuousOn.congr ((continuousOn_id.pow 2).inv₀
      (fun x hx => pow_ne_zero 2 (hβ.trans_le hx.1).ne')) ?_
    intro x _hx
    simp only [Pi.inv_apply, Pi.pow_apply, id_eq, one_div]
  have hqcont : ContinuousOn (fun x => χ' x / (χ x) ^ 2) (Icc β γ) :=
    hcont.div (hχcont.pow 2) (fun x hx => pow_ne_zero 2 (hχpos x hx))
  have hgint : IntervalIntegrable (fun x : ℝ =>
      (1 / (3 * D ^ 2) - 1 / (3 * χ β)) * (1 / x ^ 2)) volume β γ := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hβγ.le] using hgcont
  have hqint : IntervalIntegrable (fun x => χ' x / (χ x) ^ 2) volume β γ := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hβγ.le] using hqcont
  have hmonoInt := intervalIntegral.integral_mono_on hβγ.le hgint hqint hpoint
  have hqftc : (∫ x in β..γ, χ' x / (χ x) ^ 2) = (χ β)⁻¹ - (χ γ)⁻¹ := by
    simp only [F, F', neg_div] at hftc
    rw [intervalIntegral.integral_neg] at hftc
    linarith
  calc
    (1 / (3 * D ^ 2) - 1 / (3 * χ β)) * (β⁻¹ - γ⁻¹) =
        ∫ x in β..γ, (1 / (3 * D ^ 2) - 1 / (3 * χ β)) * (1 / x ^ 2) := by
      rw [intervalIntegral.integral_const_mul, integral_one_div_sq_of_pos hβ (hβ.trans hβγ)]
    _ ≤ ∫ x in β..γ, χ' x / (χ x) ^ 2 := hmonoInt
    _ = (χ β)⁻¹ - (χ γ)⁻¹ := hqftc

/-- Limiting reciprocal-gap inequality at the critical endpoint.  The only
endpoint assumption is that the real susceptibility tends to `+∞` from below. -/
lemma reciprocal_gap_lower_bound {χ Δ χ' : ℝ → ℝ} {a bc D β : ℝ}
    (ha : 0 < a) (hβ : β ∈ Ico a bc)
    (hχ : ∀ x ∈ Ico a bc, 1 ≤ χ x)
    (hmono : MonotoneOn χ (Ico a bc))
    (hΔ : ∀ x ∈ Ico a bc, 1 ≤ Δ x ∧ Δ x ≤ D)
    (hderiv : ∀ x ∈ Ico a bc, HasDerivAt χ (χ' x) x)
    (hbound : ∀ x ∈ Ico a bc,
      χ x * (χ x - Δ x) / (3 * x ^ 2 * (Δ x) ^ 2) ≤ χ' x)
    (hcont : ContinuousOn χ' (Ico a bc))
    (hdiv : Tendsto χ (𝓝[<] bc) atTop) :
    (1 / (3 * D ^ 2) - 1 / (3 * χ β)) * (β⁻¹ - bc⁻¹) ≤ (χ β)⁻¹ := by
  have hβpos : 0 < β := ha.trans_le hβ.1
  have hbc : 0 < bc := hβpos.trans hβ.2
  have hχinv : Tendsto (fun γ => (χ γ)⁻¹) (𝓝[<] bc) (𝓝 0) := by
    exact hdiv.inv_tendsto_atTop
  have hgamma_inv : Tendsto (fun γ : ℝ => γ⁻¹) (𝓝[<] bc) (𝓝 (bc⁻¹)) := by
    exact (continuousAt_inv₀ hbc.ne').tendsto.mono_left nhdsWithin_le_nhds
  have hfin : ∀ᶠ γ in 𝓝[<] bc,
      (1 / (3 * D ^ 2) - 1 / (3 * χ β)) * (β⁻¹ - γ⁻¹) ≤
        (χ β)⁻¹ - (χ γ)⁻¹ := by
    filter_upwards [Ioo_mem_nhdsLT hβ.2] with γ hγ
    have hsub : Icc β γ ⊆ Ico a bc := by
      intro x hx
      exact ⟨hβ.1.trans hx.1, hx.2.trans_lt hγ.2⟩
    exact reciprocal_gap_lower_bound_on_interval hβpos hγ.1
      (fun x hx => hχ x (hsub hx)) (hmono.mono hsub) (fun x hx => hΔ x (hsub hx))
      (fun x hx => hderiv x (hsub hx)) (fun x hx => hbound x (hsub hx)) (hcont.mono hsub)
  have hf : Tendsto (fun γ =>
      (1 / (3 * D ^ 2) - 1 / (3 * χ β)) * (β⁻¹ - γ⁻¹)) (𝓝[<] bc)
      (𝓝 ((1 / (3 * D ^ 2) - 1 / (3 * χ β)) * (β⁻¹ - bc⁻¹))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub hgamma_inv)
  have hg : Tendsto (fun γ => (χ β)⁻¹ - (χ γ)⁻¹) (𝓝[<] bc)
      (𝓝 ((χ β)⁻¹ - 0)) := tendsto_const_nhds.sub hχinv
  have hrec := le_of_tendsto_of_tendsto hf hg hfin
  simpa only [sub_zero] using hrec

/-- **Explicit near-critical susceptibility bound.**  Under the differential
inequality of Theorem 1.1 of arXiv:2106.06400v3 and a uniform triangle envelope
`1 ≤ Δ ≤ D`, the real susceptibility is at most
`D²(3bc²+bc)/(bc-β)` on every positive-intensity interval `[a,bc)`.
The finite smooth real function, its monotonicity, and its divergence at `bc`
are hypotheses: this theorem neither proves classical sharpness nor instantiates
those inputs at a percolation model. -/
theorem susceptibility_bound_of_derivative_lower_bound {χ Δ χ' : ℝ → ℝ} {a bc D β : ℝ}
    (ha : 0 < a) (habc : a < bc) (hβ : β ∈ Ico a bc)
    (hχ : ∀ x ∈ Ico a bc, 1 ≤ χ x)
    (hmono : MonotoneOn χ (Ico a bc))
    (hΔ : ∀ x ∈ Ico a bc, 1 ≤ Δ x ∧ Δ x ≤ D)
    (hderiv : ∀ x ∈ Ico a bc, HasDerivAt χ (χ' x) x)
    (hbound : ∀ x ∈ Ico a bc,
      χ x * (χ x - Δ x) / (3 * x ^ 2 * (Δ x) ^ 2) ≤ χ' x)
    (hcont : ContinuousOn χ' (Ico a bc))
    (hdiv : Tendsto χ (𝓝[<] bc) atTop) :
    χ β ≤ (D ^ 2 * (3 * bc ^ 2 + bc)) / (bc - β) := by
  have hβpos : 0 < β := ha.trans_le hβ.1
  have hD : 1 ≤ D := le_trans (hΔ a ⟨le_rfl, habc⟩).1 (hΔ a ⟨le_rfl, habc⟩).2
  exact susceptibility_le_of_reciprocal_gap hβpos hβ.2 (hχ β hβ) hD
    (reciprocal_gap_lower_bound ha hβ hχ hmono hΔ hderiv hbound hcont hdiv)

/-- Non-vacuity of the complete analytic hypothesis package: a nonconstant
susceptibility diverging at the critical endpoint. -/
example : ∀ β ∈ Ico (1 / 2 : ℝ) 1, (1 - β)⁻¹ ≤ 4 / (1 - β) := by
  intro β hβ
  have hmain := susceptibility_bound_of_derivative_lower_bound
    (χ := fun x : ℝ => (1 - x)⁻¹) (Δ := fun _ : ℝ => (1 : ℝ))
    (χ' := fun x : ℝ => 1 / (1 - x) ^ 2)
    (a := (1 / 2 : ℝ)) (bc := (1 : ℝ)) (D := (1 : ℝ)) (β := β)
    (by norm_num) (by norm_num) hβ (by
      intro x hx
      exact (one_le_inv₀ (sub_pos.mpr hx.2)).2 (by linarith [hx.1])) (by
      intro x hx y hy hxy
      exact (inv_le_inv₀ (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)).2 (by linarith)) (by
      intro x _hx
      norm_num) (by
      intro x hx
      have hlin : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      have hinv : HasDerivAt (fun y : ℝ => (1 - y)⁻¹)
          (- -1 / (1 - x) ^ 2) x := by
        refine (hlin.inv (sub_ne_zero.mpr hx.2.ne')).congr_of_eventuallyEq
          (Eventually.of_forall (fun y => ?_))
        simp only [Pi.inv_apply]
      simpa only [neg_neg] using hinv) (by
      intro x hx
      simp only [one_pow, mul_one]
      have hxpos : 0 < x := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hx.1
      have he : 0 < 1 - x := sub_pos.mpr hx.2
      have heq : (1 - x)⁻¹ * ((1 - x)⁻¹ - 1) / (3 * x ^ 2) =
          1 / (3 * x * (1 - x) ^ 2) := by
        field_simp [hxpos.ne', he.ne']
        ring
      rw [heq]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      have h3 : (1 : ℝ) ≤ 3 * x := by linarith [hx.1]
      have hm := mul_le_mul_of_nonneg_right h3 (sq_nonneg (1 - x))
      simpa only [one_mul] using hm) (by
      exact continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2)
        (fun x hx => pow_ne_zero 2 (sub_ne_zero.mpr hx.2.ne'))) (by
      have hinner : Tendsto (fun x : ℝ => 1 - x) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc : Continuous (fun x : ℝ => 1 - x) := by fun_prop
          simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with x hx
          exact sub_pos.mpr hx
      exact tendsto_inv_nhdsGT_zero.comp hinner)
  norm_num at hmain
  exact hmain

#print axioms normalized_derivative_lower_bound
#print axioms reciprocal_gap_lower_bound_on_interval
#print axioms susceptibility_le_of_reciprocal_gap
#print axioms reciprocal_gap_lower_bound
#print axioms susceptibility_bound_of_derivative_lower_bound

end PercLib.CriticalLRP.NearCritical
