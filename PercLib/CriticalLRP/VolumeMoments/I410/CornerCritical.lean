/- Corner-safe uniform marginal bootstrap and critical limit. -/
module

public import PercLib.CriticalLRP.VolumeMoments.I410.CornerBootstrap

/-!
# Hutchcroft Lemma I.4.10: supporting analysis in CornerCritical.
-/

@[expose] public section

open Filter Set Topology MeasureTheory
open scoped Topology

namespace PercLib.CriticalLRP.VolumeMoments.LemmaI410

theorem exists_uniform_threshold_of_eta_ae
    {α βc q : ℝ} (hα : 0 < α) (_hβc : 0 < βc) (hq : 0 < q)
    {η : ℝ → ℝ} {F e : ℝ → ℝ → ℝ} {r₀ : ℝ → ℝ}
    (hηpos : ∀ r, 1 ≤ r → 0 < η r)
    (hηanti : ∀ r s, 1 ≤ r → r ≤ s → η s ≤ η r)
    (hη0 : Tendsto η atTop (𝓝 0))
    (hac : ∀ β r R, βc / 2 ≤ β → β ≤ βc → r ≤ R →
      AbsolutelyContinuousOnInterval (F β) r R)
    (hae : ∀ β r, βc / 2 ≤ β → β ≤ βc → 0 < r →
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ici r)),
        HasDerivAt (F β) ((1 - e β t) * β * t ^ (-α - 1) * (F β t) ^ 2) t)
    (hmeas : ∀ β, Measurable (e β))
    (hpos : ∀ β r, βc / 2 ≤ β → β ≤ βc → 1 ≤ r → 0 < F β r)
    (hmono : ∀ β r s, βc / 2 ≤ β → β ≤ βc → 1 ≤ r →
      r ≤ s → F β r ≤ F β s)
    (herr : ∀ β r, βc / 2 ≤ β → β ≤ βc → 1 ≤ r →
      |e β r| ≤ (η r * r ^ (-(α * q))) *
        (F β r / (α / β * r ^ α)) ^ q)
    (hr₀1 : ∀ β, βc / 2 ≤ β → β < βc → 1 ≤ r₀ β)
    (hbdd : ∀ β r, βc / 2 ≤ β → β < βc → r₀ β ≤ r →
      F β r ≤ 2 * α / β * r ^ α)
    (hmin : ∀ β b, βc / 2 ≤ β → β < βc → 1 ≤ b →
      (∀ r, b ≤ r → F β r ≤ 2 * α / β * r ^ α) → r₀ β ≤ b) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ β, βc / 2 ≤ β → β < βc → r₀ β ≤ R := by
  have hsqrt : Tendsto (fun x : ℝ => √x) atTop atTop := Real.tendsto_sqrt_atTop
  have hηsqrt : Tendsto (fun x : ℝ => η (√x)) atTop (𝓝 0) :=
    hη0.comp hsqrt
  have hsmall0 : Tendsto (fun x : ℝ => (2 : ℝ) ^ q * η (√x)) atTop (𝓝 0) := by
    simpa using hηsqrt.const_mul ((2 : ℝ) ^ q)
  have hev : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ^ q * η (√x) < 1 / 4 :=
    (tendsto_order.1 hsmall0).2 _ (by norm_num)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 hev
  refine ⟨max 1 R₀, le_max_left _ _, ?_⟩
  intro β hβlo hβhi
  by_contra hcon
  rw [not_le] at hcon
  have hr₀R₀ : R₀ < r₀ β := lt_of_le_of_lt (le_max_right 1 R₀) hcon
  have hr₀1' : 1 < r₀ β := lt_of_le_of_lt (le_max_left 1 R₀) hcon
  have hr₀0 : 0 < r₀ β := by linarith
  have hs1 : 1 ≤ √(r₀ β) := Real.one_le_sqrt.2 hr₀1'.le
  have hslt : √(r₀ β) < r₀ β := by
    rw [Real.sqrt_lt hr₀0.le hr₀0.le]
    nlinarith
  have hs0 : 0 < √(r₀ β) := Real.sqrt_pos.2 hr₀0
  have hβ0 : 0 < β := by linarith
  have hεpos : ∀ r : ℝ, 1 ≤ r → 0 < η r * r ^ (-(α * q)) := by
    intro r hr
    exact mul_pos (hηpos r hr) (Real.rpow_pos_of_pos (by linarith) _)
  have hεanti : ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      η s * s ^ (-(α * q)) ≤ η r * r ^ (-(α * q)) := by
    intro r s hr hrs
    have hr0 : 0 < r := by linarith
    have hpow : s ^ (-(α * q)) ≤ r ^ (-(α * q)) :=
      Real.rpow_le_rpow_of_nonpos hr0 hrs
        (neg_nonpos.mpr (mul_nonneg hα.le hq.le))
    exact mul_le_mul (hηanti r s hr hrs) hpow
      (Real.rpow_nonneg (by linarith) _) (hηpos r hr).le
  have hsmall : (2 : ℝ) ^ q *
      (η (√(r₀ β)) * (√(r₀ β)) ^ (-(α * q))) *
      ((max (√(r₀ β)) (r₀ β) / √(r₀ β)) ^ (α * q)) ≤ 1 / 4 := by
    rw [marginal_smallness_of_sq_sqrt hr₀1'.le]
    exact (hR₀ (r₀ β) hr₀R₀.le).le
  have hboot := bootstrap_general_ae (F := F β) (e := e β)
    (ε := fun r => η r * r ^ (-(α * q))) (r₀ := r₀ β) (r := √(r₀ β))
    hα hβ0 hq
    (fun r R hR => hac β r R hβlo hβhi.le hR)
    (fun r hr => hae β r hβlo hβhi.le hr) (hmeas β)
    (fun r hr => hpos β r hβlo hβhi.le hr)
    (fun r s hr hrs => hmono β r s hβlo hβhi.le hr hrs) hεpos hεanti
    (fun r hr => herr β r hβlo hβhi.le hr) (hr₀1 β hβlo hβhi)
    (fun r hr => hbdd β r hβlo hβhi hr)
    (fun b hb h => hmin β b hβlo hβhi hb h) hs1 hsmall
  exact (not_le.2 hslt) hboot

/-- The critical left limit of the uniform marginal bootstrap.  The hypotheses
are those of `exists_uniform_threshold_of_eta_ae`, together with pointwise left
continuity of `F` at `βc`. -/
theorem critical_bound_of_eta_ae
    {α βc q : ℝ} (hα : 0 < α) (hβc : 0 < βc) (hq : 0 < q)
    {η : ℝ → ℝ} {F e : ℝ → ℝ → ℝ} {r₀ : ℝ → ℝ}
    (hηpos : ∀ r, 1 ≤ r → 0 < η r)
    (hηanti : ∀ r s, 1 ≤ r → r ≤ s → η s ≤ η r)
    (hη0 : Tendsto η atTop (𝓝 0))
    (hac : ∀ β r R, βc / 2 ≤ β → β ≤ βc → r ≤ R →
      AbsolutelyContinuousOnInterval (F β) r R)
    (hae : ∀ β r, βc / 2 ≤ β → β ≤ βc → 0 < r →
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ici r)),
        HasDerivAt (F β) ((1 - e β t) * β * t ^ (-α - 1) * (F β t) ^ 2) t)
    (hmeas : ∀ β, Measurable (e β))
    (hpos : ∀ β r, βc / 2 ≤ β → β ≤ βc → 1 ≤ r → 0 < F β r)
    (hmono : ∀ β r s, βc / 2 ≤ β → β ≤ βc → 1 ≤ r →
      r ≤ s → F β r ≤ F β s)
    (herr : ∀ β r, βc / 2 ≤ β → β ≤ βc → 1 ≤ r →
      |e β r| ≤ (η r * r ^ (-(α * q))) *
        (F β r / (α / β * r ^ α)) ^ q)
    (hr₀1 : ∀ β, βc / 2 ≤ β → β < βc → 1 ≤ r₀ β)
    (hbdd : ∀ β r, βc / 2 ≤ β → β < βc → r₀ β ≤ r →
      F β r ≤ 2 * α / β * r ^ α)
    (hmin : ∀ β b, βc / 2 ≤ β → β < βc → 1 ≤ b →
      (∀ r, b ≤ r → F β r ≤ 2 * α / β * r ^ α) → r₀ β ≤ b)
    (hmeet : ∀ r, 1 ≤ r → Tendsto (fun β => F β r) (𝓝[<] βc) (𝓝 (F βc r))) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r, R ≤ r → F βc r ≤ 2 * α / βc * r ^ α := by
  obtain ⟨R, hR1, hR⟩ := exists_uniform_threshold_of_eta_ae hα hβc hq hηpos hηanti
    hη0 hac hae hmeas hpos hmono herr hr₀1 hbdd hmin
  refine ⟨R, hR1, fun r hr => ?_⟩
  have hr1 : 1 ≤ r := hR1.trans hr
  have hstep : ∀ β, βc / 2 ≤ β → β < βc → F β r ≤ 2 * α / β * r ^ α := by
    intro β hβlo hβhi
    exact hbdd β r hβlo hβhi ((hR β hβlo hβhi).trans hr)
  have hlim : Tendsto (fun β : ℝ => 2 * α / β * r ^ α) (𝓝[<] βc)
      (𝓝 (2 * α / βc * r ^ α)) := by
    have hi : Tendsto (fun β : ℝ => β⁻¹) (𝓝[<] βc) (𝓝 βc⁻¹) :=
      (tendsto_inv₀ hβc.ne').mono_left nhdsWithin_le_nhds
    have hc := hi.const_mul (2 * α * r ^ α)
    have heq : (2 * α * r ^ α) * βc⁻¹ = 2 * α / βc * r ^ α := by
      field_simp
    rw [heq] at hc
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hc
  refine le_of_tendsto_of_tendsto (hmeet r hr1) hlim ?_
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds
      (eventually_gt_nhds (show βc / 2 < βc by linarith))] with β hβlt hβgt
  exact hstep β hβgt.le hβlt


end PercLib.CriticalLRP.VolumeMoments.LemmaI410
