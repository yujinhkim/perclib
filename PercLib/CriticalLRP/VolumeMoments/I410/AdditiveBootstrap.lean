/- Corner-safe marginal bootstrap with an additive vanishing error. -/
module

public import PercLib.CriticalLRP.VolumeMoments.I410.TailBootstrap

/-!
# Hutchcroft Lemma I.4.10: supporting analysis in AdditiveBootstrap.
-/

@[expose] public section

open Filter Set Topology MeasureTheory
open scoped Topology

namespace PercLib.CriticalLRP.VolumeMoments.LemmaI410

/-- Tail-local bootstrap with constant additive and normalized error bounds.
The constants are used only on the current tail. -/
theorem bootstrap_general_const_add_tail_ae
    {α β q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hq : 0 < q)
    {F e : ℝ → ℝ} {D₀ D : ℝ} {r : ℝ}
    (hac : ∀ R, r ≤ R → AbsolutelyContinuousOnInterval F r R)
    (hae : ∀ r, 0 < r → ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ici r)),
      HasDerivAt F ((1 - e t) * β * t ^ (-α - 1) * (F t) ^ 2) t)
    (hmeas : Measurable e)
    (hpos : ∀ r, 1 ≤ r → 0 < F r)
    (hmono : ∀ r s, 1 ≤ r → r ≤ s → F r ≤ F s)
    {r₀ : ℝ} (hr₀ : 1 ≤ r₀) (hbdd : ∀ r, r₀ ≤ r → F r ≤ 2 * α / β * r ^ α)
    (hmin : ∀ b, 1 ≤ b → (∀ r, b ≤ r → F r ≤ 2 * α / β * r ^ α) → r₀ ≤ b)
    (hr1 : 1 ≤ r) (_hD₀ : 0 ≤ D₀) (hD : 0 ≤ D)
    (herr : ∀ s, r ≤ s → |e s| ≤ D₀ + D * (F s / (α / β * s ^ α)) ^ q)
    (hsmall : D₀ + (2 : ℝ) ^ q * D *
      ((max r r₀ / r) ^ (α * q)) ≤ 1 / 4) :
    r₀ ≤ r := by
  have h2q : 0 < (2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
  have hbound : ∀ s, r ≤ s → |e s| ≤ D₀ + (2 : ℝ) ^ q * D *
      (((max s r₀) / s) ^ (α * q)) := by
    intro s hrs
    have hs : 1 ≤ s := hr1.trans hrs
    have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
    have hmaxpos : 0 < max s r₀ := lt_of_lt_of_le hs0 (le_max_left s r₀)
    have hmaxnonneg : 0 ≤ max s r₀ := le_of_lt hmaxpos
    have hFmax : F s ≤ (2 * α / β) * ((max s r₀) ^ α) := by
      rcases le_total r₀ s with h | h
      · rw [max_eq_left h]
        exact hbdd s h
      · have h1 : F s ≤ F r₀ := hmono s r₀ hs h
        have h2 : F r₀ ≤ 2 * α / β * r₀ ^ α := hbdd r₀ le_rfl
        rw [max_eq_right h]
        linarith
    have hratio : F s / (α / β * s ^ α) ≤ 2 * (((max s r₀) / s) ^ α) := by
      rw [div_le_iff₀ (by positivity)]
      calc F s ≤ (2 * α / β) * ((max s r₀) ^ α) := hFmax
        _ = 2 * (((max s r₀) / s) ^ α) * (α / β * s ^ α) := by
            rw [Real.div_rpow hmaxnonneg hs0.le]
            field_simp
    have hnonneg : 0 ≤ F s / (α / β * s ^ α) :=
      le_of_lt (div_pos (hpos s hs) (by positivity))
    have hpow : (F s / (α / β * s ^ α)) ^ q ≤
        (2 : ℝ) ^ q * (((max s r₀) / s) ^ (α * q)) := by
      have h1 : (F s / (α / β * s ^ α)) ^ q ≤
          (2 * (((max s r₀) / s) ^ α)) ^ q := Real.rpow_le_rpow hnonneg hratio hq.le
      have h2 : (2 * (((max s r₀) / s) ^ α)) ^ q =
          (2 : ℝ) ^ q * (((max s r₀) / s) ^ (α * q)) := by
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by positivity) α),
          ← Real.rpow_mul (by positivity), mul_comm]
      linarith
    calc
      |e s| ≤ D₀ + D * (F s / (α / β * s ^ α)) ^ q := herr s hrs
      _ ≤ D₀ + D * ((2 : ℝ) ^ q * (((max s r₀) / s) ^ (α * q))) := by
        exact add_le_add (le_refl D₀) (mul_le_mul_of_nonneg_left hpow hD)
      _ = D₀ + (2 : ℝ) ^ q * D * (((max s r₀) / s) ^ (α * q)) := by ring
  have herr14 : ∀ s, r ≤ s → |e s| ≤ 1 / 4 := by
    intro s hrs
    have hs1 : 1 ≤ s := hr1.trans hrs
    have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs1
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    have h := hbound s hrs
    rcases le_total r₀ s with hrs₀ | hrs₀
    · rw [max_eq_left hrs₀] at h
      have hone : (1 : ℝ) ≤ (max r r₀ / r) ^ (α * q) := by
        have hle : (1 : ℝ) ≤ max r r₀ / r := by
          rw [le_div_iff₀ hr0]
          simp
        calc (1 : ℝ) = (1 : ℝ) ^ (α * q) := by rw [Real.one_rpow]
          _ ≤ (max r r₀ / r) ^ (α * q) :=
            Real.rpow_le_rpow (by norm_num) hle (by positivity)
      rw [div_self hs0.ne', Real.one_rpow] at h
      have hle : D₀ + (2 : ℝ) ^ q * D ≤
          D₀ + (2 : ℝ) ^ q * D * ((max r r₀ / r) ^ (α * q)) := by
        have hmul : (2 : ℝ) ^ q * D ≤
            (2 : ℝ) ^ q * D * ((max r r₀ / r) ^ (α * q)) := by
          calc
            (2 : ℝ) ^ q * D = (2 : ℝ) ^ q * D * 1 := by ring
            _ ≤ (2 : ℝ) ^ q * D * ((max r r₀ / r) ^ (α * q)) :=
              mul_le_mul_of_nonneg_left hone (mul_nonneg h2q.le hD)
        linarith
      exact h.trans (by simpa only [mul_one] using hle.trans hsmall)
    · have hmaxs : max s r₀ = r₀ := max_eq_right hrs₀
      rw [hmaxs] at h
      have hmaxr : max r r₀ = r₀ := max_eq_right (hrs.trans hrs₀)
      have hratio : (r₀ / s) ^ (α * q) ≤ (r₀ / r) ^ (α * q) := by
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        have hdiv : r₀ / s ≤ r₀ / r := by
          have hi := one_div_le_one_div_of_le hr0 hrs
          calc r₀ / s = r₀ * (1 / s) := by rw [mul_one_div]
            _ ≤ r₀ * (1 / r) := mul_le_mul_of_nonneg_left hi (by linarith)
            _ = r₀ / r := by rw [mul_one_div]
        exact hdiv
      have hle : D₀ + (2 : ℝ) ^ q * D * ((r₀ / s) ^ (α * q)) ≤
          D₀ + (2 : ℝ) ^ q * D * ((r₀ / r) ^ (α * q)) := by
        have hm : (2 : ℝ) ^ q * D * ((r₀ / s) ^ (α * q)) ≤
            (2 : ℝ) ^ q * D * ((r₀ / r) ^ (α * q)) :=
          mul_le_mul_of_nonneg_left hratio (mul_nonneg h2q.le hD)
        linarith
      rw [hmaxr] at hsmall
      exact h.trans (hle.trans hsmall)
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hadm : ∀ s, r ≤ s → F s ≤ 2 * α / β * s ^ α := by
    exact admissible_of_error_quarter_ae hα hβ hr0 hac
      (fun x hx => hpos x (hr1.trans hx)) (hae r hr0) hmeas herr14
  exact hmin r hr1 hadm

end PercLib.CriticalLRP.VolumeMoments.LemmaI410


namespace PercLib.CriticalLRP.VolumeMoments.LemmaI410

/-- Uniform thresholds for an additive plus normalized error, with both
coefficients merely converging to zero. -/
theorem exists_uniform_threshold_of_add_delta_ae
    {α βc q : ℝ} (hα : 0 < α) (_hβc : 0 < βc) (hq : 0 < q)
    {δ₀ δ₁ : ℝ → ℝ} {F e : ℝ → ℝ → ℝ} {r₀ : ℝ → ℝ}
    (hδ₀ : Tendsto δ₀ atTop (𝓝 0)) (hδ₁ : Tendsto δ₁ atTop (𝓝 0))
    (hac : ∀ β r R, βc / 2 ≤ β → β ≤ βc → 1 ≤ r → r ≤ R →
      AbsolutelyContinuousOnInterval (F β) r R)
    (hae : ∀ β r, βc / 2 ≤ β → β ≤ βc → 0 < r →
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ici r)),
        HasDerivAt (F β) ((1 - e β t) * β * t ^ (-α - 1) * (F β t) ^ 2) t)
    (hmeas : ∀ β, Measurable (e β))
    (hpos : ∀ β r, βc / 2 ≤ β → β ≤ βc → 1 ≤ r → 0 < F β r)
    (hmono : ∀ β r s, βc / 2 ≤ β → β ≤ βc → 1 ≤ r →
      r ≤ s → F β r ≤ F β s)
    (herr : ∀ β r, βc / 2 ≤ β → β ≤ βc → 1 ≤ r →
      |e β r| ≤ δ₀ r + δ₁ r * (F β r / (α / β * r ^ α)) ^ q)
    (hr₀1 : ∀ β, βc / 2 ≤ β → β < βc → 1 ≤ r₀ β)
    (hbdd : ∀ β r, βc / 2 ≤ β → β < βc → r₀ β ≤ r →
      F β r ≤ 2 * α / β * r ^ α)
    (hmin : ∀ β b, βc / 2 ≤ β → β < βc → 1 ≤ b →
      (∀ r, b ≤ r → F β r ≤ 2 * α / β * r ^ α) → r₀ β ≤ b) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ β, βc / 2 ≤ β → β < βc → r₀ β ≤ R := by
  let D₀ : ℝ := 1 / 16
  let D : ℝ := 1 / (16 * (2 : ℝ) ^ q * (2 : ℝ) ^ (α * q))
  have hD₀ : 0 < D₀ := by dsimp [D₀]; norm_num
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 ((tendsto_order.1 hδ₀).2 D₀ hD₀)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 ((tendsto_order.1 hδ₁).2 D hD)
  refine ⟨max 2 (2 * max R₀ R₁),
    le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_max_left _ _), ?_⟩
  intro β hβlo hβhi
  by_contra hcon
  rw [not_le] at hcon
  have hr₀2 : 2 < r₀ β := lt_of_le_of_lt (le_max_left 2 (2 * max R₀ R₁)) hcon
  have hr₀pos : 0 < r₀ β := by linarith
  have hr1 : 1 ≤ r₀ β / 2 := by linarith
  have hrR₀ : R₀ ≤ r₀ β / 2 := by
    have hR := le_max_right 2 (2 * max R₀ R₁)
    have hRR : R₀ ≤ max R₀ R₁ := le_max_left _ _
    linarith
  have hrR₁ : R₁ ≤ r₀ β / 2 := by
    have hR := le_max_right 2 (2 * max R₀ R₁)
    have hRR : R₁ ≤ max R₀ R₁ := le_max_right _ _
    linarith
  have hβ0 : 0 < β := by linarith
  have hmax : max (r₀ β / 2) (r₀ β) = r₀ β := max_eq_right (by linarith)
  have hratio : r₀ β / (r₀ β / 2) = (2 : ℝ) := by field_simp
  have hsmall : D₀ + (2 : ℝ) ^ q * D *
      ((max (r₀ β / 2) (r₀ β) / (r₀ β / 2)) ^ (α * q)) ≤ 1 / 4 := by
    rw [hmax, hratio]
    dsimp [D₀, D]
    field_simp
    norm_num
  have herrTail : ∀ s, r₀ β / 2 ≤ s →
      |e β s| ≤ D₀ + D * (F β s / (α / β * s ^ α)) ^ q := by
    intro s hrs
    have hs1 : 1 ≤ s := hr1.trans hrs
    have hs0 : δ₀ s ≤ D₀ := (hR₀ s (hrR₀.trans hrs)).le
    have hsD : δ₁ s ≤ D := (hR₁ s (hrR₁.trans hrs)).le
    have hq0 : 0 ≤ (F β s / (α / β * s ^ α)) ^ q := by
      apply Real.rpow_nonneg
      exact (div_pos (hpos β s hβlo hβhi.le hs1) (by positivity)).le
    exact (herr β s hβlo hβhi.le hs1).trans
      (add_le_add hs0 (mul_le_mul_of_nonneg_right hsD hq0))
  have hboot := bootstrap_general_const_add_tail_ae
    (F := F β) (e := e β) (D₀ := D₀) (D := D) (r₀ := r₀ β)
    (r := r₀ β / 2) hα hβ0 hq
    (fun R hR => hac β (r₀ β / 2) R hβlo hβhi.le hr1 hR)
    (fun r hr => hae β r hβlo hβhi.le hr) (hmeas β)
    (fun r hr => hpos β r hβlo hβhi.le hr)
    (fun r s hr hrs => hmono β r s hβlo hβhi.le hr hrs)
    (hr₀1 β hβlo hβhi) (fun r hr => hbdd β r hβlo hβhi hr)
    (fun b hb h => hmin β b hβlo hβhi hb h) hr1 hD₀.le hD.le herrTail hsmall
  have hhalf : r₀ β / 2 < r₀ β := by linarith
  exact (not_le.2 hhalf) hboot

/-- Critical left limit for the additive vanishing-error bootstrap. -/
theorem critical_bound_of_add_delta_ae
    {α βc q : ℝ} (hα : 0 < α) (hβc : 0 < βc) (hq : 0 < q)
    {δ₀ δ₁ : ℝ → ℝ} {F e : ℝ → ℝ → ℝ} {r₀ : ℝ → ℝ}
    (hδ₀ : Tendsto δ₀ atTop (𝓝 0)) (hδ₁ : Tendsto δ₁ atTop (𝓝 0))
    (hac : ∀ β r R, βc / 2 ≤ β → β ≤ βc → 1 ≤ r → r ≤ R →
      AbsolutelyContinuousOnInterval (F β) r R)
    (hae : ∀ β r, βc / 2 ≤ β → β ≤ βc → 0 < r →
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ici r)),
        HasDerivAt (F β) ((1 - e β t) * β * t ^ (-α - 1) * (F β t) ^ 2) t)
    (hmeas : ∀ β, Measurable (e β))
    (hpos : ∀ β r, βc / 2 ≤ β → β ≤ βc → 1 ≤ r → 0 < F β r)
    (hmono : ∀ β r s, βc / 2 ≤ β → β ≤ βc → 1 ≤ r →
      r ≤ s → F β r ≤ F β s)
    (herr : ∀ β r, βc / 2 ≤ β → β ≤ βc → 1 ≤ r →
      |e β r| ≤ δ₀ r + δ₁ r * (F β r / (α / β * r ^ α)) ^ q)
    (hr₀1 : ∀ β, βc / 2 ≤ β → β < βc → 1 ≤ r₀ β)
    (hbdd : ∀ β r, βc / 2 ≤ β → β < βc → r₀ β ≤ r →
      F β r ≤ 2 * α / β * r ^ α)
    (hmin : ∀ β b, βc / 2 ≤ β → β < βc → 1 ≤ b →
      (∀ r, b ≤ r → F β r ≤ 2 * α / β * r ^ α) → r₀ β ≤ b)
    (hmeet : ∀ r, 1 ≤ r → Tendsto (fun β => F β r) (𝓝[<] βc) (𝓝 (F βc r))) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r, R ≤ r → F βc r ≤ 2 * α / βc * r ^ α := by
  obtain ⟨R, hR1, hR⟩ := exists_uniform_threshold_of_add_delta_ae hα hβc hq hδ₀ hδ₁
    hac hae hmeas hpos hmono herr hr₀1 hbdd hmin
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
