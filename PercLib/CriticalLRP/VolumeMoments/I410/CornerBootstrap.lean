/- Corner-safe general marginal bootstrap for Lemma I.4.10. -/
module

public import PercLib.CriticalLRP.VolumeMoments.I410.CornerBasic

/-!
# Hutchcroft Lemma I.4.10: supporting analysis in CornerBootstrap.
-/

@[expose] public section

open Filter Set Topology MeasureTheory
open scoped Topology

namespace PercLib.CriticalLRP.VolumeMoments.LemmaI410

/-- General marginal bootstrap with absolute continuity and an a.e. ODE.
The scale estimates are those of `bootstrap_general`; attained-radius two-sided
differentiability is not assumed anywhere. -/
theorem bootstrap_general_ae
    {α β q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hq : 0 < q)
    {F e ε : ℝ → ℝ}
    (hac : ∀ r R, r ≤ R → AbsolutelyContinuousOnInterval F r R)
    (hae : ∀ r, 0 < r → ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ici r)),
      HasDerivAt F ((1 - e t) * β * t ^ (-α - 1) * (F t) ^ 2) t)
    (hmeas : Measurable e)
    (hpos : ∀ r, 1 ≤ r → 0 < F r)
    (hmono : ∀ r s, 1 ≤ r → r ≤ s → F r ≤ F s)
    (hεpos : ∀ r, 1 ≤ r → 0 < ε r)
    (hεmono : ∀ r s, 1 ≤ r → r ≤ s → ε s ≤ ε r)
    (herr : ∀ r, 1 ≤ r → |e r| ≤ ε r * (F r / (α / β * r ^ α)) ^ q)
    {r₀ : ℝ} (hr₀ : 1 ≤ r₀) (hbdd : ∀ r, r₀ ≤ r → F r ≤ 2 * α / β * r ^ α)
    (hmin : ∀ b, 1 ≤ b → (∀ r, b ≤ r → F r ≤ 2 * α / β * r ^ α) → r₀ ≤ b)
    {r : ℝ} (hr1 : 1 ≤ r)
    (hsmall : (2 : ℝ) ^ q * ε r * ((max r r₀ / r) ^ (α * q)) ≤ 1 / 4) :
    r₀ ≤ r := by
  -- step 1: the error is controlled by `2^q ε(s) (max s r₀ / s)^{αq}`
  have hbound : ∀ s, 1 ≤ s →
      |e s| ≤ (2 : ℝ) ^ q * ε s * (((max s r₀) / s) ^ (α * q)) := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
    have hmaxpos : 0 < max s r₀ := lt_of_lt_of_le hs0 (le_max_left s r₀)
    have hmaxnonneg : 0 ≤ max s r₀ := le_of_lt hmaxpos
    have hFmax : F s ≤ (2 * α / β) * ((max s r₀) ^ α) := by
      rcases le_total r₀ s with h | h
      · rw [max_eq_left h]; exact hbdd s h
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
    have hcube : (F s / (α / β * s ^ α)) ^ q ≤
        (2 : ℝ) ^ q * (((max s r₀) / s) ^ (α * q)) := by
      have h1 : (F s / (α / β * s ^ α)) ^ q
          ≤ (2 * (((max s r₀) / s) ^ α)) ^ q := Real.rpow_le_rpow hnonneg hratio hq.le
      have h2 : (2 * (((max s r₀) / s) ^ α)) ^ q
          = (2 : ℝ) ^ q * (((max s r₀) / s) ^ (α * q)) := by
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by positivity) α),
          ← Real.rpow_mul (by positivity), mul_comm]
      linarith
    calc |e s| ≤ ε s * (F s / (α / β * s ^ α)) ^ q := herr s hs
      _ ≤ ε s * ((2 : ℝ) ^ q * (((max s r₀) / s) ^ (α * q))) :=
          mul_le_mul_of_nonneg_left hcube (le_of_lt (hεpos s hs))
      _ = (2 : ℝ) ^ q * ε s * (((max s r₀) / s) ^ (α * q)) := by ring
  -- step 2: the error is `≤ 1/4` on `[r, ∞)`
  have herr14 : ∀ s, r ≤ s → |e s| ≤ 1 / 4 := by
    intro s hrs
    have hs1 : 1 ≤ s := le_trans hr1 hrs
    have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs1
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    have h8 := hbound s hs1
    have hεsr : ε s ≤ ε r := hεmono r s hr1 hrs
    rcases le_total r₀ s with h | h
    · -- `s ≥ r₀`: `max s r₀ = s`, so the bound is `2^q ε s ≤ 2^q ε r ≤ 1/4`
      have hmax : max s r₀ = s := max_eq_left h
      rw [hmax] at h8
      have hone : (1 : ℝ) ≤ (max r r₀ / r) ^ (α * q) := by
        have hle : (1 : ℝ) ≤ max r r₀ / r := by
          rw [le_div_iff₀ hr0]
          simp
        calc (1 : ℝ) = (1 : ℝ) ^ (α * q) := by rw [Real.one_rpow]
          _ ≤ (max r r₀ / r) ^ (α * q) :=
              Real.rpow_le_rpow (by norm_num) hle (by positivity)
      have h8' : (2 : ℝ) ^ q * ε s * ((s / s) ^ (α * q)) = (2 : ℝ) ^ q * ε s := by
        rw [div_self (ne_of_gt hs0), Real.one_rpow, mul_one]
      rw [h8'] at h8
      have h2q : 0 < (2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
      have hε8 : (2 : ℝ) ^ q * ε s ≤ 1 / 4 := by
        have h1 : (2 : ℝ) ^ q * ε r ≤
            (2 : ℝ) ^ q * ε r * ((max r r₀ / r) ^ (α * q)) := by
          calc (2 : ℝ) ^ q * ε r = (2 : ℝ) ^ q * ε r * 1 := by ring
            _ ≤ (2 : ℝ) ^ q * ε r * ((max r r₀ / r) ^ (α * q)) :=
                mul_le_mul_of_nonneg_left hone (le_of_lt (mul_pos h2q (hεpos r hr1)))
        have h2 : (2 : ℝ) ^ q * ε s ≤ (2 : ℝ) ^ q * ε r :=
          mul_le_mul_of_nonneg_left hεsr (le_of_lt h2q)
        linarith
      linarith
    · -- `s < r₀`: `max s r₀ = r₀`
      have hmax : max s r₀ = r₀ := max_eq_right h
      rw [hmax] at h8
      have hmaxr : max r r₀ = r₀ := max_eq_right (le_trans hrs h)
      rw [hmaxr] at hsmall
      have h1 : (r₀ / s) ^ (α * q) ≤ (r₀ / r) ^ (α * q) := by
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        have hdiv : r₀ / s ≤ r₀ / r := by
          have := one_div_le_one_div_of_le hr0 hrs
          calc r₀ / s = r₀ * (1 / s) := by rw [mul_one_div]
            _ ≤ r₀ * (1 / r) := mul_le_mul_of_nonneg_left this (by linarith : (0:ℝ) ≤ r₀)
            _ = r₀ / r := by rw [mul_one_div]
        exact hdiv
      have h2q : 0 < (2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
      have h3 : (2 : ℝ) ^ q * ε s ≤ (2 : ℝ) ^ q * ε r :=
        mul_le_mul_of_nonneg_left hεsr (le_of_lt h2q)
      have h2 : (2 : ℝ) ^ q * ε s * ((r₀ / s) ^ (α * q))
          ≤ (2 : ℝ) ^ q * ε r * ((r₀ / r) ^ (α * q)) :=
        mul_le_mul h3 h1 (Real.rpow_nonneg (by positivity) _)
          (le_of_lt (mul_pos h2q (hεpos r hr1)))
      linarith
  -- step 3: apply the corner-safe ODE comparison from scale `r`
  have hadm : ∀ s, r ≤ s → F s ≤ 2 * α / β * s ^ α := by
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    exact admissible_of_error_quarter_ae hα hβ hr0 (hac r)
      (fun x hx => hpos x (le_trans hr1 hx)) (hae r hr0) hmeas herr14
  exact hmin r hr1 hadm

end PercLib.CriticalLRP.VolumeMoments.LemmaI410
