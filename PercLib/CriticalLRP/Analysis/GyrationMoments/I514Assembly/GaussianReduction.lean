/-
Integration source:
Source overlay: `.ultramath/smx9xhkmx/m3/src/`.
Integrated Lean module: `.ultramath/smx9xhkmx/m3/GaussianReduction.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Remaining source/maths inputs stay explicit at their conditional scope.
-/

module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I514Assembly.Basic

/-! # Elimination of positive-`c` terms in the Gaussian I.5.18 driver -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Topology BigOperators ENNReal NNReal

namespace PercLib.CriticalLRP.I514

open PercLib.CriticalLRP.Analysis
open PercLib.CriticalLRP.EvenMoment
open PercLib.CriticalLRP.I518

noncomputable section

/-- Lower-order Gaussian asymptotics and the exact second-moment scale limit
`r²G/F₁ → 0` reduce the full trinomial I.5.18 driver to (I.5.22).
No part of the conclusion is assumed for order `p`. -/
theorem gaussian_driver_ratio_of_lower {α β : ℝ} (hα : 0 < α)
    {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {B : ℕ → ℝ} {p : ℕ} (hp : 2 ≤ p)
    (hF0 : F 0 = G) (hB0 : B 0 = 1)
    (hGpos : ∀ᶠ r in atTop, 0 < G r) (hF1pos : ∀ᶠ r in atTop, 0 < F 1 r)
    (hGnorm : Tendsto (fun r => β * r ^ (-α) * G r) atTop (𝓝 α))
    (hq : Tendsto (fun r => r ^ 2 * G r / F 1 r) atTop (𝓝 0))
    (hlower : ∀ a, a < p → 1 ≤ a → Tendsto (fun r => F a r /
      (dispCoeff a * evenScale (F 1) G a r)) atTop (𝓝 1)) :
    Tendsto (fun r => stableDriver β α F B p r /
      ((α / G r) * (∑ a ∈ Finset.Icc 1 (p - 1),
        ((2 * p).choose (2 * a) : ℝ) * F a r * F (p - a) r))) atTop (𝓝 1) := by
  let H : ℝ → ℝ := evenScale (F 1) G p
  let base : ℕ → ℝ → ℝ := gaussianBaseScale F G
  let S : ℝ → ℝ := fun r => ∑ a ∈ Finset.Icc 1 (p - 1),
    ((2 * p).choose (2 * a) : ℝ) * F a r * F (p - a) r
  let K : ℝ := ∑ a ∈ Finset.Icc 1 (p - 1),
    ((2 * p).choose (2 * a) : ℝ) * dispCoeff a * dispCoeff (p - a)
  have hKpos : 0 < K := by
    change 0 < ∑ a ∈ Finset.Icc 1 (p - 1),
      ((2 * p).choose (2 * a) : ℝ) * dispCoeff a * dispCoeff (p - a)
    rw [← dispCoeff_recurrence p hp]
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have hp' : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    exact mul_pos hp1 (dispCoeff_pos p)
  have hHpos : ∀ᶠ r in atTop, 0 < H r := by
    filter_upwards [hGpos, hF1pos] with r hG hF
    exact evenScale_pos (by omega) hF hG
  have hbase : ∀ a, a < p → Tendsto (fun r => F a r /
      (dispCoeff a * base a r)) atTop (𝓝 1) := by
    intro a ha
    cases a with
    | zero =>
        have he : (fun r => F 0 r / (dispCoeff 0 * base 0 r)) =ᶠ[atTop]
            fun _ => (1 : ℝ) := by
          filter_upwards [hGpos] with r hG
          simp [base, hF0, dispCoeff, hG.ne']
        exact tendsto_const_nhds.congr' he.symm
    | succ a =>
        simpa [base, gaussianBaseScale_of_pos (Nat.succ_pos a)] using
          hlower (a + 1) ha (Nat.succ_pos a)
  have hterm : ∀ a ∈ Finset.Icc 1 (p - 1),
      Tendsto (fun r => F a r * F (p - a) r / (G r * H r)) atTop
        (𝓝 (dispCoeff a * dispCoeff (p - a))) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hap : a ≤ p - 1 := (Finset.mem_Icc.mp ha).2
    have halt : a < p := by omega
    have hblt : p - a < p := by omega
    have hb1 : 1 ≤ p - a := by omega
    have hprod := (hbase a halt).mul (hbase (p - a) hblt)
    rw [mul_one] at hprod
    have hconst := hprod.const_mul (dispCoeff a * dispCoeff (p - a))
    simp only [mul_one] at hconst
    refine hconst.congr' ?_
    filter_upwards [hGpos, hHpos, hF1pos] with r hG hH hF
    have hAa : dispCoeff a ≠ 0 := (dispCoeff_pos a).ne'
    have hAb : dispCoeff (p - a) ≠ 0 := (dispCoeff_pos (p - a)).ne'
    have hba : base a r ≠ 0 := by
      change gaussianBaseScale F G a r ≠ 0
      rw [gaussianBaseScale_of_pos ha1]
      exact (evenScale_pos ha1 hF hG).ne'
    have hbb : base (p - a) r ≠ 0 := by
      change gaussianBaseScale F G (p - a) r ≠ 0
      rw [gaussianBaseScale_of_pos hb1]
      exact (evenScale_pos hb1 hF hG).ne'
    have hAB : base a r * base (p - a) r = G r * H r := by
      change base a r * base (p - a) r = G r * evenScale (F 1) G p r
      rw [← gaussianBaseScale_of_pos (by omega : 1 ≤ p)]
      exact gaussianBaseScale_mul a (p - a) hG.ne' |>.trans (by rw [show a + (p - a) = p by omega])
    rw [← hAB]
    field_simp
  have hsumlim : Tendsto (fun r => ∑ a ∈ Finset.Icc 1 (p - 1),
      ((2 * p).choose (2 * a) : ℝ) *
        (F a r * F (p - a) r / (G r * H r))) atTop
      (𝓝 (∑ a ∈ Finset.Icc 1 (p - 1),
        ((2 * p).choose (2 * a) : ℝ) * (dispCoeff a * dispCoeff (p - a)))) := by
    apply tendsto_finsetSum
    intro a ha
    exact tendsto_const_nhds.mul (hterm a ha)
  have hKval : (∑ a ∈ Finset.Icc 1 (p - 1),
      ((2 * p).choose (2 * a) : ℝ) * (dispCoeff a * dispCoeff (p - a))) = K := by
    dsimp [K]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hsum : Tendsto (fun r => S r / (K * G r * H r)) atTop (𝓝 1) := by
    have hdiv := hsumlim.div_const K
    rw [hKval, div_self hKpos.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hGpos, hHpos] with r hG hH
    dsimp [S]
    rw [Finset.sum_div, Finset.sum_div (Finset.Icc 1 (p - 1))
      (fun a => ((2 * p).choose (2 * a) : ℝ) * F a r * F (p - a) r)
      (K * G r * H r)]
    apply Finset.sum_congr rfl
    intro a _
    field_simp
  have hzeroNorm : Tendsto (fun r => S r / (G r * H r)) atTop (𝓝 K) := by
    have hmul := hsum.const_mul K
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [hGpos, hHpos] with r hG hH
    field_simp [hKpos.ne']
  have hposTerm : ∀ a ∈ Finset.range (p + 1), ∀ b ∈ Finset.range (p + 1 - a),
      Tendsto (fun r =>
        (if a = p ∨ b = p ∨ p - a - b = 0 then (0 : ℝ) else
          triCoeff p a b (p - a - b) * F a r * F b r *
            r ^ (2 * (p - a - b)) * B (p - a - b)) / (G r * H r)) atTop
        (𝓝 0) := by
    intro a ha b hb
    by_cases hbad : a = p ∨ b = p ∨ p - a - b = 0
    · simp [hbad]
    · have hc : 0 < p - a - b := by omega
      have halt : a < p := by omega
      have hblt : b < p := by omega
      have hkc : (a + b) + (p - a - b) = p := by
        have ha' := Finset.mem_range.mp ha
        have hb' := Finset.mem_range.mp hb
        omega
      have hprod := (hbase a halt).mul (hbase b hblt)
      rw [mul_one] at hprod
      have hpow : Tendsto (fun r => (r ^ 2 * G r / F 1 r) ^ (p - a - b)) atTop
          (𝓝 0) := by
        convert hq.pow (p - a - b) using 1
        simp [Nat.ne_of_gt hc]
      have hlim := (hprod.mul hpow).const_mul
        (triCoeff p a b (p - a - b) * dispCoeff a * dispCoeff b * B (p - a - b))
      simp only [mul_zero] at hlim
      simp only [hbad, ↓reduceIte]
      refine hlim.congr' ?_
      filter_upwards [hGpos, hHpos, hF1pos] with r hG hH hF
      have hG0 : G r ≠ 0 := hG.ne'
      have hF0' : F 1 r ≠ 0 := hF.ne'
      have hQ := gaussianBaseScale_mul_natPow_div_evenScale
        (F := F) (G := G) (p := p) (k := a + b) (c := p - a - b)
        (by omega) hkc hG0 hF0'
      have hmul := gaussianBaseScale_mul (F := F) (G := G) a b hG0
      have hbasek : gaussianBaseScale F G (a + b) r = base a r * base b r / G r := by
        change gaussianBaseScale F G (a + b) r =
          gaussianBaseScale F G a r * gaussianBaseScale F G b r / G r
        rw [hmul]
        field_simp
      change triCoeff p a b (p - a - b) * dispCoeff a * dispCoeff b * B (p - a - b) *
        ((F a r / (dispCoeff a * base a r)) * (F b r / (dispCoeff b * base b r)) *
          (r ^ 2 * G r / F 1 r) ^ (p - a - b)) = _
      rw [← hQ, hbasek]
      change _ = triCoeff p a b (p - a - b) * F a r * F b r *
        r ^ (2 * (p - a - b)) * B (p - a - b) / (G r * evenScale (F 1) G p r)
      have hba : base a r ≠ 0 := by
        change gaussianBaseScale F G a r ≠ 0
        rcases eq_or_ne a 0 with rfl | ha0
        · simp [hG0]
        · rw [gaussianBaseScale_of_pos (Nat.one_le_iff_ne_zero.mpr ha0)]
          exact (evenScale_pos (Nat.one_le_iff_ne_zero.mpr ha0) hF hG).ne'
      have hbb : base b r ≠ 0 := by
        change gaussianBaseScale F G b r ≠ 0
        rcases eq_or_ne b 0 with rfl | hb0
        · simp [hG0]
        · rw [gaussianBaseScale_of_pos (Nat.one_le_iff_ne_zero.mpr hb0)]
          exact (evenScale_pos (Nat.one_le_iff_ne_zero.mpr hb0) hF hG).ne'
      have hda : dispCoeff a ≠ 0 := (dispCoeff_pos a).ne'
      have hdb : dispCoeff b ≠ 0 := (dispCoeff_pos b).ne'
      field_simp [hda, hdb]
  have hpositiveNorm : Tendsto (fun r => gaussianPositiveTriSum F B p r /
      (G r * H r)) atTop (𝓝 0) := by
    unfold gaussianPositiveTriSum
    simp_rw [Finset.sum_div]
    simpa using tendsto_finsetSum _ (fun a ha =>
      tendsto_finsetSum _ (fun b hb => hposTerm a ha b hb))
  have hfullNorm : Tendsto (fun r => momentTriSum F B p r /
      (G r * H r)) atTop (𝓝 K) := by
    have hadd := hzeroNorm.add hpositiveNorm
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [] with r
    rw [← add_div]
    have hz : S r = gaussianZeroTriSum F B p r :=
      (gaussianZeroTriSum_eq_czero_sum hB0 hp r).symm
    rw [hz, ← momentTriSum_eq_gaussian_zero_add_positive]
  have hfullH : Tendsto (fun r => stableDriver β α F B p r / H r) atTop (𝓝 (α * K)) := by
    have hmul := hGnorm.mul hfullNorm
    refine hmul.congr' ?_
    filter_upwards [hGpos, hHpos] with r hG hH
    unfold stableDriver
    field_simp
  have hsimpleH : Tendsto (fun r => ((α / G r) * S r) / H r) atTop (𝓝 (α * K)) := by
    have hmul := hzeroNorm.const_mul α
    refine hmul.congr' ?_
    filter_upwards [hGpos] with r hG
    field_simp
  have hratio := hfullH.div hsimpleH (mul_ne_zero hα.ne' hKpos.ne')
  rw [div_self (mul_ne_zero hα.ne' hKpos.ne')] at hratio
  refine hratio.congr' ?_
  filter_upwards [hHpos] with r hH
  change (stableDriver β α F B p r / evenScale (F 1) G p r) /
      (((α / G r) * S r) / evenScale (F 1) G p r) = _
  have hH0 : evenScale (F 1) G p r ≠ 0 := hH.ne'
  field_simp [hH0]
  rfl

end
end PercLib.CriticalLRP.I514

#print axioms PercLib.CriticalLRP.I514.gaussian_driver_ratio_of_lower

namespace PercLib.CriticalLRP.I514

noncomputable section

/-- If full and simplified drivers have ratio one, then the corresponding
whole ODE right-hand sides also have ratio one.  The common numerator is
nonnegative and the simplified driver is eventually positive. -/
theorem whole_rhs_ratio_of_driver_ratio {A D d : ℝ → ℝ}
    (hA : ∀ r, 0 ≤ A r) (hd : ∀ᶠ r in atTop, 0 < d r)
    (hdriver : Tendsto (fun r => D r / d r) atTop (𝓝 1)) :
    Tendsto (fun r => ((A r + D r) / r) / ((A r + d r) / r)) atTop (𝓝 1) := by
  have hz : Tendsto (fun r => D r / d r - 1) atTop (𝓝 0) := by
    simpa using hdriver.sub_const 1
  have hzabs : Tendsto (fun r => |D r / d r - 1|) atTop (𝓝 0) := by
    simpa using hz.abs
  have hAd : ∀ᶠ r in atTop, 0 < A r + d r := by
    filter_upwards [hd] with r hr
    linarith [hA r]
  have hbound : ∀ᶠ r in atTop,
      |(D r / d r - 1) * (d r / (A r + d r))| ≤ |D r / d r - 1| := by
    filter_upwards [hd, hAd] with r hdr hAdr
    rw [abs_mul, abs_of_nonneg (div_nonneg hdr.le (add_nonneg (hA r) hdr.le))]
    have hw0 : 0 ≤ d r / (A r + d r) := div_nonneg hdr.le hAdr.le
    have hw1 : d r / (A r + d r) ≤ 1 := by
      rw [div_le_one hAdr]
      exact le_add_of_nonneg_left (hA r)
    exact mul_le_of_le_one_right (abs_nonneg _) hw1
  have hgabs : Tendsto (fun r => |(D r / d r - 1) * (d r / (A r + d r))|)
      atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun r => abs_nonneg _)) hbound hzabs
  have hg : Tendsto (fun r => (D r / d r - 1) * (d r / (A r + d r)))
      atTop (𝓝 0) := (tendsto_zero_iff_abs_tendsto_zero _).2 hgabs
  have hmain : Tendsto (fun r => (A r + D r) / (A r + d r)) atTop (𝓝 1) := by
    have hlim := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).add hg
    rw [add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hd, hAd] with r hdr hAdr
    field_simp [hdr.ne', hAdr.ne']
    ring
  refine hmain.congr' ?_
  filter_upwards [hd, hAd, eventually_gt_atTop (0 : ℝ)] with r hdr hAdr hr
  field_simp [hdr.ne', hAdr.ne', hr.ne']

end
end PercLib.CriticalLRP.I514

#print axioms PercLib.CriticalLRP.I514.whole_rhs_ratio_of_driver_ratio
