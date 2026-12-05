/-
Integration source:
Source overlay: `.ultramath/smx9xhkmx/m3/src/`.
Integrated Lean module: `.ultramath/smx9xhkmx/m3/GaussianInduction.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Remaining source/maths inputs stay explicit at their conditional scope.
-/

module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I514Assembly.GaussianReduction

/-! # The Gaussian I.5.14 induction directly from full I.5.18 -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Topology BigOperators

namespace PercLib.CriticalLRP.I514

open PercLib.CriticalLRP.Analysis
open PercLib.CriticalLRP.EvenMoment

noncomputable section

/-- The Gaussian all-`p` induction from a measurable derivative representative
and the source's full trinomial I.5.18 whole-ratio ODE.  Positive-`c` terms
are eliminated at each step using only strictly lower-order conclusions. -/
theorem evenMoment_induction_of_full_ratio
    {α β : ℝ} (hα : 0 < α)
    {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {B : ℕ → ℝ}
    {f' : ℕ → ℝ → ℝ} {r₀ : ℝ} (hr₀ : 1 ≤ r₀)
    (hFnonneg : ∀ p r, 0 ≤ F p r)
    (hGmeas : Measurable G) (hGrv : RegularlyVaryingAtTop G α)
    (hFmeas : ∀ p, 1 ≤ p → Measurable (F p))
    (hf'meas : ∀ p, Measurable (f' p))
    (hF1rv : RegularlyVaryingAtTop (F 1) (2 * α))
    (hGpos : ∀ᶠ r in atTop, 0 < G r) (hF1pos : ∀ᶠ r in atTop, 0 < F 1 r)
    (hF0 : F 0 = G) (hB0 : B 0 = 1)
    (hGnorm : Tendsto (fun r => β * r ^ (-α) * G r) atTop (𝓝 α))
    (hq : Tendsto (fun r => r ^ 2 * G r / F 1 r) atTop (𝓝 0))
    (hAC : ∀ p, 1 ≤ p → ∀ R, r₀ ≤ R → AbsolutelyContinuousOnInterval (F p) r₀ R)
    (hODE : ∀ p, 2 ≤ p → ∀ᵐ r ∂(volume.restrict (Ici r₀)),
      HasDerivAt (F p) (f' p r) r)
    (hfullratio : ∀ p, 2 ≤ p → Tendsto (fun r => f' p r /
      ((2 * α * F p r + stableDriver β α F B p r) / r)) atTop (𝓝 1)) :
    ∀ p, 1 ≤ p → Tendsto (fun r => F p r /
      (dispCoeff p * evenScale (F 1) G p r)) atTop (𝓝 1) := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hp
    rcases eq_or_lt_of_le hp with h1 | h2
    · subst h1
      have hEq : (fun r => F 1 r / (dispCoeff 1 * evenScale (F 1) G 1 r))
          =ᶠ[atTop] fun _ => (1 : ℝ) := by
        filter_upwards [hF1pos] with r hr
        have h1e : evenScale (F 1) G 1 r = F 1 r := by
          unfold evenScale
          simp
        rw [dispCoeff_one, one_mul, h1e, div_self hr.ne']
      exact tendsto_const_nhds.congr' hEq.symm
    · have hp2 : 2 ≤ p := h2
      set S : ℝ → ℝ := fun r => ∑ a ∈ Finset.Icc 1 (p - 1),
        ((2 * p).choose (2 * a) : ℝ) * F a r * F (p - a) r with hS
      set K : ℝ := ∑ a ∈ Finset.Icc 1 (p - 1),
        ((2 * p).choose (2 * a) : ℝ) * dispCoeff a * dispCoeff (p - a) with hK
      have hKpos : 0 < K := by
        rw [hK, ← dispCoeff_recurrence p hp2]
        have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
          have h2' : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
          linarith
        exact mul_pos hp1 (dispCoeff_pos p)
      have hHpos : ∀ᶠ r in atTop, 0 < evenScale (F 1) G p r := by
        filter_upwards [hGpos, hF1pos] with r hG h1r
        exact evenScale_pos hp h1r hG
      -- termwise convergence of the driving sum
      have hterm : ∀ a ∈ Finset.Icc 1 (p - 1),
          Tendsto (fun r => F a r * F (p - a) r / (G r * evenScale (F 1) G p r))
            atTop (𝓝 (dispCoeff a * dispCoeff (p - a))) := by
        intro a ha
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have hap : a ≤ p - 1 := (Finset.mem_Icc.mp ha).2
        have halt : a < p := by omega
        have hblt : p - a < p := by omega
        have hb1 : 1 ≤ p - a := by omega
        have hρa := ih a halt ha1
        have hρb := ih (p - a) hblt hb1
        have hprod := hρa.mul hρb
        rw [mul_one] at hprod
        have hconst := hprod.const_mul (dispCoeff a * dispCoeff (p - a))
        simp only [mul_one] at hconst
        refine hconst.congr' ?_
        filter_upwards [hGpos, hF1pos] with r hG h1r
        have hHa : evenScale (F 1) G a r ≠ 0 := (evenScale_pos ha1 h1r hG).ne'
        have hHb : evenScale (F 1) G (p - a) r ≠ 0 := (evenScale_pos hb1 h1r hG).ne'
        have hAB : evenScale (F 1) G a r * evenScale (F 1) G (p - a) r
            = G r * evenScale (F 1) G p r := by
          have h := evenScale_mul (F₁ := F 1) (G := G) ha1 hb1 hG.ne'
          rwa [show a + (p - a) = p from by omega] at h
        have hda : dispCoeff a ≠ 0 := (dispCoeff_pos a).ne'
        have hdb : dispCoeff (p - a) ≠ 0 := (dispCoeff_pos (p - a)).ne'
        rw [← hAB]
        field_simp
      have hsumlim : Tendsto (fun r => ∑ a ∈ Finset.Icc 1 (p - 1),
          ((2 * p).choose (2 * a) : ℝ) *
            (F a r * F (p - a) r / (G r * evenScale (F 1) G p r)))
          atTop (𝓝 (∑ a ∈ Finset.Icc 1 (p - 1),
            ((2 * p).choose (2 * a) : ℝ) * (dispCoeff a * dispCoeff (p - a)))) := by
        apply tendsto_finsetSum
        intro a ha
        exact tendsto_const_nhds.mul (hterm a ha)
      have hKval : (∑ a ∈ Finset.Icc 1 (p - 1),
            ((2 * p).choose (2 * a) : ℝ) * (dispCoeff a * dispCoeff (p - a))) = K := by
        rw [hK]
        exact Finset.sum_congr rfl fun a _ => by ring
      have hsum : Tendsto (fun r => S r / (K * (G r) * evenScale (F 1) G p r))
          atTop (𝓝 1) := by
        have hdiv := hsumlim.div_const K
        rw [hKval] at hdiv
        rw [div_self hKpos.ne'] at hdiv
        refine hdiv.congr' ?_
        filter_upwards [hGpos, hHpos] with r hG hH
        have hGne : G r ≠ 0 := hG.ne'
        have hHne : evenScale (F 1) G p r ≠ 0 := hH.ne'
        rw [Finset.sum_div]
        rw [Finset.sum_div (Finset.Icc 1 (p - 1))
          (fun a => ((2 * p).choose (2 * a) : ℝ) * F a r * F (p - a) r)
          (K * G r * evenScale (F 1) G p r)]
        apply Finset.sum_congr rfl
        intro a _
        field_simp
      -- the ODE driver, its regular variation and positivity
      set d : ℝ → ℝ := fun r => (α / G r) * S r with hd
      have hSmeas : Measurable S := by
        rw [hS]
        apply Finset.measurable_sum
        intro a ha
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have hb1 : 1 ≤ p - a := by
          have := (Finset.mem_Icc.mp ha).2
          omega
        exact (measurable_const.mul (hFmeas a ha1)).mul (hFmeas (p - a) hb1)
      have hdmeas : Measurable d := (measurable_const.div hGmeas).mul hSmeas
      have hbase : RegularlyVaryingAtTop (fun r => α * (K * evenScale (F 1) G p r))
          (α * ((p : ℝ) + 1)) := by
        have hHrv : RegularlyVaryingAtTop (evenScale (F 1) G p) (α * ((p : ℝ) + 1)) :=
          evenScale_regularlyVarying p hp hF1rv hF1pos hGrv hGpos
        have hc : RegularlyVaryingAtTop (fun _ : ℝ => α * K) 0 :=
          regularlyVaryingAtTop_const (by positivity)
        have := hc.mul hHrv
        simpa [mul_assoc] using this
      have hdeq : d =ᶠ[atTop]
          (fun r => (α * (K * evenScale (F 1) G p r)) *
            (1 + (S r / (K * (G r) * evenScale (F 1) G p r) - 1))) := by
        filter_upwards [hGpos, hHpos] with r hG hH
        have hGne : G r ≠ 0 := hG.ne'
        have hHne : evenScale (F 1) G p r ≠ 0 := hH.ne'
        rw [hd]
        field_simp
        ring
      have hstep : RegularlyVaryingAtTop
          (fun r => α * (K * evenScale (F 1) G p r) *
            (1 + (S r / (K * (G r) * evenScale (F 1) G p r) - 1))) (α * ((p : ℝ) + 1)) :=
        RegularlyVaryingAtTop.mul_one_add hbase (by simpa using hsum.sub_const 1)
      have hdRV : RegularlyVaryingAtTop d (α * ((p : ℝ) + 1)) := hstep.congr_ae hdeq.symm
      have hdpos : ∀ᶠ r in atTop, 0 < d r := by
        have hδ : ∀ᶠ r in atTop, (1:ℝ)/2 < S r / (K * (G r) * evenScale (F 1) G p r) :=
          hsum.eventually (eventually_gt_nhds (show (1:ℝ)/2 < 1 by norm_num))
        filter_upwards [hdeq, hδ, hHpos, hGpos] with r heq hδr hH hG
        rw [heq]
        have h1 : 0 < α * (K * evenScale (F 1) G p r) := mul_pos hα (mul_pos hKpos hH)
        have h2 : 0 < 1 + (S r / (K * (G r) * evenScale (F 1) G p r) - 1) := by linarith
        exact mul_pos h1 h2
      have hb : 0 < α * ((p : ℝ) + 1) := by positivity
      let DD : RVPosData d (α * ((p : ℝ) + 1)) := RVPosData.of hb hdmeas hdRV hdpos
      let r₁ := max r₀ DD.threshold
      have hr₁ : r₀ ≤ r₁ := le_max_left _ _
      have hr₁one : 1 ≤ r₁ := hr₀.trans hr₁
      have hr₁pos : 0 < r₁ := zero_lt_one.trans_le hr₁one
      have hr₁D : DD.threshold ≤ r₁ := le_max_right _ _
      have hAC₁ : ∀ R, r₁ ≤ R → AbsolutelyContinuousOnInterval (F p) r₁ R := by
        intro R hR
        exact (hAC p hp R (hr₁.trans hR)).mono (by
          intro x hx
          rw [uIcc_of_le hR] at hx
          rw [uIcc_of_le (hr₁.trans hR)]
          exact Icc_subset_Icc hr₁ le_rfl hx)
      have hODE₁ : ∀ᵐ r ∂(volume.restrict (Ici r₁)),
          HasDerivAt (F p) (f' p r) r := ae_tail_mono hr₁ (hODE p hp2)
      have hdriver := gaussian_driver_ratio_of_lower hα hp2 hF0 hB0
        hGpos hF1pos hGnorm hq (fun a ha ha1 => ih a ha ha1)
      have hwhole : Tendsto (fun r =>
          ((2 * α * F p r + stableDriver β α F B p r) / r) /
            ((2 * α * F p r + d r) / r)) atTop (𝓝 1) :=
        whole_rhs_ratio_of_driver_ratio
          (fun r => mul_nonneg (by positivity) (hFnonneg p r)) hdpos hdriver
      have hproduct := (hfullratio p hp2).mul hwhole
      rw [mul_one] at hproduct
      have hNfull : ∀ᶠ r in atTop,
          (2 * α * F p r + stableDriver β α F B p r) / r ≠ 0 :=
        ((hfullratio p hp2).eventually
          (eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0))).mono
            (fun r hr hzero => hr (by rw [hzero, div_zero]))
      have hqratio : Tendsto (fun r => f' p r /
          ((2 * α * F p r + d r) / r)) atTop (𝓝 1) := by
        refine hproduct.congr' ?_
        filter_upwards [hNfull] with r hNf
        have hNf' : 2 * α * F p r + stableDriver β α F B p r ≠ 0 := by
          intro hzero
          exact hNf (by simp [hzero])
        field_simp [hNf, hNf']
      have hmain := tendsto_div_of_whole_ratio_ae DD (f := F p) (f' := f' p)
        (a := 2 * α) (r₀ := r₁) (by linarith) (by
          have h2' : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp2
          nlinarith [hα])
        hr₁pos hr₁one hr₁D (fun r => hFnonneg p r) (hFmeas p hp) (hf'meas p)
        hAC₁ hODE₁ hqratio
      -- the ratio `rho` is eventually nonzero and tends to `1`
      have hne : ∀ᶠ r in atTop, S r / (K * (G r) * evenScale (F 1) G p r) ≠ 0 :=
        (hsum.eventually (eventually_gt_nhds (show (0:ℝ) < 1 by norm_num))).mono
          fun r hr => ne_of_gt hr
      -- identify the produced constant: `d/(b-a) = dispCoeff p * H_p * rho`
      have hident : (fun r => F p r / (d r / (α * ((p : ℝ) + 1) - 2 * α)) *
            (S r / (K * (G r) * evenScale (F 1) G p r))) =ᶠ[atTop]
          (fun r => F p r / (dispCoeff p * evenScale (F 1) G p r)) := by
        filter_upwards [hGpos, hHpos, hne] with r hG hH hρne0
        have hGne : G r ≠ 0 := hG.ne'
        have hHne : evenScale (F 1) G p r ≠ 0 := hH.ne'
        have hKne : K ≠ 0 := hKpos.ne'
        have hAne : dispCoeff p ≠ 0 := (dispCoeff_pos p).ne'
        have hp1ne : ((p : ℝ) - 1) ≠ 0 := by
          have h2' : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp2
          linarith
        have hKv : K = ((p : ℝ) - 1) * dispCoeff p := by
          rw [hK]
          exact (dispCoeff_recurrence p hp2).symm
        have hb_a : α * ((p : ℝ) + 1) - 2 * α = α * ((p : ℝ) - 1) := by ring
        set ρ : ℝ := S r / (K * (G r) * evenScale (F 1) G p r) with hρdef
        have hρne : ρ ≠ 0 := hρne0
        have hdval : d r / (α * ((p : ℝ) + 1) - 2 * α)
            = (dispCoeff p * evenScale (F 1) G p r) * ρ := by
          rw [hb_a, hd, hρdef, hKv]
          field_simp
        change F p r / (d r / (α * ((p : ℝ) + 1) - 2 * α)) * ρ
            = F p r / (dispCoeff p * evenScale (F 1) G p r)
        rw [hdval, div_mul_eq_mul_div]
        field_simp
      have hlim : Tendsto (fun r => F p r / (d r / (α * ((p : ℝ) + 1) - 2 * α)) *
          (S r / (K * (G r) * evenScale (F 1) G p r))) atTop (𝓝 (1 * 1)) :=
        hmain.mul hsum
      rw [mul_one] at hlim
      exact hlim.congr' hident



end
end PercLib.CriticalLRP.I514

#print axioms PercLib.CriticalLRP.I514.evenMoment_induction_of_full_ratio
