module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I514Conditional.WholeRatioAE

/-! # The stable I.5.14 induction from its genuine whole-ratio ODE -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Topology BigOperators

namespace PercLib.CriticalLRP.I514

open PercLib.CriticalLRP.Analysis
open PercLib.CriticalLRP.EvenMoment

noncomputable section

/-- **Stable all-`p` moment induction from a ratio-one full I.5.18 ODE.**
The derivative is an arbitrary measurable representative on a positive tail;
no global ratio involving totalized `deriv` is used. -/
theorem stableMoment_induction_of_ratio {α β : ℝ} (hα : 0 < α) (hα2 : α < 2)
    {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {B : ℕ → ℝ} {f' : ℕ → ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 1 ≤ r₀) (hF0 : F 0 = G) (hFnonneg : ∀ p r, 0 ≤ F p r)
    (hFmeas : ∀ p, Measurable (F p)) (hf'meas : ∀ p, Measurable (f' p))
    (hGrv : RegularlyVaryingAtTop G α) (hGpos : ∀ᶠ r in atTop, 0 < G r)
    (hGnorm : Tendsto (fun r => β * r ^ (-α) * G r) atTop (𝓝 α))
    (hB : ∀ c, 0 < B c)
    (hAC : ∀ p, ∀ R, r₀ ≤ R → AbsolutelyContinuousOnInterval (F p) r₀ R)
    (hODE : ∀ p, 1 ≤ p → ∀ᵐ r ∂(volume.restrict (Ici r₀)),
      HasDerivAt (F p) (f' p r) r)
    (hratio : ∀ p, 1 ≤ p → Tendsto (fun r => f' p r /
      ((2 * α * F p r + stableDriver β α F B p r) / r)) atTop (𝓝 1)) :
    ∀ p, Tendsto (fun r => F p r /
      stableScale (stableCoeff α B) G p r) atTop (𝓝 1) := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    cases p with
    | zero =>
        have hEq : (fun r => F 0 r / stableScale (stableCoeff α B) G 0 r)
            =ᶠ[atTop] fun _ => (1 : ℝ) := by
          filter_upwards [hGpos] with r hG
          rw [hF0]
          simp [stableScale, hG.ne']
        exact tendsto_const_nhds.congr' hEq.symm
    | succ p =>
        let n := p + 1
        have hn : 1 ≤ n := Nat.succ_pos p
        have hApos := stableCoeff_pos hα hα2 hB
        have hT : Tendsto (fun r => momentTriSum F B n r /
            (r ^ (2 * n) * G r ^ 2)) atTop
            (𝓝 (stableTriSum (stableCoeff α B) B n)) :=
          tendsto_momentTriSum_div hApos hGpos (fun a ha => ih a ha)
        have hRatio := tendsto_stableDriver_div hα hα2 hn hB hGpos hGnorm hT
        let D : ℝ → ℝ := stableDriver β α F B n
        let H : ℝ → ℝ := stableScale
          (fun _ => α * stableTriSum (stableCoeff α B) B n) G n
        have hK : 0 < stableTriSum (stableCoeff α B) B n :=
          stableTriSum_pos_of_lt hn (fun a _ => hApos a) hB
        have hC : 0 < α * stableTriSum (stableCoeff α B) B n := mul_pos hα hK
        have hHRV : RegularlyVaryingAtTop H (2 * (n : ℝ) + α) :=
          stableScale_regularlyVarying hC.ne' hGrv
        have hDRV : RegularlyVaryingAtTop D (2 * (n : ℝ) + α) :=
          RegularlyVaryingAtTop.of_tendsto_div_one hHRV hRatio
        have hHpos : ∀ᶠ r in atTop, 0 < H r := by
          filter_upwards [hGpos, eventually_gt_atTop (0 : ℝ)] with r hG hr
          exact stableScale_pos hC hr hG
        have hDpos : ∀ᶠ r in atTop, 0 < D r := by
          have hp := (show Tendsto (fun r => D r / H r) atTop (𝓝 1) from hRatio).eventually
            (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num))
          filter_upwards [hp, hHpos] with r hr hHr
          rcases div_pos_iff.mp hr with h | h
          · exact h.1
          · linarith
        have hDmeas : Measurable D :=
          (measurable_const.mul (measurable_rpow_const_real (-α))).mul
            (momentTriSum_measurable hFmeas)
        have hb : 0 < 2 * (n : ℝ) + α := by
          have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith
        let DD : RVPosData D (2 * (n : ℝ) + α) := RVPosData.of hb hDmeas hDRV hDpos
        let r₁ := max r₀ DD.threshold
        have hr₁ : r₀ ≤ r₁ := le_max_left _ _
        have hr₁one : 1 ≤ r₁ := hr₀.trans hr₁
        have hr₁pos : 0 < r₁ := zero_lt_one.trans_le hr₁one
        have hr₁D : DD.threshold ≤ r₁ := le_max_right _ _
        have hAC₁ : ∀ R, r₁ ≤ R → AbsolutelyContinuousOnInterval (F n) r₁ R := by
          intro R hR
          exact (hAC n R (hr₁.trans hR)).mono (by
            intro x hx
            rw [uIcc_of_le hR] at hx
            rw [uIcc_of_le (hr₁.trans hR)]
            exact Icc_subset_Icc hr₁ le_rfl hx)
        have hODE₁ : ∀ᵐ r ∂(volume.restrict (Ici r₁)),
            HasDerivAt (F n) (f' n r) r := ae_tail_mono hr₁ (hODE n hn)
        have hqratio : Tendsto (fun r => f' n r /
            ((2 * α * F n r + D r) / r)) atTop (𝓝 1) := hratio n hn
        have hmain : Tendsto (fun r => F n r /
            (D r / ((2 * (n : ℝ) + α) - 2 * α))) atTop (𝓝 1) := by
          apply tendsto_div_of_whole_ratio_ae DD
            (a := 2 * α) (r₀ := r₁) (by nlinarith)
            (by nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn])
            hr₁pos hr₁one hr₁D (fun r => hFnonneg n r) (hFmeas n) (hf'meas n)
            hAC₁ hODE₁
          exact hqratio
        have hlim := hmain.mul (show Tendsto (fun r => D r / H r) atTop (𝓝 1) from hRatio)
        rw [mul_one] at hlim
        refine hlim.congr' ?_
        filter_upwards [hDpos, hHpos, hGpos, eventually_gt_atTop (0 : ℝ)]
          with r hd hbase hG hr
        have hrec := stableCoeff_recurrence α B hn
        have hba : 2 * (n : ℝ) + α - 2 * α = 2 * (n : ℝ) - α := by ring
        rw [hba]
        dsimp [H]
        unfold stableScale
        rw [hrec]
        have hden : 2 * (n : ℝ) - α ≠ 0 := by
          have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith
        field_simp [hd.ne', hbase.ne', hG.ne', pow_ne_zero (2 * n) hr.ne', hden, hK.ne']
        ring

end
end PercLib.CriticalLRP.I514

#print axioms PercLib.CriticalLRP.I514.stableMoment_induction_of_ratio
