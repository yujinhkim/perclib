/-
# The driven ODE with an almost-everywhere derivative

Corner-safe replacement for the differentiability hypothesis of Lemma I.4.21.  The
paper's cut-off moments are *not* differentiable at attained radii (the closed/strict
ball corner, cf. production `Analysis/Cutoff/OffCorner/I41Counterexample`), so the
hypothesis actually available is: absolute continuity on compacts, and the
differential equation only almost everywhere (off a countable corner set).
Mathlib's `IntervalIntegrable.ae_hasDerivAt_integral` and
`AbsolutelyContinuousOnInterval.const_of_ae_hasDerivAt_zero` make the standard proof
go through unchanged.
-/
module
public import PercLib.CriticalLRP.Analysis.GyrationMoments.LaplaceAE.EvenMomentInduction
public import PercLib.CriticalLRP.Analysis.KaramataPrimitive
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Set
open scoped Topology

@[expose] public section

namespace PercLib.CriticalLRP.EvenMoment

open PercLib.CriticalLRP.Analysis
open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.Orchestration.M2

noncomputable section

/-- `x ↦ x ^ p` is Borel measurable for every real exponent. -/
theorem measurable_rpow_const_real (p : ℝ) : Measurable (fun x : ℝ => x ^ p) :=
  measurable_of_continuousOn_compl_singleton 0 fun x hx =>
    (Real.continuousAt_rpow_const x p (Or.inl hx)).continuousWithinAt

/-- **The driven ODE, corner-safe form.**

`f` is absolutely continuous on every `[r₀, R]` and satisfies `f' = (a f + h)/r`
almost everywhere; then `f ~ h/(b - a)` when `h` is regularly varying of index
`b > a > 0`.  No differentiability at any particular radius is assumed, and the
proof never differentiates `f` pointwise. -/
theorem driven_ode_ae {f h : ℝ → ℝ} {a b r₀ : ℝ}
    (ha : 0 < a) (hab : a < b) (hr₀ : 0 < r₀)
    (hac : ∀ R, r₀ ≤ R → AbsolutelyContinuousOnInterval f r₀ R)
    (hae : ∀ᵐ t ∂(volume.restrict (Ici r₀)), HasDerivAt f ((a * f t + h t) / t) t)
    (hmeas : Measurable h)
    (hbound : ∀ R, r₀ ≤ R → ∃ C, ∀ s, r₀ ≤ s → s ≤ R → |h s| ≤ C)
    (hh : RegularlyVaryingAtTop h b) (hpos : ∀ᶠ t in atTop, 0 < h t) :
    Tendsto (fun r => f r / (h r / (b - a))) atTop (𝓝 1) := by
  have hb : 0 < b := lt_trans ha hab
  have hba : 0 < b - a := sub_pos.mpr hab
  set c : ℝ := f r₀ * r₀ ^ (-a) with hcdef
  set A : ℝ → ℝ := fun r => ∫ s in r₀..r, h s * s ^ (-a - 1) with hAdef
  set G : ℝ → ℝ := fun r => r ^ a * (c + A r) with hGdef
  -- interval integrability of the integrand of `A`
  have hgint : ∀ R, r₀ ≤ R → IntervalIntegrable (fun s => h s * s ^ (-a - 1)) volume r₀ R := by
    intro R hR
    obtain ⟨C, hC⟩ := hbound R hR
    have hbase : IntervalIntegrable h volume r₀ R := by
      refine intervalIntegrable_of_bound (C := C) hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_uIcc] with s hs
      rw [uIcc_of_le hR] at hs
      rw [Real.norm_eq_abs]
      exact hC s hs.1 hs.2
    have hcont : ContinuousOn (fun s : ℝ => s ^ (-a - 1)) (uIcc r₀ R) := by
      refine ContinuousOn.rpow_const continuousOn_id ?_
      intro s hs
      rw [uIcc_of_le hR] at hs
      exact Or.inl (lt_of_lt_of_le hr₀ hs.1).ne'
    exact hbase.mul_continuousOn hcont
  -- the candidate is the unique solution: `f = G` on `[r₀, ∞)`
  have hfG : ∀ r, r₀ ≤ r → f r = G r := by
    intro R hR
    have hR0 : 0 < R := lt_of_lt_of_le hr₀ hR
    have hmem : ∀ t ∈ uIcc r₀ R, 0 < t := by
      intro t ht
      rw [uIcc_of_le hR] at ht
      exact lt_of_lt_of_le hr₀ ht.1
    have hAac : AbsolutelyContinuousOnInterval A r₀ R := by
      have := (hgint R hR).absolutelyContinuousOnInterval_intervalIntegral
        (c := r₀) (by rw [uIcc_of_le hR]; exact left_mem_Icc.mpr hR)
      simpa [hAdef] using this
    have hnegac : AbsolutelyContinuousOnInterval (fun t : ℝ => t ^ (-a)) r₀ R := by
      refine ContDiffOn.absolutelyContinuousOnInterval ?_
      exact contDiffOn_id.rpow_const_of_ne (fun x hx => (hmem x hx).ne')
    have hcAac : AbsolutelyContinuousOnInterval (fun t : ℝ => c + A t) r₀ R :=
      (contDiffOn_const.absolutelyContinuousOnInterval).add hAac
    have hfac : AbsolutelyContinuousOnInterval (fun t : ℝ => f t * t ^ (-a)) r₀ R :=
      (hac R hR).mul hnegac
    have hEac : AbsolutelyContinuousOnInterval
        (fun t => (c + A t) - f t * t ^ (-a)) r₀ R := hcAac.sub hfac
    -- the a.e. vanishing of the derivative of `E t = c + A t - f t * t^{-a}`
    have hderiv0 : ∀ᵐ t ∂(volume : Measure ℝ),
        t ∈ uIcc r₀ R → HasDerivAt (fun t => (c + A t) - f t * t ^ (-a)) 0 t := by
      have h1 : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ici r₀ → HasDerivAt f ((a * f t + h t) / t) t :=
        (ae_restrict_iff' measurableSet_Ici).1 hae
      have h2 : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIcc r₀ R →
          HasDerivAt A (h t * t ^ (-a - 1)) t := by
        have hb := (hgint R hR).ae_hasDerivAt_integral
        filter_upwards [hb] with t ht htu
        have hmem' : r₀ ∈ uIcc r₀ R := by
          rw [uIcc_of_le hR]; exact left_mem_Icc.mpr hR
        simpa [hAdef] using ht htu r₀ hmem'
      filter_upwards [h1, h2] with t hf' hA' ht
      have ht0 : 0 < t := hmem t ht
      have htne : t ≠ 0 := ht0.ne'
      have hf't := hf' (by rw [uIcc_of_le hR] at ht; exact ht.1)
      have hA't := hA' ht
      have h1' : HasDerivAt (fun s : ℝ => c + A s) (h t * t ^ (-a - 1)) t := hA't.const_add c
      have h2' : HasDerivAt (fun s : ℝ => f s * s ^ (-a))
          ((a * f t + h t) / t * t ^ (-a) + f t * (-a * t ^ (-a - 1))) t :=
        hf't.mul (Real.hasDerivAt_rpow_const (Or.inl htne))
      have h3 := h1'.sub h2'
      convert h3 using 1
      have e1 : t ^ (-a - 1) = t ^ (-a) / t := by
        rw [show -a - 1 = -a + (-1) by ring, Real.rpow_add ht0, Real.rpow_neg_one,
          div_eq_mul_inv]
      rw [e1]
      field_simp
      ring
    obtain ⟨C₀, hC₀⟩ := hEac.const_of_ae_hasDerivAt_zero hderiv0
    have hval : C₀ = 0 := by
      have h0 := hC₀ r₀ (by rw [uIcc_of_le hR]; exact left_mem_Icc.mpr hR)
      have hAr₀ : A r₀ = 0 := by simp [hAdef]
      have hz : (c + A r₀) - f r₀ * r₀ ^ (-a) = 0 := by
        rw [hAr₀, add_zero, hcdef]
        field_simp
        ring
      rw [hz] at h0
      exact h0.symm
    have hRval := hC₀ R (by rw [uIcc_of_le hR]; exact right_mem_Icc.mpr hR)
    rw [hval] at hRval
    have hRne : R ^ (-a) ≠ 0 := (Real.rpow_pos_of_pos hR0 _).ne'
    have hzero : G R - f R = 0 := by
      have hsub : f R * R ^ (-a) = c + A R := (sub_eq_zero.mp hRval).symm
      have hRR : R ^ a * R ^ (-a) = 1 := by
        rw [← Real.rpow_add hR0, add_neg_cancel, Real.rpow_zero]
      rw [hGdef]
      simp only
      rw [← hsub]
      calc R ^ a * (f R * R ^ (-a)) - f R = (R ^ a * R ^ (-a)) * f R - f R := by ring
        _ = 1 * f R - f R := by rw [hRR]
        _ = 0 := by ring
    linarith
  -- the asymptotic
  set g : ℝ → ℝ := fun s => h s * s ^ (-a) with hgdef
  have hgmeas : Measurable g :=
    hmeas.mul (measurable_rpow_const_real (-a))
  have hgrv : RegularlyVaryingAtTop g (b - a) := by
    have h1 : RegularlyVaryingAtTop (fun s : ℝ => s ^ (-a)) (-a) := regularlyVaryingAtTop_rpow (-a)
    have h2 := hh.mul h1
    have hidx : b + -a = b - a := by ring
    rw [hidx] at h2
    exact h2
  have hgpos : ∀ᶠ s in atTop, 0 < g s := by
    filter_upwards [hpos, eventually_gt_atTop (0:ℝ)] with s hs hs0
    exact mul_pos hs (Real.rpow_pos_of_pos hs0 _)
  have hgbound : ∀ R, r₀ ≤ R → ∃ C, ∀ s, r₀ ≤ s → s ≤ R → |g s| ≤ C := by
    intro R hR
    obtain ⟨C, hC⟩ := hbound R hR
    have hbdd : ∀ s, r₀ ≤ s → s ≤ R → |s ^ (-a)| ≤ max 1 (r₀ ^ (-a)) := by
      intro s hs _
      have hs0 : 0 < s := lt_of_lt_of_le hr₀ hs
      have hval : 0 < s ^ (-a) := Real.rpow_pos_of_pos hs0 _
      rw [abs_of_pos hval]
      rcases le_total (1:ℝ) s with h1 | h1
      · have hle : s ^ (-a) ≤ 1 := by
          calc s ^ (-a) ≤ (1:ℝ) ^ (-a) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) h1 (by linarith)
            _ = 1 := Real.one_rpow _
        exact le_trans hle (le_max_left _ _)
      · have hle : s ^ (-a) ≤ r₀ ^ (-a) :=
          Real.rpow_le_rpow_of_nonpos hr₀ hs (by linarith)
        exact le_trans hle (le_max_right _ _)
    refine ⟨max C 0 * max 1 (r₀ ^ (-a)), fun s hs hsR => ?_⟩
    have h1 : |h s| ≤ max C 0 := le_trans (hC s hs hsR) (le_max_left _ _)
    have h2 : |s ^ (-a)| ≤ max 1 (r₀ ^ (-a)) := hbdd s hs hsR
    calc |g s| = |h s| * |s ^ (-a)| := by rw [hgdef, abs_mul]
      _ ≤ max C 0 * max 1 (r₀ ^ (-a)) :=
          mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
  have hK : Tendsto (fun r => (∫ s in r₀..r, g s / s) / g r) atTop (𝓝 (1 / (b - a))) :=
    tendsto_karamataPrimitive_of_locallyBounded hba hr₀ hgmeas hgrv hgpos hgbound
  have hK' : Tendsto (fun r => A r / g r) atTop (𝓝 (1 / (b - a))) := by
    refine hK.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop r₀] with r hr hr0
    have hcongr : (∫ s in r₀..r, g s / s) = ∫ s in r₀..r, h s * s ^ (-a - 1) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hr0] at hs
      have hs0 : 0 < s := lt_of_lt_of_le hr₀ hs.1
      simp only [hgdef]
      rw [show -a - 1 = -a + (-1) by ring, Real.rpow_add hs0, Real.rpow_neg_one]
      field_simp
    rw [hcongr]
  -- `f = G` eventually, and `G r = r ^ a * (c + A r)`
  have hfg : (fun r => f r / (h r / (b - a))) =ᶠ[atTop]
      (fun r => (b - a) * (c * r ^ a / h r) + (b - a) * (A r / g r)) := by
    filter_upwards [eventually_ge_atTop r₀, eventually_gt_atTop (0:ℝ)] with r hr hr0
    rw [hfG r hr, hGdef]
    have hgr : g r = h r * r ^ (-a) := rfl
    rw [hgr, Real.rpow_neg hr0.le]
    field_simp
  -- the two pieces
  have hfirst : Tendsto (fun r => c * r ^ a / h r) atTop (𝓝 0) := by
    have hrv : RegularlyVaryingAtTop (fun r => h r * r ^ (-a)) (b - a) := hgrv
    have hpos' : ∀ᶠ r in atTop, 0 < h r * r ^ (-a) := hgpos
    have hD : RVPosData (fun r => h r * r ^ (-a)) (b - a) :=
      Classical.choice (RVPosData.nonempty hba hgmeas hgrv hpos')
    have hatTop : Tendsto (fun r => h r * r ^ (-a)) atTop atTop := hD.tendsto_atTop_self
    have hinv : Tendsto (fun r => (h r * r ^ (-a))⁻¹) atTop (𝓝 0) :=
      hatTop.inv_tendsto_atTop
    have : Tendsto (fun r => c * (h r * r ^ (-a))⁻¹) atTop (𝓝 (c * 0)) :=
      tendsto_const_nhds.mul hinv
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    rw [Real.rpow_neg hr.le]
    field_simp
  have hsecond : Tendsto (fun r => (b - a) * (A r / g r)) atTop (𝓝 ((b - a) * (1 / (b - a)))) :=
    tendsto_const_nhds.mul hK'
  have hlim : Tendsto (fun r => (b - a) * (c * r ^ a / h r) + (b - a) * (A r / g r))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun r => (b - a) * (c * r ^ a / h r)) atTop (𝓝 0) := by
      simpa using hfirst.const_mul (b - a)
    have h2 : Tendsto (fun r => (b - a) * (A r / g r)) atTop (𝓝 1) := by
      have := hsecond
      rwa [mul_div_cancel₀ _ hba.ne'] at this
    simpa using h1.add h2
  exact hlim.congr' hfg.symm

/-! ## The corner-safe (a.e.-derivative) moment induction -/

/-- Multiplying a regularly varying function by `1 + δ` with `δ → 0` preserves the
index: this is what lets the a.e. ODE's driver `(α/G) Σ C F_a F_{p-a}` inherit the
regular variation of the scale `H_p`. -/
theorem RegularlyVaryingAtTop.mul_one_add {g δ : ℝ → ℝ} {ρ : ℝ}
    (hg : RegularlyVaryingAtTop g ρ) (hδ : Tendsto δ atTop (𝓝 0)) :
    RegularlyVaryingAtTop (fun r => g r * (1 + δ r)) ρ := by
  have hδcomp : ∀ l : ℝ, 0 < l → Tendsto (fun x => δ (l * x)) atTop (𝓝 0) := by
    intro l hl
    exact hδ.comp ((tendsto_const_mul_atTop_of_pos (f := id) hl).mpr tendsto_id)
  constructor
  · filter_upwards [hg.1,
      hδ.eventually (eventually_gt_nhds (show (-1:ℝ) < 0 by norm_num)),
      hδ.eventually (eventually_lt_nhds (show (1:ℝ) > 0 by norm_num))] with r hgne h1 h2
    have hpos : 0 < 1 + δ r := by linarith
    exact mul_ne_zero hgne hpos.ne'
  · intro l hl
    have h1 := hg.2 l hl
    have hnum : Tendsto (fun x => 1 + δ (l * x)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hδcomp l hl)
    have hden : Tendsto (fun x => 1 + δ x) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hδ
    have h2 : Tendsto ((fun x => 1 + δ (l * x)) / (fun x => 1 + δ x)) atTop (𝓝 1) := by
      have hdiv := hnum.div hden (by norm_num : (1:ℝ) ≠ 0)
      simpa using hdiv
    have h3 : Tendsto (fun x => (g (l * x) / g x) * ((1 + δ (l * x)) / (1 + δ x)))
        atTop (𝓝 (l ^ ρ * 1)) := by
      have := h1.mul h2
      simpa [Pi.mul_apply, Pi.div_apply] using this
    rw [mul_one] at h3
    refine h3.congr' ?_
    filter_upwards [hg.1,
      hδ.eventually (eventually_gt_nhds (show (-1:ℝ) < 0 by norm_num))] with x hgx hx
    have hx0 : (1 + δ x) ≠ 0 := by linarith
    field_simp

/-- **The `α ≥ 2` moment induction with corner-safe hypotheses.**

This is the form in which Proposition I.5.14's `α ≥ 2` branch is actually reachable
from the source: the cut-off moments are not differentiable at attained radii, so the
differential equation is assumed only almost everywhere, together with absolute
continuity on compact intervals (exactly the conclusion of the corner analysis
`Analysis/Cutoff/OffCorner/I41Counterexample` / `ae_hasDerivAt_of_off_corner`).

`hdrv` is local boundedness of the ODE driver `(α/G) Σ_a C(2p,2a) F_a F_{p-a}`; in
the source it follows from monotonicity of the cut-off moments on compacts. -/
theorem evenMoment_laplace_induction_ae
    {α : ℝ} (hα : 0 < α)
    {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {r₀ : ℝ} (hr₀ : 1 ≤ r₀)
    (hGmeas : Measurable G) (hGrv : RegularlyVaryingAtTop G α)
    (hFmeas : ∀ p, 1 ≤ p → Measurable (F p))
    (hF1rv : RegularlyVaryingAtTop (F 1) (2 * α))
    (hGpos : ∀ᶠ r in atTop, 0 < G r) (hF1pos : ∀ᶠ r in atTop, 0 < F 1 r)
    (hAC : ∀ p, 1 ≤ p → ∀ R, r₀ ≤ R → AbsolutelyContinuousOnInterval (F p) r₀ R)
    (hODE : ∀ p, 2 ≤ p → ∀ᵐ r ∂(volume.restrict (Ici r₀)),
      HasDerivAt (F p) ((2 * α * F p r + (α / G r) *
        (∑ a ∈ Finset.Icc 1 (p - 1),
          ((2 * p).choose (2 * a) : ℝ) * F a r * F (p - a) r)) / r) r)
    (hdrv : ∀ p, 2 ≤ p → ∀ R, r₀ ≤ R → ∃ C, ∀ s, r₀ ≤ s → s ≤ R →
      |(α / G s) * (∑ a ∈ Finset.Icc 1 (p - 1),
        ((2 * p).choose (2 * a) : ℝ) * F a s * F (p - a) s)| ≤ C) :
    ∀ p, 1 ≤ p → Tendsto (fun r => F p r / (dispCoeff p * evenScale (F 1) G p r)) atTop (𝓝 1) := by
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
      -- the corner-safe driven ODE
      have hmain := driven_ode_ae (f := F p) (h := d) (a := 2 * α)
        (b := α * ((p : ℝ) + 1)) (r₀ := r₀)
        (by linarith) (by
          have h2' : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp2
          nlinarith [hα])
        (lt_of_lt_of_le one_pos hr₀) (hAC p hp) (hODE p hp2) hdmeas (hdrv p hp2) hdRV hdpos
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

/-- **The `α ≥ 2` branch of Proposition I.5.14 in corner-safe source form.**

The hypotheses are exactly what the source supplies: each real displacement moment
is absolutely continuous on compact radius intervals, and the differential
equation (I.5.22) holds only almost everywhere (the attained radius set is countable
and null; production `Analysis/Cutoff/OffCorner/I41Counterexample` shows that the
two-sided derivative genuinely fails there).  `hdrv` is local boundedness of the
ODE driver, which in the source follows from monotonicity of the cut-off moments.

Contrast with `source_evenMoment_laplace_induction`, which assumes
differentiability at *every* positive radius: that stronger interface is not what
the source provides, and it is not claimed to be derivable from (R1)+(R2). -/
theorem source_evenMoment_laplace_induction_ae
    (M : SourceModelData) (u : Fin M.d → ℝ) (hα : 0 < M.α) {r₀ : ℝ} (hr₀ : 1 ≤ r₀)
    (hGrv : RegularlyVaryingAtTop (fun r : ℝ => (M.cutMoment 1 r).toReal) M.α)
    (hF1rv : RegularlyVaryingAtTop
      (fun r : ℝ => (displacementMoment M 1 r u).toReal) (2 * M.α))
    (hGpos : ∀ᶠ r in atTop, 0 < (M.cutMoment 1 r).toReal)
    (hF1pos : ∀ᶠ r in atTop, 0 < (displacementMoment M 1 r u).toReal)
    (hAC : ∀ p, 1 ≤ p → ∀ R, r₀ ≤ R →
      AbsolutelyContinuousOnInterval (fun s => (displacementMoment M p s u).toReal) r₀ R)
    (hODE : ∀ p, 2 ≤ p → ∀ᵐ r ∂(volume.restrict (Ici r₀)),
      HasDerivAt (fun s => (displacementMoment M p s u).toReal)
        ((2 * M.α * (displacementMoment M p r u).toReal +
            (M.α / (M.cutMoment 1 r).toReal) *
            (∑ a ∈ Finset.Icc 1 (p - 1), ((2 * p).choose (2 * a) : ℝ) *
              (displacementMoment M a r u).toReal *
              (displacementMoment M (p - a) r u).toReal)) / r) r)
    (hdrv : ∀ p, 2 ≤ p → ∀ R, r₀ ≤ R → ∃ C, ∀ s, r₀ ≤ s → s ≤ R →
      |(M.α / (M.cutMoment 1 s).toReal) * (∑ a ∈ Finset.Icc 1 (p - 1),
        ((2 * p).choose (2 * a) : ℝ) * (displacementMoment M a s u).toReal *
          (displacementMoment M (p - a) s u).toReal)| ≤ C) :
    ∀ p, 1 ≤ p → Tendsto (fun r => (displacementMoment M p r u).toReal /
      (dispCoeff p * evenScale (fun s => (displacementMoment M 1 s u).toReal)
        (fun s => (M.cutMoment 1 s).toReal) p r)) atTop (𝓝 1) := by
  have hmono : ∀ p, Monotone (fun r : ℝ => displacementMoment M p r u) :=
    fun p a b hab => M2.displacementMoment_mono M p u hab
  have hFmeas : ∀ p, 1 ≤ p → Measurable (fun r : ℝ => (displacementMoment M p r u).toReal) :=
    fun p _ => ENNReal.measurable_toReal.comp (hmono p).measurable
  have hGmeas : Measurable (fun r : ℝ => (M.cutMoment 1 r).toReal) :=
    ENNReal.measurable_toReal.comp (M.cutMoment_monotone 1).measurable
  exact evenMoment_laplace_induction_ae (α := M.α)
    (F := fun p r => (displacementMoment M p r u).toReal)
    (G := fun r => (M.cutMoment 1 r).toReal) hα hr₀ hGmeas hGrv hFmeas hF1rv hGpos hF1pos
    hAC hODE hdrv

end

end PercLib.CriticalLRP.EvenMoment

#print axioms PercLib.CriticalLRP.EvenMoment.driven_ode_ae
#print axioms PercLib.CriticalLRP.EvenMoment.RegularlyVaryingAtTop.mul_one_add
#print axioms PercLib.CriticalLRP.EvenMoment.evenMoment_laplace_induction_ae
#print axioms PercLib.CriticalLRP.EvenMoment.source_evenMoment_laplace_induction_ae
