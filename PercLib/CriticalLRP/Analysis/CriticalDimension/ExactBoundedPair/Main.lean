/-
Integrated from `.ultramath/smx9fpg1a/m2/ExactBoundedPair/Main.lean` after
independent strict coordinator compilation of the full dependency chain at
base 02feb43807cc159ad3ae2fb37bae8b8dfab7a480.
-/
/-
The exact bounded pair for Theorem I.1.15 of T. Hutchcroft,
*Critical long-range percolation I: High effective dimension*,
arXiv:2508.18807v1.

Starting with an order isomorphism `G` asymptotic to the original scale, this
file proves the forward and inverse factors' positivity, global boundedness,
measurability, slow variation, exact scale identities and literal mutual
inversion. The inverse comparison is derived from the exact right-inverse law;
no boundedness or slow-variation conclusion for the inverse factor is assumed.
The early inverse factor is `G 1`, as forced by `B n = n / (G⁻¹ n) ^ (2α)`.
-/
module

public import PercLib.CriticalLRP.Analysis.CriticalDimension.ExactBoundedPair.Defs
public import PercLib.CriticalLRP.Analysis.GeneralInverse
public import PercLib.CriticalLRP.Analysis.MomentRegularVariation
public import PercLib.CriticalLRP.Analysis.RVInversePotter

/-! Exact boundedness, regular variation and inversion for the normalized pair. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Topology

namespace PercLib.CriticalLRP.CriticalDimension

open PercLib.CriticalLRP Orchestration Analysis

set_option autoImplicit false

/-! ### Elementary properties of an order isomorphism fixing zero -/

theorem orderIso_pos_of_map_zero {G : ℝ ≃o ℝ} (hG0 : G 0 = 0)
    {r : ℝ} (hr : 0 < r) : 0 < G r := by
  have h := G.strictMono hr
  rwa [hG0] at h

theorem orderIso_symm_map_zero {G : ℝ ≃o ℝ} (hG0 : G 0 = 0) :
    G.symm 0 = 0 :=
  G.symm_apply_eq.mpr hG0.symm

theorem orderIso_symm_pos_of_map_zero {G : ℝ ≃o ℝ} (hG0 : G 0 = 0)
    {n : ℝ} (hn : 0 < n) : 0 < G.symm n :=
  orderIso_pos_of_map_zero (G := G.symm) (orderIso_symm_map_zero hG0) hn

/-! ### The forward factor -/

theorem exactForwardFactor_of_pos (G : ℝ ≃o ℝ) (α : ℝ) {r : ℝ}
    (hr : 0 < r) : exactForwardFactor G α r = G r / r ^ (2 * α) := by
  simp [exactForwardFactor, hr]

theorem exactForwardFactor_of_nonpos (G : ℝ ≃o ℝ) (α : ℝ) {r : ℝ}
    (hr : r ≤ 0) : exactForwardFactor G α r = 1 := by
  simp [exactForwardFactor, not_lt.mpr hr]

theorem exactForwardFactor_pos (G : ℝ ≃o ℝ) (α : ℝ) (hG0 : G 0 = 0)
    (r : ℝ) : 0 < exactForwardFactor G α r := by
  rcases le_or_gt r 0 with hr | hr
  · rw [exactForwardFactor_of_nonpos G α hr]
    exact zero_lt_one
  · rw [exactForwardFactor_of_pos G α hr]
    exact div_pos (orderIso_pos_of_map_zero hG0 hr)
      (Real.rpow_pos_of_pos hr (2 * α))

theorem measurable_exactForwardFactor (G : ℝ ≃o ℝ) (α : ℝ) :
    Measurable (exactForwardFactor G α) := by
  apply Measurable.ite measurableSet_Ioi
  · exact G.continuous.measurable.div (by fun_prop)
  · exact measurable_const

theorem scaleMap_exactForwardFactor (G : ℝ ≃o ℝ) (α : ℝ) {r : ℝ}
    (hr : 0 < r) : scaleMap α (exactForwardFactor G α) r = G r := by
  rw [scaleMap, exactForwardFactor_of_pos G α hr]
  exact div_mul_cancel₀ (G r) (Real.rpow_pos_of_pos hr (2 * α)).ne'

theorem exactForwardFactor_apply_of_pos_le_one (G : ℝ ≃o ℝ) {α : ℝ}
    (hGearly : ∀ r : ℝ, 0 < r → r ≤ 1 → G r = G 1 * r ^ (2 * α))
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    exactForwardFactor G α r = G 1 := by
  rw [exactForwardFactor_of_pos G α hr, hGearly r hr hr1]
  exact mul_div_cancel_right₀ (G 1) (Real.rpow_pos_of_pos hr (2 * α)).ne'

/-- The forward factor is asymptotic to the original slowly varying factor. -/
theorem tendsto_exactForwardFactor_div (G : ℝ ≃o ℝ) {A : ℝ → ℝ} {α : ℝ}
    (hApos : ∀ r, 0 < A r)
    (hGf : Tendsto (fun r => G r / scaleMap α A r) atTop (𝓝 1)) :
    Tendsto (fun r => exactForwardFactor G α r / A r) atTop (𝓝 1) := by
  apply hGf.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [exactForwardFactor_of_pos G α hr, scaleMap]
  field_simp [(hApos r).ne', (Real.rpow_pos_of_pos hr (2 * α)).ne']

theorem slowlyVarying_exactForwardFactor (G : ℝ ≃o ℝ) {A : ℝ → ℝ} {α : ℝ}
    (hApos : ∀ r, 0 < A r) (hAslow : SlowlyVaryingAtTop A)
    (hGf : Tendsto (fun r => G r / scaleMap α A r) atTop (𝓝 1)) :
    SlowlyVaryingAtTop (exactForwardFactor G α) :=
  hAslow.of_tendsto_div (tendsto_exactForwardFactor_div G hApos hGf)

theorem measurable_scaleMap_exactForwardFactor (G : ℝ ≃o ℝ) (α : ℝ) :
    Measurable (scaleMap α (exactForwardFactor G α)) :=
  (measurable_exactForwardFactor G α).mul (by fun_prop)

/-- The new scale itself has the required positive regular-variation index. -/
theorem regularlyVarying_scaleMap_exactForwardFactor (G : ℝ ≃o ℝ)
    {A : ℝ → ℝ} {α : ℝ} (hApos : ∀ r, 0 < A r)
    (hAslow : SlowlyVaryingAtTop A)
    (hGf : Tendsto (fun r => G r / scaleMap α A r) atTop (𝓝 1)) :
    RegularlyVaryingAtTop (scaleMap α (exactForwardFactor G α)) (2 * α) := by
  have h := (slowlyVarying_exactForwardFactor G hApos hAslow hGf).mul
    (regularlyVaryingAtTop_rpow (2 * α))
  change RegularlyVaryingAtTop
    (fun r => exactForwardFactor G α r * r ^ (2 * α)) (2 * α)
  simpa only [zero_add] using h

/-- The ratio-one replacement conclusion for the actual scales. -/
theorem tendsto_scaleMap_exactForwardFactor_div (G : ℝ ≃o ℝ)
    {A : ℝ → ℝ} {α : ℝ} (hApos : ∀ r, 0 < A r)
    (hGf : Tendsto (fun r => G r / scaleMap α A r) atTop (𝓝 1)) :
    Tendsto (fun r => scaleMap α (exactForwardFactor G α) r / scaleMap α A r)
      atTop (𝓝 1) := by
  apply (tendsto_exactForwardFactor_div G hApos hGf).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [scaleMap, scaleMap, exactForwardFactor_of_pos G α hr]
  field_simp [(hApos r).ne', (Real.rpow_pos_of_pos hr (2 * α)).ne']

/-- An eventual absolute bound inherited from the original bounded factor. -/
theorem eventually_bounded_exactForwardFactor (G : ℝ ≃o ℝ) {A : ℝ → ℝ}
    {α : ℝ} (hApos : ∀ r, 0 < A r) (hAbdd : BoundedFun A)
    (hG0 : G 0 = 0)
    (hGf : Tendsto (fun r => G r / scaleMap α A r) atTop (𝓝 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in atTop, |exactForwardFactor G α r| ≤ C := by
  obtain ⟨C, hC, hAbound⟩ := hAbdd
  refine ⟨2 * C, by positivity, ?_⟩
  have hlim := tendsto_exactForwardFactor_div G hApos hGf
  have hrat : ∀ᶠ r in atTop, exactForwardFactor G α r / A r < 2 :=
    hlim.eventually (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2))
  filter_upwards [hrat] with r hr
  have hlt : exactForwardFactor G α r < 2 * A r :=
    (div_lt_iff₀ (hApos r)).mp hr
  have hAC : A r ≤ C := (le_abs_self (A r)).trans (hAbound r)
  rw [abs_of_pos (exactForwardFactor_pos G α hG0 r)]
  linarith

/-- Global boundedness follows by splitting the early power ray, the monotone
transition interval and the asymptotic tail. -/
theorem bounded_exactForwardFactor (G : ℝ ≃o ℝ) {A : ℝ → ℝ} {α : ℝ}
    (hα : 0 < α) (hApos : ∀ r, 0 < A r) (hAbdd : BoundedFun A)
    (hG0 : G 0 = 0)
    (hGearly : ∀ r : ℝ, 0 < r → r ≤ 1 → G r = G 1 * r ^ (2 * α))
    (hGf : Tendsto (fun r => G r / scaleMap α A r) atTop (𝓝 1)) :
    BoundedFun (exactForwardFactor G α) := by
  obtain ⟨C, hC, hev⟩ := eventually_bounded_exactForwardFactor G hApos hAbdd hG0 hGf
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 hev
  let R := max 1 R₀
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < R := zero_lt_one.trans_le hR1
  have hGR : 0 < G R := orderIso_pos_of_map_zero hG0 hRpos
  have hG1 : 0 < G 1 := orderIso_pos_of_map_zero hG0 zero_lt_one
  refine ⟨C + G R + G 1 + 1, by positivity, fun r => ?_⟩
  rcases le_or_gt r 0 with hr | hr
  · rw [exactForwardFactor_of_nonpos G α hr, abs_one]
    linarith
  · by_cases hr1 : r ≤ 1
    · rw [exactForwardFactor_apply_of_pos_le_one G hGearly hr hr1,
        abs_of_pos hG1]
      linarith
    · have hr1' : 1 < r := lt_of_not_ge hr1
      by_cases hrR : r ≤ R
      · have hden : 1 ≤ r ^ (2 * α) :=
          Real.one_le_rpow hr1'.le (mul_pos (by norm_num) hα).le
        have hdiv : exactForwardFactor G α r ≤ G R := by
          rw [exactForwardFactor_of_pos G α hr]
          calc
            G r / r ^ (2 * α) ≤ G r :=
              div_le_self (orderIso_pos_of_map_zero hG0 hr).le hden
            _ ≤ G R := G.monotone hrR
        rw [abs_of_pos (exactForwardFactor_pos G α hG0 r)]
        linarith
      · have hrR' : R₀ ≤ r :=
          (le_max_right 1 R₀).trans (lt_of_not_ge hrR).le
        have htail := hR₀ r hrR'
        have hnonneg : 0 ≤ |exactForwardFactor G α r| := abs_nonneg _
        linarith

/-! ### The inverse factor and exact inversion -/

theorem exactInverseFactor_of_pos (G : ℝ ≃o ℝ) (α : ℝ) {n : ℝ}
    (hn : 0 < n) : exactInverseFactor G α n = n / (G.symm n) ^ (2 * α) := by
  simp [exactInverseFactor, hn]

theorem exactInverseFactor_of_nonpos (G : ℝ ≃o ℝ) (α : ℝ) {n : ℝ}
    (hn : n ≤ 0) : exactInverseFactor G α n = 1 := by
  simp [exactInverseFactor, not_lt.mpr hn]

theorem exactInverseFactor_pos (G : ℝ ≃o ℝ) (α : ℝ) (hG0 : G 0 = 0)
    (n : ℝ) : 0 < exactInverseFactor G α n := by
  rcases le_or_gt n 0 with hn | hn
  · rw [exactInverseFactor_of_nonpos G α hn]
    exact zero_lt_one
  · rw [exactInverseFactor_of_pos G α hn]
    exact div_pos hn (Real.rpow_pos_of_pos
      (orderIso_symm_pos_of_map_zero hG0 hn) (2 * α))

/-- On positive levels the inverse factor is exactly the forward factor
computed at the inverse scale. -/
theorem exactInverseFactor_eq_forward_comp (G : ℝ ≃o ℝ) (α : ℝ)
    (hG0 : G 0 = 0) {n : ℝ} (hn : 0 < n) :
    exactInverseFactor G α n = exactForwardFactor G α (G.symm n) := by
  rw [exactInverseFactor_of_pos G α hn,
    exactForwardFactor_of_pos G α (orderIso_symm_pos_of_map_zero hG0 hn),
    G.apply_symm_apply]

theorem measurable_exactInverseFactor (G : ℝ ≃o ℝ) (α : ℝ) :
    Measurable (exactInverseFactor G α) := by
  apply Measurable.ite measurableSet_Ioi
  · exact measurable_id.div (G.symm.continuous.measurable.pow measurable_const)
  · exact measurable_const

/-- The exact normalization identity for the inverse scale. -/
theorem invScaleMap_exactInverseFactor (G : ℝ ≃o ℝ) {α : ℝ}
    (hα : 0 < α) (hG0 : G 0 = 0) {n : ℝ} (hn : 0 < n) :
    invScaleMap α (exactInverseFactor G α) n = G.symm n := by
  have hH : 0 < G.symm n := orderIso_symm_pos_of_map_zero hG0 hn
  have hρ : 0 < 2 * α := mul_pos (by norm_num) hα
  rw [invScaleMap, exactInverseFactor_of_pos G α hn]
  have hexp : -1 / (2 * α) = -1 / (2 * α) := rfl
  rw [Real.div_rpow hn.le (Real.rpow_nonneg hH.le (2 * α)),
    ← Real.rpow_mul hH.le]
  have hpow : (2 * α) * (-1 / (2 * α)) = -1 := by
    field_simp
  rw [hpow]
  have hnprod : n ^ (-1 / (2 * α)) * n ^ (1 / (2 * α)) = 1 := by
    rw [← Real.rpow_add hn, show -1 / (2 * α) + 1 / (2 * α) = 0 by ring,
      Real.rpow_zero]
  rw [Real.rpow_neg_one, div_eq_mul_inv, inv_inv]
  calc
    n ^ (-1 / (2 * α)) * G.symm n * n ^ (1 / (2 * α)) =
        G.symm n * (n ^ (-1 / (2 * α)) * n ^ (1 / (2 * α))) := by ring
    _ = G.symm n := by rw [hnprod, mul_one]

theorem mutuallyInverse_exactFactors (G : ℝ ≃o ℝ) {α : ℝ}
    (hα : 0 < α) (hG0 : G 0 = 0) :
    MutuallyInverse α (exactForwardFactor G α) (exactInverseFactor G α) := by
  constructor
  · intro r hr
    rw [scaleMap_exactForwardFactor G α hr,
      invScaleMap_exactInverseFactor G hα hG0 (orderIso_pos_of_map_zero hG0 hr),
      G.symm_apply_apply]
  · intro n hn
    rw [invScaleMap_exactInverseFactor G hα hG0 hn,
      scaleMap_exactForwardFactor G α (orderIso_symm_pos_of_map_zero hG0 hn),
      G.apply_symm_apply]

/-- The early inverse factor is forced to be `G 1`, not its reciprocal. -/
theorem exactInverseFactor_apply_of_pos_le_map_one (G : ℝ ≃o ℝ) {α : ℝ}
    (hG0 : G 0 = 0)
    (hGearly : ∀ r : ℝ, 0 < r → r ≤ 1 → G r = G 1 * r ^ (2 * α))
    {n : ℝ} (hn : 0 < n) (hnG : n ≤ G 1) :
    exactInverseFactor G α n = G 1 := by
  have hHpos : 0 < G.symm n := orderIso_symm_pos_of_map_zero hG0 hn
  have hHle : G.symm n ≤ 1 := by
    have h := G.symm.monotone hnG
    simpa using h
  have hlevel : G 1 * (G.symm n) ^ (2 * α) = n := by
    rw [← hGearly (G.symm n) hHpos hHle, G.apply_symm_apply]
  rw [exactInverseFactor_of_pos G α hn]
  calc
    n / (G.symm n) ^ (2 * α) =
        (G 1 * (G.symm n) ^ (2 * α)) / (G.symm n) ^ (2 * α) := by rw [hlevel]
    _ = G 1 :=
      mul_div_cancel_right₀ (G 1) (Real.rpow_pos_of_pos hHpos (2 * α)).ne'

theorem bounded_exactInverseFactor (G : ℝ ≃o ℝ) {A : ℝ → ℝ} {α : ℝ}
    (hα : 0 < α) (hApos : ∀ r, 0 < A r) (hAbdd : BoundedFun A)
    (hG0 : G 0 = 0)
    (hGearly : ∀ r : ℝ, 0 < r → r ≤ 1 → G r = G 1 * r ^ (2 * α))
    (hGf : Tendsto (fun r => G r / scaleMap α A r) atTop (𝓝 1)) :
    BoundedFun (exactInverseFactor G α) := by
  obtain ⟨C, hC, hbound⟩ := bounded_exactForwardFactor G hα hApos hAbdd hG0 hGearly hGf
  refine ⟨C + 1, by positivity, fun n => ?_⟩
  rcases le_or_gt n 0 with hn | hn
  · rw [exactInverseFactor_of_nonpos G α hn, abs_one]
    linarith
  · rw [exactInverseFactor_eq_forward_comp G α hG0 hn]
    have h := hbound (G.symm n)
    have hnonneg : 0 ≤ |exactForwardFactor G α (G.symm n)| := abs_nonneg _
    linarith

/-! ### Inverse regular variation from the exact right inverse -/

/-- A divergent exact right inverse is asymptotic to the infimum generalized
inverse. This is the Potter level comparison, not an extra asymptotic input. -/
theorem tendsto_genInv_div_of_exactRightInverse {f : ℝ → ℝ} {ρ : ℝ}
    (D : RVPosData f ρ) {g : ℝ → ℝ} (hg : Tendsto g atTop atTop)
    (hfg : ∀ᶠ y in atTop, f (g y) = y) :
    Tendsto (fun y => D.genInv y / g y) atTop (𝓝 1) := by
  have hu : ∀ᶠ y in atTop, D.threshold ≤ D.genInv y :=
    Eventually.of_forall fun y => D.le_genInv y
  have hv : ∀ᶠ y in atTop, D.threshold ≤ g y :=
    hg.eventually (eventually_ge_atTop D.threshold)
  have hw : ∀ᶠ y : ℝ in atTop, 0 < y⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact inv_pos.mpr hy
  have hfu : Tendsto (fun y : ℝ => y⁻¹ * f (D.genInv y)) atTop (𝓝 1) := by
    simpa only [div_eq_mul_inv, mul_comm] using D.tendsto_comp_genInv
  have hfv : Tendsto (fun y : ℝ => y⁻¹ * f (g y)) atTop (𝓝 1) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hfg, eventually_gt_atTop (0 : ℝ)] with y hy hy0
    rw [hy, inv_mul_cancel₀ hy0.ne']
  have hmain := tendsto_div_of_regularlyVarying
    (f := f) (ρ := ρ) (c₁ := 1) (c₂ := 1) (X := D.threshold)
    (g := fun y : ℝ => y⁻¹) (u := D.genInv) (v := g)
    D.pos_index D.one_le_threshold D.measurable_f D.rv D.pos_above hw
    D.tendsto_genInv_atTop hg hu hv hfu hfv one_pos one_pos
  simpa using hmain

/-- The inverse normalization is slowly varying. The proof compares it with
`n / (D.genInv n) ^ (2α)`, using the exact right-inverse comparison above. -/
theorem slowlyVarying_exactInverseFactor (G : ℝ ≃o ℝ) {A : ℝ → ℝ} {α : ℝ}
    (hα : 0 < α) (hApos : ∀ r, 0 < A r) (hAslow : SlowlyVaryingAtTop A)
    (hG0 : G 0 = 0)
    (hGf : Tendsto (fun r => G r / scaleMap α A r) atTop (𝓝 1)) :
    SlowlyVaryingAtTop (exactInverseFactor G α) := by
  have hρ : 0 < 2 * α := mul_pos (by norm_num) hα
  have hmeasScale : Measurable (scaleMap α (exactForwardFactor G α)) :=
    measurable_scaleMap_exactForwardFactor G α
  have hrvScale : RegularlyVaryingAtTop
      (scaleMap α (exactForwardFactor G α)) (2 * α) :=
    regularlyVarying_scaleMap_exactForwardFactor G hApos hAslow hGf
  have hposScale : ∀ᶠ r in atTop, 0 < scaleMap α (exactForwardFactor G α) r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [scaleMap_exactForwardFactor G α hr]
    exact orderIso_pos_of_map_zero hG0 hr
  let D : RVPosData (scaleMap α (exactForwardFactor G α)) (2 * α) :=
    RVPosData.of hρ hmeasScale hrvScale hposScale
  have hright : ∀ᶠ n in atTop,
      scaleMap α (exactForwardFactor G α) (G.symm n) = n := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
    rw [scaleMap_exactForwardFactor G α (orderIso_symm_pos_of_map_zero hG0 hn),
      G.apply_symm_apply]
  have hcompare : Tendsto (fun n => D.genInv n / G.symm n) atTop (𝓝 1) :=
    tendsto_genInv_div_of_exactRightInverse D G.symm.tendsto_atTop hright
  have hnum : RegularlyVaryingAtTop (fun n : ℝ => n) 1 := by
    simpa only [Real.rpow_one] using regularlyVaryingAtTop_rpow (1 : ℝ)
  have hden : RegularlyVaryingAtTop (fun n => (D.genInv n) ^ (2 * α))
      ((1 / (2 * α)) * (2 * α)) :=
    D.regularlyVaryingAtTop_genInv.rpow
      (Eventually.of_forall fun n => D.genInv_pos n)
  rw [one_div_mul_cancel hρ.ne'] at hden
  have hprod := hnum.mul hden.inv
  rw [show (1 : ℝ) + -1 = 0 by ring] at hprod
  have hL : SlowlyVaryingAtTop (fun n => n / (D.genInv n) ^ (2 * α)) := by
    apply hprod.congr'
    filter_upwards with n
    simp only [div_eq_mul_inv]
  have hrpow : Tendsto (fun n => (D.genInv n / G.symm n) ^ (2 * α))
      atTop (𝓝 1) := by
    have hcont : ContinuousAt (fun t : ℝ => t ^ (2 * α)) 1 :=
      Real.continuousAt_rpow_const 1 (2 * α) (Or.inl one_ne_zero)
    change Tendsto ((fun t : ℝ => t ^ (2 * α)) ∘
      (fun n => D.genInv n / G.symm n)) atTop (𝓝 1)
    simpa only [Real.one_rpow] using hcont.tendsto.comp hcompare
  apply hL.of_tendsto_div
  apply hrpow.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
  have hH : 0 < G.symm n := orderIso_symm_pos_of_map_zero hG0 hn
  have hD : 0 < D.genInv n := D.genInv_pos n
  rw [exactInverseFactor_of_pos G α hn, Real.div_rpow hD.le hH.le]
  have hHp : (G.symm n) ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos hH _).ne'
  have hDp : (D.genInv n) ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos hD _).ne'
  field_simp

/-- The exact inverse scale diverges, as needed by the I.3 tail transport. -/
theorem tendsto_invScaleMap_exactInverseFactor (G : ℝ ≃o ℝ) {α : ℝ}
    (hα : 0 < α) (hG0 : G 0 = 0) :
    Tendsto (invScaleMap α (exactInverseFactor G α)) atTop atTop := by
  apply G.symm.tendsto_atTop.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
  exact (invScaleMap_exactInverseFactor G hα hG0 hn).symm

/-- **Exact bounded pair.** All analytic clauses are proved from the order
isomorphism, the early power law, the original bounded slowly varying factor,
and the scale ratio-one law. -/
theorem exact_bounded_pair_package (G : ℝ ≃o ℝ) {A : ℝ → ℝ} {α : ℝ}
    (hα : 0 < α) (hApos : ∀ r, 0 < A r) (hAbdd : BoundedFun A)
    (hAslow : SlowlyVaryingAtTop A) (hG0 : G 0 = 0)
    (hGearly : ∀ r : ℝ, 0 < r → r ≤ 1 → G r = G 1 * r ^ (2 * α))
    (hGf : Tendsto (fun r => G r / scaleMap α A r) atTop (𝓝 1)) :
    (∀ r, 0 < exactForwardFactor G α r) ∧
    BoundedFun (exactForwardFactor G α) ∧
    Measurable (exactForwardFactor G α) ∧
    SlowlyVaryingAtTop (exactForwardFactor G α) ∧
    (∀ n, 0 < exactInverseFactor G α n) ∧
    BoundedFun (exactInverseFactor G α) ∧
    Measurable (exactInverseFactor G α) ∧
    SlowlyVaryingAtTop (exactInverseFactor G α) ∧
    (∀ r : ℝ, 0 < r → scaleMap α (exactForwardFactor G α) r = G r) ∧
    (∀ n : ℝ, 0 < n →
      invScaleMap α (exactInverseFactor G α) n = G.symm n) ∧
    MutuallyInverse α (exactForwardFactor G α) (exactInverseFactor G α) ∧
    Tendsto (fun r => scaleMap α (exactForwardFactor G α) r / scaleMap α A r)
      atTop (𝓝 1) ∧
    Tendsto (invScaleMap α (exactInverseFactor G α)) atTop atTop := by
  exact ⟨exactForwardFactor_pos G α hG0,
    bounded_exactForwardFactor G hα hApos hAbdd hG0 hGearly hGf,
    measurable_exactForwardFactor G α,
    slowlyVarying_exactForwardFactor G hApos hAslow hGf,
    exactInverseFactor_pos G α hG0,
    bounded_exactInverseFactor G hα hApos hAbdd hG0 hGearly hGf,
    measurable_exactInverseFactor G α,
    slowlyVarying_exactInverseFactor G hα hApos hAslow hG0 hGf,
    fun _ hr => scaleMap_exactForwardFactor G α hr,
    fun _ hn => invScaleMap_exactInverseFactor G hα hG0 hn,
    mutuallyInverse_exactFactors G hα hG0,
    tendsto_scaleMap_exactForwardFactor_div G hApos hGf,
    tendsto_invScaleMap_exactInverseFactor G hα hG0⟩

end PercLib.CriticalLRP.CriticalDimension

set_option linter.hashCommand false
#print axioms PercLib.CriticalLRP.CriticalDimension.tendsto_exactForwardFactor_div
#print axioms PercLib.CriticalLRP.CriticalDimension.slowlyVarying_exactForwardFactor
#print axioms PercLib.CriticalLRP.CriticalDimension.tendsto_scaleMap_exactForwardFactor_div
#print axioms PercLib.CriticalLRP.CriticalDimension.bounded_exactForwardFactor
#print axioms PercLib.CriticalLRP.CriticalDimension.measurable_exactForwardFactor
#print axioms PercLib.CriticalLRP.CriticalDimension.exactForwardFactor_pos
#print axioms PercLib.CriticalLRP.CriticalDimension.scaleMap_exactForwardFactor
#print axioms PercLib.CriticalLRP.CriticalDimension.exactForwardFactor_apply_of_pos_le_one
#print axioms PercLib.CriticalLRP.CriticalDimension.invScaleMap_exactInverseFactor
#print axioms PercLib.CriticalLRP.CriticalDimension.mutuallyInverse_exactFactors
#print axioms PercLib.CriticalLRP.CriticalDimension.exactInverseFactor_pos
#print axioms PercLib.CriticalLRP.CriticalDimension.measurable_exactInverseFactor
#print axioms PercLib.CriticalLRP.CriticalDimension.bounded_exactInverseFactor
#print axioms
  PercLib.CriticalLRP.CriticalDimension.exactInverseFactor_apply_of_pos_le_map_one

#print axioms PercLib.CriticalLRP.CriticalDimension.tendsto_genInv_div_of_exactRightInverse
#print axioms PercLib.CriticalLRP.CriticalDimension.slowlyVarying_exactInverseFactor
#print axioms PercLib.CriticalLRP.CriticalDimension.tendsto_invScaleMap_exactInverseFactor
#print axioms PercLib.CriticalLRP.CriticalDimension.exact_bounded_pair_package
#print axioms PercLib.CriticalLRP.CriticalDimension.measurable_scaleMap_exactForwardFactor
#print axioms
  PercLib.CriticalLRP.CriticalDimension.regularlyVarying_scaleMap_exactForwardFactor
