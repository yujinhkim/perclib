/-
Final compact-window, high-mass and threshold assembly for Theorem I.1.17.

The input weak-law premise concerns only continuous functions multiplied by a
compactly supported mass window bounded away from zero.  It is not the
threshold-law conclusion.  High-mass tails and zero level atoms are separate
source inputs, as in the proof following Lemma I.5.33.
-/
module

public import PercLib.CriticalLRP.I117.RandomMeasure.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Compact windows and the final threshold law

All measures in this file act on an abstract carrier with a continuous,
nonnegative mass map.  The capstone specializes this to finite random measures
and their total mass.  Positive-level finiteness is needed for the possibly
infinite canonical excursion measure; the approximating family is finite.
-/

set_option linter.hashCommand false

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology Bornology
open scoped ENNReal NNReal Topology BoundedContinuousFunction BigOperators

namespace PercLib.CriticalLRP.I117.Threshold

/-- The continuous piecewise-linear transition from `0` at `a` to `1` at `b`. -/
def ramp (a b x : ℝ) : ℝ := min 1 (max 0 ((x - a) / (b - a)))

theorem continuous_ramp (a b : ℝ) : Continuous (ramp a b) := by
  unfold ramp
  fun_prop

theorem ramp_nonneg (a b x : ℝ) : 0 ≤ ramp a b x :=
  le_min zero_le_one (le_max_left _ _)

theorem ramp_le_one (a b x : ℝ) : ramp a b x ≤ 1 := min_le_left _ _

theorem ramp_eq_zero_of_le {a b x : ℝ} (hab : a < b) (hx : x ≤ a) :
    ramp a b x = 0 := by
  have hdiv : (x - a) / (b - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr hab).le
  simp [ramp, max_eq_left hdiv]

theorem ramp_eq_one_of_le {a b x : ℝ} (hab : a < b) (hx : b ≤ x) :
    ramp a b x = 1 := by
  have hdiv : 1 ≤ (x - a) / (b - a) :=
    (one_le_div (sub_pos.mpr hab)).mpr (sub_le_sub_right hx a)
  rw [ramp, max_eq_right (zero_le_one.trans hdiv), min_eq_left hdiv]

/-- A bounded continuous real function valued in `[0,1]`. -/
def unitBCF (f : ℝ → ℝ) (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, f x ≤ 1) : ℝ →ᵇ ℝ where
  toFun := f
  continuous_toFun := hf
  map_bounded' := ⟨2 * 1, fun x y => BoundedContinuousFunction.dist_le_two_norm'
    (fun z => by rw [Real.norm_of_nonneg (h0 z)]; exact h1 z) x y⟩

@[simp] theorem unitBCF_apply (f : ℝ → ℝ) (hf : Continuous f)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) (x : ℝ) :
    unitBCF f hf h0 h1 x = f x := by
  unfold unitBCF
  rfl

/-- A bounded continuous mass window with low cutoff `a/2`, value one on
`[a,M]`, and zero above `M+1`. -/
def massWindow (a M : ℝ) : ℝ →ᵇ ℝ :=
  unitBCF (ramp (a / 2) a) (continuous_ramp _ _) (ramp_nonneg _ _)
    (ramp_le_one _ _) *
    (1 - unitBCF (ramp M (M + 1)) (continuous_ramp _ _)
      (ramp_nonneg _ _) (ramp_le_one _ _))

/-- Compose a bounded continuous scalar function with a continuous mass map. -/
def composeMass {Ω : Type*} [TopologicalSpace Ω] (m : Ω → ℝ) (hm : Continuous m)
    (f : ℝ →ᵇ ℝ) : Ω →ᵇ ℝ where
  toFun := fun x => f (m x)
  continuous_toFun := f.continuous.comp hm
  map_bounded' := by
    obtain ⟨C, hC⟩ := f.map_bounded'
    exact ⟨C, fun x y => hC (m x) (m y)⟩

@[simp] theorem composeMass_apply {Ω : Type*} [TopologicalSpace Ω]
    (m : Ω → ℝ) (hm : Continuous m) (f : ℝ →ᵇ ℝ) (x : Ω) :
    composeMass m hm f x = f (m x) := rfl

section Support

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]

/-- A bounded continuous function supported in a measurable set of finite
measure is integrable, even when the ambient measure is infinite. -/
theorem integrable_BCF_of_forall_notMem_eq_zero [OpensMeasurableSpace Ω] (ν : Measure Ω)
    (F : Ω →ᵇ ℝ) {S : Set Ω} (hS : MeasurableSet S) (hν : ν S < ∞)
    (hF : ∀ x ∉ S, F x = 0) : Integrable F ν := by
  have hFi : Integrable F (ν.restrict S) := by
    let _ : IsFiniteMeasure (ν.restrict S) := ⟨by simpa using hν⟩
    exact F.integrable _
  have hind : Integrable (S.indicator F) ν := (integrable_indicator_iff hS).mpr hFi
  have heq : S.indicator F = F := by
    funext x
    by_cases hx : x ∈ S
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx, hF x hx]
  rwa [heq] at hind

/-- The integral of a function vanishing outside `S` is its set integral. -/
theorem integral_eq_setIntegral_of_forall_notMem_eq_zero {ν : Measure Ω}
    (F : Ω →ᵇ ℝ) {S : Set Ω} (hS : MeasurableSet S)
    (hF : ∀ x ∉ S, F x = 0) :
    ∫ x, F x ∂ν = ∫ x in S, F x ∂ν := by
  rw [← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ S
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx, hF x hx]

/-- Norm bound by a set's real measure, without any finite-ambient-measure
assumption. -/
theorem norm_integral_le_of_forall_notMem_eq_zero {ν : Measure Ω}
    (F : Ω →ᵇ ℝ) {S : Set Ω} (hS : MeasurableSet S) (hν : ν S < ∞)
    (hF : ∀ x ∉ S, F x = 0) {C : ℝ} (hC : ∀ x ∈ S, ‖F x‖ ≤ C) :
    ‖∫ x, F x ∂ν‖ ≤ C * ν.real S := by
  rw [integral_eq_setIntegral_of_forall_notMem_eq_zero F hS hF]
  exact norm_setIntegral_le_of_norm_le_const hν hC

end Support

section WindowBasics

theorem massWindow_apply (a M x : ℝ) :
    massWindow a M x = ramp (a / 2) a x * (1 - ramp M (M + 1) x) := by
  simp [massWindow, unitBCF]

theorem massWindow_nonneg {a M : ℝ} (x : ℝ) :
    0 ≤ massWindow a M x := by
  rw [massWindow_apply]
  exact mul_nonneg (ramp_nonneg _ _ _) (sub_nonneg.mpr (ramp_le_one _ _ _))

theorem massWindow_le_one {a M : ℝ} (x : ℝ) :
    massWindow a M x ≤ 1 := by
  rw [massWindow_apply]
  have h0 := ramp_nonneg (a / 2) a x
  have h1 := ramp_le_one (a / 2) a x
  have h2 := ramp_nonneg M (M + 1) x
  have h3 := ramp_le_one M (M + 1) x
  nlinarith

theorem massWindow_eq_one {a M : ℝ} (ha : 0 < a) {x : ℝ}
    (hax : a ≤ x) (hxM : x ≤ M) : massWindow a M x = 1 := by
  rw [massWindow_apply, ramp_eq_one_of_le (by linarith) hax,
    ramp_eq_zero_of_le (by linarith) hxM]
  ring

theorem massWindow_eq_zero_of_le {a M : ℝ} (ha : 0 < a) {x : ℝ}
    (hx : x ≤ a / 2) : massWindow a M x = 0 := by
  rw [massWindow_apply, ramp_eq_zero_of_le (a := a / 2) (b := a) (x := x)
    (by linarith [show 0 < a from ha]) hx, zero_mul]

theorem massWindow_eq_zero_of_ge {a M : ℝ} {x : ℝ}
    (hx : M + 1 ≤ x) : massWindow a M x = 0 := by
  rw [massWindow_apply, ramp_eq_one_of_le (by linarith) hx]
  ring



/-- The trapezoidal mass window is compactly supported. -/
theorem hasCompactSupport_massWindow {a M : ℝ} (ha : 0 < a) :
    HasCompactSupport (massWindow a M) := by
  apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Set.Icc (a / 2) (M + 1)))
  intro x hx
  have hx' : x < a / 2 ∨ M + 1 < x := by
    by_contra h
    push Not at h
    exact hx ⟨h.1, h.2⟩
  rcases hx' with hxlow | hxhigh
  · exact massWindow_eq_zero_of_le ha hxlow.le
  · exact massWindow_eq_zero_of_ge hxhigh.le

/-- The same window in the exact compactly-supported bounded-continuous type
used by the existing mass-windowed moment algebra. -/
def massWindowCcb {a M : ℝ} (ha : 0 < a) : C_cb(ℝ, ℝ) :=
  ⟨massWindow a M, mem_compactlySupported.mpr (hasCompactSupport_massWindow ha)⟩

@[simp] theorem massWindowCcb_apply {a M : ℝ} (ha : 0 < a) (x : ℝ) :
    (massWindowCcb (M := M) ha : ℝ →ᵇ ℝ) x = massWindow a M x := by
  unfold massWindowCcb
  rfl

/-- The compact support is bounded away from zero, as required by I.5.33. -/
theorem massWindowCcb_zero {a M : ℝ} (ha : 0 < a) :
    (massWindowCcb (M := M) ha : ℝ →ᵇ ℝ) 0 = 0 := by
  rw [massWindowCcb_apply]
  exact massWindow_eq_zero_of_le ha (by positivity)

end WindowBasics


section BoundedMassWindows

variable {Ω ι : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
  [OpensMeasurableSpace Ω]
variable {m : Ω → ℝ} {hm : Continuous m} {l : Filter ι}

/-- Exact error bound for replacing a bounded-away-from-zero observable by a
compactly supported mass-windowed observable. -/
theorem dist_integral_massWindow
    (ν : Measure Ω) {a M : ℝ} (ha : 0 < a)
    (F : Ω →ᵇ ℝ) (hF : ∀ x, m x ≤ a → F x = 0)
    (hlow : ν (m ⁻¹' Set.Ici (a / 2)) < ∞)
    (htail : ν (m ⁻¹' Set.Ioi M) < ∞) :
    dist (∫ x, (composeMass m hm (massWindow a M) * F) x ∂ν)
      (∫ x, F x ∂ν) ≤ 2 * ‖F‖ * ν.real (m ⁻¹' Set.Ioi M) := by
  let W := composeMass m hm (massWindow a M) * F
  have hW0 : ∀ x ∉ m ⁻¹' Set.Ici (a / 2), W x = 0 := by
    intro x hx
    have hxlt : m x < a / 2 := by simpa only [Set.mem_preimage, Set.mem_Ici,
      not_le] using hx
    rw [show W x = massWindow a M (m x) * F x from rfl,
      massWindow_eq_zero_of_le ha hxlt.le, zero_mul]
  have hF0 : ∀ x ∉ m ⁻¹' Set.Ici (a / 2), F x = 0 := by
    intro x hx
    apply hF x
    have hxlt : m x < a / 2 := by simpa only [Set.mem_preimage, Set.mem_Ici,
      not_le] using hx
    linarith [hxlt.le]
  have hWi : Integrable W ν :=
    integrable_BCF_of_forall_notMem_eq_zero ν W
      (hm.measurable measurableSet_Ici) hlow hW0
  have hFi : Integrable F ν :=
    integrable_BCF_of_forall_notMem_eq_zero ν F
      (hm.measurable measurableSet_Ici) hlow hF0
  rw [dist_eq_norm, ← integral_sub hWi hFi]
  apply norm_integral_le_of_forall_notMem_eq_zero (W - F)
    (hm.measurable measurableSet_Ioi) htail
  · intro x hx
    have hxM : m x ≤ M := by simpa only [Set.mem_preimage, Set.mem_Ioi,
      not_lt] using hx
    by_cases hxa : m x ≤ a
    · simp [W, hF x hxa]
    · have hax : a ≤ m x := le_of_not_ge hxa
      simp [W, massWindow_eq_one ha hax hxM]
  · intro x hxT
    have hw0 := massWindow_nonneg (a := a) (M := M) (m x)
    have hw1 := massWindow_le_one (a := a) (M := M) (m x)
    have hnormF := F.norm_coe_le_norm x
    have hnormW : ‖W x‖ ≤ ‖F‖ := by
      change ‖massWindow a M (m x) * F x‖ ≤ ‖F‖
      rw [norm_mul, Real.norm_of_nonneg hw0]
      calc
        massWindow a M (m x) * ‖F x‖ ≤ massWindow a M (m x) * ‖F‖ :=
          mul_le_mul_of_nonneg_left hnormF hw0
        _ ≤ 1 * ‖F‖ := mul_le_mul_of_nonneg_right hw1 (norm_nonneg _)
        _ = ‖F‖ := one_mul _
    calc
      ‖(W - F) x‖ = ‖W x - F x‖ := rfl
      _ ≤ ‖W x‖ + ‖F x‖ := norm_sub_le _ _
      _ ≤ ‖F‖ + ‖F‖ := add_le_add hnormW hnormF
      _ = 2 * ‖F‖ := by ring

/-- **High-mass removal.** Compact-window weak convergence, positive-level
finiteness, and a uniform real tail bound imply convergence for every bounded
continuous observable vanishing below a positive mass. -/
theorem tendsto_integral_of_compactWindows_of_tail
    {Λ : ι → Measure Ω} {N : Measure Ω} [∀ i, IsFiniteMeasure (Λ i)]
    (hwin : ∀ (a M : ℝ), 0 < a → a < M → ∀ F : Ω →ᵇ ℝ,
      Tendsto (fun i => ∫ x, (composeMass m hm (massWindow a M) * F) x ∂Λ i) l
        (𝓝 (∫ x, (composeMass m hm (massWindow a M) * F) x ∂N)))
    (hLevelFinite : ∀ b : ℝ, 0 < b → N (m ⁻¹' Set.Ici b) < ∞)
    (hTail : ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
      (∀ᶠ i in l, (Λ i).real (m ⁻¹' Set.Ioi M) ≤ ε) ∧
      N.real (m ⁻¹' Set.Ioi M) ≤ ε ∧ N (m ⁻¹' Set.Ioi M) < ∞)
    {F : Ω →ᵇ ℝ} {a : ℝ} (ha : 0 < a)
    (hF : ∀ x, m x ≤ a → F x = 0) :
    Tendsto (fun i => ∫ x, F x ∂Λ i) l (𝓝 (∫ x, F x ∂N)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C := max 1 ‖F‖
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hFC : ‖F‖ ≤ C := le_max_right _ _
  obtain ⟨M₀, hM₀⟩ := hTail (ε / (6 * C)) (by positivity)
  let M := max M₀ (a + 1)
  have hMM₀ : M₀ ≤ M := le_max_left _ _
  have haM : a < M := (lt_add_one a).trans_le (le_max_right _ _)
  obtain ⟨hΛtail, hNtail, hNfin⟩ := hM₀ M hMM₀
  have hNlow := hLevelFinite (a / 2) (half_pos ha)
  have hwin' := hwin a M ha haM F
  have hω :
      dist (∫ x, (composeMass m hm (massWindow a M) * F) x ∂N)
        (∫ x, F x ∂N) ≤ ε / 3 := by
    calc
      _ ≤ 2 * ‖F‖ * N.real (m ⁻¹' Set.Ioi M) :=
        dist_integral_massWindow N ha F hF hNlow hNfin
      _ ≤ 2 * ‖F‖ * (ε / (6 * C)) := by gcongr
      _ ≤ 2 * C * (ε / (6 * C)) := by gcongr
      _ = ε / 3 := by field_simp; ring
  filter_upwards [hwin'.eventually
    (Metric.ball_mem_nhds (∫ x, (composeMass m hm (massWindow a M) * F) x ∂N)
      (show 0 < ε / 3 by positivity)), hΛtail] with i hi hTail_i
  have hωi : dist (∫ x, F x ∂Λ i)
      (∫ x, (composeMass m hm (massWindow a M) * F) x ∂Λ i) ≤ ε / 3 := by
    rw [dist_comm]
    calc
      _ ≤ 2 * ‖F‖ * (Λ i).real (m ⁻¹' Set.Ioi M) :=
        dist_integral_massWindow (Λ i) ha F hF
          (by finiteness) (by finiteness)
      _ ≤ 2 * ‖F‖ * (ε / (6 * C)) := by gcongr
      _ ≤ 2 * C * (ε / (6 * C)) := by gcongr
      _ = ε / 3 := by field_simp; ring
  calc
    dist (∫ x, F x ∂Λ i) (∫ x, F x ∂N) ≤
        dist (∫ x, F x ∂Λ i)
          (∫ x, (composeMass m hm (massWindow a M) * F) x ∂Λ i) +
        dist (∫ x, (composeMass m hm (massWindow a M) * F) x ∂Λ i)
          (∫ x, (composeMass m hm (massWindow a M) * F) x ∂N) +
        dist (∫ x, (composeMass m hm (massWindow a M) * F) x ∂N)
          (∫ x, F x ∂N) := dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

end BoundedMassWindows


/-- The transition packaged as a bounded continuous function. -/
def rampBCF (a b : ℝ) : ℝ →ᵇ ℝ :=
  unitBCF (ramp a b) (continuous_ramp _ _) (ramp_nonneg _ _) (ramp_le_one _ _)

@[simp] theorem rampBCF_apply (a b x : ℝ) : rampBCF a b x = ramp a b x := by
  unfold rampBCF unitBCF
  rfl

section RampLimits

variable {Ω : Type*} [TopologicalSpace Ω]
variable {m : Ω → ℝ} {hm : Continuous m}

/-- The norm of any ramp times a bounded continuous observable is dominated by
that observable's uniform norm. -/
theorem norm_ramp_mul_le (F : Ω →ᵇ ℝ) (a b : ℝ) (x : Ω) :
    ‖(composeMass m hm (rampBCF a b) * F) x‖ ≤ ‖F‖ := by
  have hr0 := ramp_nonneg a b (m x)
  have hr1 := ramp_le_one a b (m x)
  have hF := F.norm_coe_le_norm x
  change ‖ramp a b (m x) * F x‖ ≤ ‖F‖
  rw [norm_mul, Real.norm_of_nonneg hr0]
  calc
    ramp a b (m x) * ‖F x‖ ≤ ramp a b (m x) * ‖F‖ :=
      mul_le_mul_of_nonneg_left hF hr0
    _ ≤ 1 * ‖F‖ := mul_le_mul_of_nonneg_right hr1 (norm_nonneg _)
    _ = ‖F‖ := one_mul _

/-- The reciprocal-positive sequence used for the threshold ramps. -/
def rampShrink (lam : ℝ) (n : ℕ) : ℝ := (lam / 2) * (1 / (n + 1))

theorem tendsto_rampShrink (lam : ℝ) : Tendsto (rampShrink lam) atTop (𝓝 0) := by
  unfold rampShrink
  simpa only [Nat.cast_add, Nat.cast_one, mul_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => lam / 2) atTop (𝓝 (lam / 2))).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

section LimitLower

variable {lam : ℝ} {δ : ℕ → ℝ}

/-- Lower continuous ramps converge to the positive-level threshold integral
when the canonical measure has no atom at that level. -/
theorem tendsto_integral_lowerRamp [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (N : Measure Ω) (hlam : 0 < lam)
    (hδpos : ∀ n, 0 < δ n) (hδzero : Tendsto δ atTop (𝓝 0))
    (hNoAtom : N (m ⁻¹' {lam}) = 0) (F : Ω →ᵇ ℝ)
    (hfin : N (m ⁻¹' Set.Ici (lam / 2)) < ∞) :
    Tendsto (fun n => ∫ x,
      (composeMass m hm (rampBCF lam (lam + δ n)) * F) x ∂N) atTop
      (𝓝 (∫ x in m ⁻¹' Set.Ici lam, F x ∂N)) := by
  let S := m ⁻¹' Set.Ici (lam / 2)
  let T := m ⁻¹' Set.Ici lam
  have hS : MeasurableSet S := hm.measurable measurableSet_Ici
  have hT : MeasurableSet T := hm.measurable measurableSet_Ici
  have hboundInt : Integrable (S.indicator (fun _ => ‖F‖)) N := by
    rw [integrable_indicator_iff hS]
    exact integrableOn_const hfin.ne
  rw [← integral_indicator hT]
  apply tendsto_integral_of_dominated_convergence
    (S.indicator (fun _ => ‖F‖))
  · intro n
    exact (composeMass m hm (rampBCF lam (lam + δ n)) * F).continuous.aestronglyMeasurable
  · exact hboundInt
  · intro n
    filter_upwards with x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact norm_ramp_mul_le F _ _ x
    · rw [Set.indicator_of_notMem hx]
      have hxlt : m x < lam / 2 := by simpa only [S, Set.mem_preimage,
        Set.mem_Ici, not_le] using hx
      rw [show (composeMass m hm (rampBCF lam (lam + δ n)) * F) x = 0 by
        rw [show (composeMass m hm (rampBCF lam (lam + δ n)) * F) x =
          ramp lam (lam + δ n) (m x) * F x from rfl,
          ramp_eq_zero_of_le (by linarith [hδpos n]) (by linarith [hlam]), zero_mul]]
      simp
  · have hne : ∀ᵐ x ∂N, m x ≠ lam := by
      rw [ae_iff]
      rw [show {x | ¬m x ≠ lam} = m ⁻¹' {lam} by ext x; simp]
      exact hNoAtom
    filter_upwards [hne] with x hx
    by_cases hxlt : m x < lam
    · have hz : ∀ n, (composeMass m hm (rampBCF lam (lam + δ n)) * F) x = 0 := by
        intro n
        rw [show (composeMass m hm (rampBCF lam (lam + δ n)) * F) x =
          ramp lam (lam + δ n) (m x) * F x from rfl,
          ramp_eq_zero_of_le (by linarith [hδpos n]) hxlt.le, zero_mul]
      have hxt : x ∉ T := by simpa only [T, Set.mem_preimage, Set.mem_Ici,
        not_le] using hxlt
      simp only [hz]
      rw [Set.indicator_of_notMem hxt]
      exact tendsto_const_nhds
    · have hxgt : lam < m x := lt_of_le_of_ne (le_of_not_gt hxlt) hx.symm
      have hev : ∀ᶠ n in atTop, lam + δ n ≤ m x := by
        have he := hδzero.eventually
          (Iio_mem_nhds (show 0 < m x - lam by linarith))
        filter_upwards [he] with n hn
        exact le_of_lt (by linarith [show δ n < m x - lam from hn])
      have heq : (fun n => (composeMass m hm (rampBCF lam (lam + δ n)) * F) x)
          =ᶠ[atTop] fun _ => F x := by
        filter_upwards [hev] with n hn
        rw [show (composeMass m hm (rampBCF lam (lam + δ n)) * F) x =
          ramp lam (lam + δ n) (m x) * F x from rfl,
          ramp_eq_one_of_le (by linarith [hδpos n]) hn, one_mul]
      have hxt : x ∈ T := by exact hxgt.le
      rw [Set.indicator_of_mem hxt]
      exact heq.tendsto

end LimitLower

section LimitUpper

variable {lam : ℝ} {δ : ℕ → ℝ}

/-- Upper continuous ramps converge to the same positive-level threshold
integral; this side does not itself need the no-atom assumption. -/
theorem tendsto_integral_upperRamp [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (N : Measure Ω) (hδpos : ∀ n, 0 < δ n) (hδhalf : ∀ n, δ n ≤ lam / 2)
    (hδzero : Tendsto δ atTop (𝓝 0)) (F : Ω →ᵇ ℝ)
    (hfin : N (m ⁻¹' Set.Ici (lam / 2)) < ∞) :
    Tendsto (fun n => ∫ x,
      (composeMass m hm (rampBCF (lam - δ n) lam) * F) x ∂N) atTop
      (𝓝 (∫ x in m ⁻¹' Set.Ici lam, F x ∂N)) := by
  let S := m ⁻¹' Set.Ici (lam / 2)
  let T := m ⁻¹' Set.Ici lam
  have hS : MeasurableSet S := hm.measurable measurableSet_Ici
  have hT : MeasurableSet T := hm.measurable measurableSet_Ici
  have hboundInt : Integrable (S.indicator (fun _ => ‖F‖)) N := by
    rw [integrable_indicator_iff hS]
    exact integrableOn_const hfin.ne
  rw [← integral_indicator hT]
  apply tendsto_integral_of_dominated_convergence
    (S.indicator (fun _ => ‖F‖))
  · intro n
    exact (composeMass m hm (rampBCF (lam - δ n) lam) * F).continuous.aestronglyMeasurable
  · exact hboundInt
  · intro n
    filter_upwards with x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact norm_ramp_mul_le F _ _ x
    · rw [Set.indicator_of_notMem hx]
      have hxlt : m x < lam / 2 := by simpa only [S, Set.mem_preimage,
        Set.mem_Ici, not_le] using hx
      rw [show (composeMass m hm (rampBCF (lam - δ n) lam) * F) x = 0 by
        rw [show (composeMass m hm (rampBCF (lam - δ n) lam) * F) x =
          ramp (lam - δ n) lam (m x) * F x from rfl,
          ramp_eq_zero_of_le (by linarith [hδpos n]) (by linarith [hδhalf n]), zero_mul]]
      simp
  · filter_upwards with x
    by_cases hxge : lam ≤ m x
    · have hz : ∀ n, (composeMass m hm (rampBCF (lam - δ n) lam) * F) x = F x := by
        intro n
        rw [show (composeMass m hm (rampBCF (lam - δ n) lam) * F) x =
          ramp (lam - δ n) lam (m x) * F x from rfl,
          ramp_eq_one_of_le (by linarith [hδpos n]) hxge, one_mul]
      have hxt : x ∈ T := hxge
      simp only [hz]
      rw [Set.indicator_of_mem hxt]
      exact tendsto_const_nhds
    · have hxlt : m x < lam := lt_of_not_ge hxge
      have hev : ∀ᶠ n in atTop, m x ≤ lam - δ n := by
        have he := hδzero.eventually
          (Iio_mem_nhds (show 0 < lam - m x by linarith))
        filter_upwards [he] with n hn
        exact le_of_lt (by linarith [show δ n < lam - m x from hn])
      have heq : (fun n => (composeMass m hm (rampBCF (lam - δ n) lam) * F) x)
          =ᶠ[atTop] fun _ => 0 := by
        filter_upwards [hev] with n hn
        rw [show (composeMass m hm (rampBCF (lam - δ n) lam) * F) x =
          ramp (lam - δ n) lam (m x) * F x from rfl,
          ramp_eq_zero_of_le (by linarith [hδpos n]) hn, zero_mul]
      have hxt : x ∉ T := by simpa only [T, Set.mem_preimage, Set.mem_Ici,
        not_le] using hxlt
      rw [Set.indicator_of_notMem hxt]
      exact heq.tendsto

end LimitUpper

end RampLimits


section ThresholdLaw

variable {Ω ι : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
  [OpensMeasurableSpace Ω]
variable {m : Ω → ℝ} {hm : Continuous m} {l : Filter ι}

/-- A bounded continuous observable is integrable on a finite-measure mass
threshold, despite an infinite ambient excursion measure. -/
theorem integrable_thresholdIndicator (ν : Measure Ω) (F : Ω →ᵇ ℝ)
    {T : Set Ω} (hT : MeasurableSet T) (hν : ν T < ∞) :
    Integrable (T.indicator F) ν := by
  rw [integrable_indicator_iff hT]
  let _ : IsFiniteMeasure (ν.restrict T) := ⟨by simpa using hν⟩
  exact F.integrable _

/-- **Nonnegative threshold squeeze.** The input is compact-window weak
convergence, not convergence at the discontinuous threshold. -/
theorem tendsto_thresholdIntegral_of_nonneg
    {Λ : ι → Measure Ω} {N : Measure Ω} [∀ i, IsFiniteMeasure (Λ i)]
    (hwin : ∀ (a M : ℝ), 0 < a → a < M → ∀ F : Ω →ᵇ ℝ,
      Tendsto (fun i => ∫ x, (composeMass m hm (massWindow a M) * F) x ∂Λ i) l
        (𝓝 (∫ x, (composeMass m hm (massWindow a M) * F) x ∂N)))
    (hLevelFinite : ∀ b : ℝ, 0 < b → N (m ⁻¹' Set.Ici b) < ∞)
    (hTail : ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
      (∀ᶠ i in l, (Λ i).real (m ⁻¹' Set.Ioi M) ≤ ε) ∧
      N.real (m ⁻¹' Set.Ioi M) ≤ ε ∧ N (m ⁻¹' Set.Ioi M) < ∞)
    {lam : ℝ} (hlam : 0 < lam) (hNoAtom : N (m ⁻¹' {lam}) = 0)
    (F : Ω →ᵇ ℝ) (hF : ∀ x, 0 ≤ F x) :
    Tendsto (fun i => ∫ x in m ⁻¹' Set.Ici lam, F x ∂Λ i) l
      (𝓝 (∫ x in m ⁻¹' Set.Ici lam, F x ∂N)) := by
  let δ := rampShrink lam
  have hδpos : ∀ n, 0 < δ n := by
    intro n
    simp only [δ, rampShrink]
    positivity
  have hδhalf : ∀ n, δ n ≤ lam / 2 := by
    intro n
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr hn
    dsimp only [δ, rampShrink]
    have hm := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ lam / 2 by positivity)
    simpa using hm
  have hδzero : Tendsto δ atTop (𝓝 0) := tendsto_rampShrink lam
  have hfinHalf := hLevelFinite (lam / 2) (half_pos hlam)
  have hNL := tendsto_integral_lowerRamp (hm := hm) N hlam hδpos hδzero hNoAtom F hfinHalf
  have hNU := tendsto_integral_upperRamp (hm := hm) N hδpos hδhalf hδzero F hfinHalf
  rw [Metric.tendsto_nhds]
  intro ε hε
  have heL := hNL.eventually (Metric.ball_mem_nhds
    (∫ x in m ⁻¹' Set.Ici lam, F x ∂N) (show 0 < ε / 3 by positivity))
  have heU := hNU.eventually (Metric.ball_mem_nhds
    (∫ x in m ⁻¹' Set.Ici lam, F x ∂N) (show 0 < ε / 3 by positivity))
  obtain ⟨n, hnL, hnU⟩ := (heL.and heU).exists
  let FL := composeMass m hm (rampBCF lam (lam + δ n)) * F
  let FU := composeMass m hm (rampBCF (lam - δ n) lam) * F
  have hFL0 : ∀ x, m x ≤ lam → FL x = 0 := by
    intro x hx
    rw [show FL x = ramp lam (lam + δ n) (m x) * F x from rfl,
      ramp_eq_zero_of_le (by linarith [hδpos n]) hx, zero_mul]
  have hFUpos : 0 < lam - δ n := by linarith [hδhalf n]
  have hFU0 : ∀ x, m x ≤ lam - δ n → FU x = 0 := by
    intro x hx
    rw [show FU x = ramp (lam - δ n) lam (m x) * F x from rfl,
      ramp_eq_zero_of_le (by linarith [hδpos n]) hx, zero_mul]
  have hL := tendsto_integral_of_compactWindows_of_tail hwin hLevelFinite hTail
    hlam hFL0
  have hU := tendsto_integral_of_compactWindows_of_tail hwin hLevelFinite hTail
    hFUpos hFU0
  have hT : MeasurableSet (m ⁻¹' Set.Ici lam) := hm.measurable measurableSet_Ici
  filter_upwards [hL.eventually (Metric.ball_mem_nhds
      (∫ x, FL x ∂N) (show 0 < ε / 3 by positivity)),
    hU.eventually (Metric.ball_mem_nhds
      (∫ x, FU x ∂N) (show 0 < ε / 3 by positivity))] with i hiL hiU
  have hpointL : ∀ x, FL x ≤ (m ⁻¹' Set.Ici lam).indicator F x := by
    intro x
    by_cases hx : x ∈ m ⁻¹' Set.Ici lam
    · rw [Set.indicator_of_mem hx]
      have hr0 := ramp_nonneg lam (lam + δ n) (m x)
      have hr1 := ramp_le_one lam (lam + δ n) (m x)
      change ramp lam (lam + δ n) (m x) * F x ≤ F x
      calc
        _ ≤ 1 * F x := mul_le_mul_of_nonneg_right hr1 (hF x)
        _ = F x := one_mul _
    · rw [Set.indicator_of_notMem hx]
      have hxlt : m x < lam := by simpa only [Set.mem_preimage, Set.mem_Ici,
        not_le] using hx
      rw [hFL0 x hxlt.le]
  have hpointU : ∀ x, (m ⁻¹' Set.Ici lam).indicator F x ≤ FU x := by
    intro x
    by_cases hx : x ∈ m ⁻¹' Set.Ici lam
    · rw [Set.indicator_of_mem hx]
      have hx' : lam ≤ m x := hx
      rw [show FU x = ramp (lam - δ n) lam (m x) * F x from rfl,
        ramp_eq_one_of_le (by linarith [hδpos n]) hx', one_mul]
    · rw [Set.indicator_of_notMem hx]
      exact mul_nonneg (ramp_nonneg _ _ _) (hF x)
  have hleL : (∫ x, FL x ∂Λ i) ≤ ∫ x in m ⁻¹' Set.Ici lam, F x ∂Λ i := by
    rw [← integral_indicator hT]
    exact integral_mono (FL.integrable _)
      (integrable_thresholdIndicator (Λ i) F hT (by finiteness)) hpointL
  have hleU : (∫ x in m ⁻¹' Set.Ici lam, F x ∂Λ i) ≤ ∫ x, FU x ∂Λ i := by
    rw [← integral_indicator hT]
    exact integral_mono (integrable_thresholdIndicator (Λ i) F hT (by finiteness))
      (FU.integrable _) hpointU
  rw [Real.dist_eq] at hiL hiU hnL hnU ⊢
  have hiL' := abs_lt.mp hiL
  have hiU' := abs_lt.mp hiU
  have hnL' := abs_lt.mp hnL
  have hnU' := abs_lt.mp hnU
  apply abs_lt.mpr
  constructor <;> linarith


/-- **Final weak-law/Portmanteau step for I.1.17.** For every bounded
continuous real observable, the uncut law restricted to mass at least `lam`
converges to the corresponding restriction of the canonical candidate.  Only
compact-window convergence is assumed; the threshold law itself is not an
input. -/
theorem tendsto_thresholdIntegral
    {Λ : ι → Measure Ω} {N : Measure Ω} [∀ i, IsFiniteMeasure (Λ i)]
    (hwin : ∀ (a M : ℝ), 0 < a → a < M → ∀ F : Ω →ᵇ ℝ,
      Tendsto (fun i => ∫ x, (composeMass m hm (massWindow a M) * F) x ∂Λ i) l
        (𝓝 (∫ x, (composeMass m hm (massWindow a M) * F) x ∂N)))
    (hLevelFinite : ∀ b : ℝ, 0 < b → N (m ⁻¹' Set.Ici b) < ∞)
    (hTail : ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
      (∀ᶠ i in l, (Λ i).real (m ⁻¹' Set.Ioi M) ≤ ε) ∧
      N.real (m ⁻¹' Set.Ioi M) ≤ ε ∧ N (m ⁻¹' Set.Ioi M) < ∞)
    {lam : ℝ} (hlam : 0 < lam) (hNoAtom : N (m ⁻¹' {lam}) = 0)
    (F : Ω →ᵇ ℝ) :
    Tendsto (fun i => ∫ x in m ⁻¹' Set.Ici lam, F x ∂Λ i) l
      (𝓝 (∫ x in m ⁻¹' Set.Ici lam, F x ∂N)) := by
  let C := ‖F‖
  let G := F + C • (1 : Ω →ᵇ ℝ)
  have hC0 : 0 ≤ C := norm_nonneg _
  have hGnonneg : ∀ x, 0 ≤ G x := by
    intro x
    have hbound := F.norm_coe_le_norm x
    have hneg : -‖F x‖ ≤ F x := by
      rw [Real.norm_eq_abs]
      exact neg_abs_le _
    have heval : G x = F x + C := by simp [G, C]
    rw [heval]
    linarith
  have hCnonneg : ∀ x, 0 ≤ (C • (1 : Ω →ᵇ ℝ)) x := by
    intro x
    have heval : (C • (1 : Ω →ᵇ ℝ)) x = C := by simp
    rw [heval]
    exact hC0
  have hGconv := tendsto_thresholdIntegral_of_nonneg hwin hLevelFinite hTail
    hlam hNoAtom G hGnonneg
  have hCconv := tendsto_thresholdIntegral_of_nonneg hwin hLevelFinite hTail
    hlam hNoAtom (C • (1 : Ω →ᵇ ℝ)) hCnonneg
  let _ : IsFiniteMeasure (N.restrict (m ⁻¹' Set.Ici lam)) :=
    ⟨by simpa using hLevelFinite lam hlam⟩
  have hdecomp (ν : Measure Ω)
      [IsFiniteMeasure (ν.restrict (m ⁻¹' Set.Ici lam))] :
      (∫ x in m ⁻¹' Set.Ici lam, F x ∂ν) =
        (∫ x in m ⁻¹' Set.Ici lam, G x ∂ν) -
          ∫ x in m ⁻¹' Set.Ici lam, (C • (1 : Ω →ᵇ ℝ)) x ∂ν := by
    rw [← integral_sub (G.integrable _) ((C • (1 : Ω →ᵇ ℝ)).integrable _)]
    apply integral_congr_ae
    filter_upwards with x
    simp [G, C]
  simpa only [hdecomp] using hGconv.sub hCconv

end ThresholdLaw



section NormalizedWindowedLaw

open scoped BigOperators
open PercLib.CriticalLRP.I117.RandomMeasure

variable {Ω ι : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [Nonempty Ω]
variable {l : Filter ι}

/-- Integrals against a normalized nonzero finite measure. -/
theorem integral_normalize_BCF (Γ : FiniteMeasure Ω) (hΓ : Γ ≠ 0)
    (F : Ω →ᵇ ℝ) :
    ∫ x, F x ∂(Γ.normalize : Measure Ω) =
      (Γ.mass : ℝ)⁻¹ * ∫ x, F x ∂(Γ : Measure Ω) := by
  rw [Γ.toMeasure_normalize_eq_of_nonzero hΓ, integral_smul_nnreal_measure]
  simp [NNReal.smul_def, NNReal.coe_inv, smul_eq_mul]

/-- Raw integrals and total mass determine all normalized integrals; zero
values on the approximating side are harmless because they eventually do not
occur when the limiting mass is nonzero. -/
theorem tendsto_integral_normalize_of_tendsto [OpensMeasurableSpace Ω]
    {Γ : ι → FiniteMeasure Ω} {G : FiniteMeasure Ω}
    (hmass : Tendsto (fun i => (Γ i).mass) l (𝓝 G.mass))
    (hG : G ≠ 0) {F : Ω →ᵇ ℝ}
    (hraw : Tendsto (fun i => ∫ x, F x ∂(Γ i : Measure Ω)) l
      (𝓝 (∫ x, F x ∂(G : Measure Ω)))) :
    Tendsto (fun i => ∫ x, F x ∂((Γ i).normalize : Measure Ω)) l
      (𝓝 (∫ x, F x ∂(G.normalize : Measure Ω))) := by
  have hGmass : G.mass ≠ 0 := G.mass_nonzero_iff.mpr hG
  have hnonzero : ∀ᶠ i in l, Γ i ≠ 0 := by
    have hev := hmass.eventually (isOpen_compl_singleton.mem_nhds hGmass)
    filter_upwards [hev] with i hi
    exact (Γ i).mass_nonzero_iff.mp hi
  have hmassReal : Tendsto (fun i => ((Γ i).mass : ℝ)) l (𝓝 (G.mass : ℝ)) := by
    exact_mod_cast hmass
  have hlim := (hmassReal.inv₀ (NNReal.coe_ne_zero.mpr hGmass)).mul hraw
  rw [integral_normalize_BCF G hG F]
  apply hlim.congr'
  filter_upwards [hnonzero] with i hi
  exact (integral_normalize_BCF (Γ i) hi F).symm

variable {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
  [OpensMeasurableSpace E] [BorelSpace E] [HasOuterApproxClosed E]
  [BorelSpace (FiniteMeasure E)] [PolishSpace (FiniteMeasure E)]

/-- **Normalized compact-window weak law from raw source moments.** `Γ` and
`G` are the finite weighted laws for one fixed compact mass window `w`, with
their integrals identified by `hWi` and `hWN`. The raw source moment input is
strictly weaker than assuming weak convergence of those weighted laws. -/
theorem tendsto_weightedLaw_of_windowedMoments
    {Λ : ι → Measure (FiniteMeasure E)} {N : Measure (FiniteMeasure E)}
    (Γ : ι → FiniteMeasure (FiniteMeasure E)) (G : FiniteMeasure (FiniteMeasure E))
    (w : C_cb(ℝ, ℝ))
    (hWi : ∀ i (F : FiniteMeasure E →ᵇ ℝ),
      ∫ μ, F μ ∂(Γ i : Measure (FiniteMeasure E)) =
        ∫ μ, (w : ℝ →ᵇ ℝ) (μ.mass : ℝ) * F μ ∂Λ i)
    (hWN : ∀ F : FiniteMeasure E →ᵇ ℝ,
      ∫ μ, F μ ∂(G : Measure (FiniteMeasure E)) =
        ∫ μ, (w : ℝ →ᵇ ℝ) (μ.mass : ℝ) * F μ ∂N)
    (hMom : ∀ (g : C_cb(ℝ, ℝ)) (_ : (g : ℝ →ᵇ ℝ) 0 = 0)
      (n : ℕ) (φ : Fin n → E →ᵇ ℝ≥0),
      Tendsto (fun i => ∫ μ, (w : ℝ →ᵇ ℝ) (μ.mass : ℝ) *
        windowedMoment g φ μ ∂Λ i) l
        (𝓝 (∫ μ, (w : ℝ →ᵇ ℝ) (μ.mass : ℝ) * windowedMoment g φ μ ∂N)))
    (hmass : Tendsto (fun i => (Γ i).mass) l (𝓝 G.mass))
    (hG : G ≠ 0)
    (htight : IsTightMeasureSet {μ : Measure (FiniteMeasure E) |
      ∃ i, ((Γ i).normalize : Measure (FiniteMeasure E)) = μ})
    (F : FiniteMeasure E →ᵇ ℝ) :
    Tendsto (fun i => ∫ μ, (w : ℝ →ᵇ ℝ) (μ.mass : ℝ) * F μ ∂Λ i) l
      (𝓝 (∫ μ, (w : ℝ →ᵇ ℝ) (μ.mass : ℝ) * F μ ∂N)) := by
  have hnorm : Tendsto (fun i => (Γ i).normalize) l (𝓝 G.normalize) := by
    apply RandomMeasure.tendsto_probabilityMeasure_of_windowedMoments htight
    intro g hg n φ
    have hraw := hMom g hg n φ
    have hcongr : (fun i => ∫ μ, windowedMomentBCF g φ μ ∂(Γ i : Measure _)) =ᶠ[l]
        fun i => ∫ μ, (w : ℝ →ᵇ ℝ) (μ.mass : ℝ) * windowedMoment g φ μ ∂Λ i := by
      filter_upwards with i
      rw [hWi i (windowedMomentBCF g φ)]
      rfl
    have hrawG : Tendsto (fun i => ∫ μ, (w : ℝ →ᵇ ℝ) (μ.mass : ℝ) *
        windowedMoment g φ μ ∂Λ i) l
        (𝓝 (∫ μ, windowedMomentBCF g φ μ ∂(G : Measure _))) := by
      rw [hWN (windowedMomentBCF g φ)]
      exact hraw
    exact tendsto_integral_normalize_of_tendsto hmass hG
      (hrawG.congr' hcongr.symm)
  have hΓ : Tendsto Γ l (𝓝 G) :=
    FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass
      hnorm hmass
  have hF := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hΓ) F
  rw [← hWN F]
  exact hF.congr' (Filter.Eventually.of_forall (fun i => hWi i F))


omit [OpensMeasurableSpace E] [BorelSpace E] [HasOuterApproxClosed E]
  [BorelSpace (FiniteMeasure E)] [PolishSpace (FiniteMeasure E)] in
/-- Multiplication by the fixed window turns raw source moments into the
weighted moments used by the normalized-law theorem. -/
lemma tendsto_weightedMoments_of_sourceMoments
    {Λ : ι → Measure (FiniteMeasure E)} {N : Measure (FiniteMeasure E)}
    (w : C_cb(ℝ, ℝ)) (hw0 : (w : ℝ →ᵇ ℝ) 0 = 0)
    (hSource : ∀ (g : C_cb(ℝ, ℝ)) (_ : (g : ℝ →ᵇ ℝ) 0 = 0)
      (n : ℕ) (φ : Fin n → E →ᵇ ℝ≥0),
      Tendsto (fun i => ∫ μ, windowedMoment g φ μ ∂Λ i) l
        (𝓝 (∫ μ, windowedMoment g φ μ ∂N)))
    (g : C_cb(ℝ, ℝ)) (hg : (g : ℝ →ᵇ ℝ) 0 = 0)
    (n : ℕ) (φ : Fin n → E →ᵇ ℝ≥0) :
    Tendsto (fun i => ∫ μ, (w : ℝ →ᵇ ℝ) (μ.mass : ℝ) *
      windowedMoment g φ μ ∂Λ i) l
      (𝓝 (∫ μ, (w : ℝ →ᵇ ℝ) (μ.mass : ℝ) * windowedMoment g φ μ ∂N)) := by
  simpa only [windowedMoment, RandomMeasure.massWindow, windowMul_apply,
  mul_assoc] using
    hSource (windowMul w g) (by simp [hw0, hg]) n φ

omit [BorelSpace E] [HasOuterApproxClosed E] [BorelSpace (FiniteMeasure E)]
  [PolishSpace (FiniteMeasure E)] in
/-- The degree-zero raw source moment supplies exactly the total-mass limit
needed to normalize a compact-window weighted law. -/
lemma tendsto_weightedMass_of_sourceMoment
    {Λ : ι → Measure (FiniteMeasure E)} {N : Measure (FiniteMeasure E)}
    (Γ : ι → FiniteMeasure (FiniteMeasure E)) (G : FiniteMeasure (FiniteMeasure E))
    (w : C_cb(ℝ, ℝ)) (hw0 : (w : ℝ →ᵇ ℝ) 0 = 0)
    (hWi : ∀ i (F : FiniteMeasure E →ᵇ ℝ),
      ∫ μ, F μ ∂(Γ i : Measure (FiniteMeasure E)) =
        ∫ μ, (w : ℝ →ᵇ ℝ) (μ.mass : ℝ) * F μ ∂Λ i)
    (hWN : ∀ F : FiniteMeasure E →ᵇ ℝ,
      ∫ μ, F μ ∂(G : Measure (FiniteMeasure E)) =
        ∫ μ, (w : ℝ →ᵇ ℝ) (μ.mass : ℝ) * F μ ∂N)
    (hSource : ∀ (g : C_cb(ℝ, ℝ)) (_ : (g : ℝ →ᵇ ℝ) 0 = 0)
      (n : ℕ) (φ : Fin n → E →ᵇ ℝ≥0),
      Tendsto (fun i => ∫ μ, windowedMoment g φ μ ∂Λ i) l
        (𝓝 (∫ μ, windowedMoment g φ μ ∂N))) :
    Tendsto (fun i => (Γ i).mass) l (𝓝 G.mass) := by
  let φ0 : Fin 0 → E →ᵇ ℝ≥0 := fun i => Fin.elim0 i
  have hBase := hSource w hw0 0 φ0
  have hmassReal : Tendsto (fun i => ((Γ i).mass : ℝ)) l (𝓝 (G.mass : ℝ)) := by
    have hone (Q : FiniteMeasure (FiniteMeasure E)) :
        ∫ μ, (1 : FiniteMeasure E →ᵇ ℝ) μ ∂(Q : Measure (FiniteMeasure E)) =
          (Q.mass : ℝ) := by
      simp [Measure.real, ← FiniteMeasure.ennreal_mass]
    have hcongr : (fun i => ((Γ i).mass : ℝ)) =ᶠ[l]
        fun i => ∫ μ, windowedMoment w φ0 μ ∂Λ i := by
      filter_upwards with i
      rw [← hone]
      simpa [windowedMoment, RandomMeasure.massWindow] using hWi i 1
    have hlim : (G.mass : ℝ) = ∫ μ, windowedMoment w φ0 μ ∂N := by
      rw [← hone]
      simpa [windowedMoment, RandomMeasure.massWindow] using hWN 1
    rw [hlim]
    exact hBase.congr' hcongr.symm
  exact_mod_cast hmassReal

end NormalizedWindowedLaw

section FiniteMeasureThreshold

variable {E ι : Type*} [MeasurableSpace E] [TopologicalSpace E]
  [OpensMeasurableSpace E] [BorelSpace (FiniteMeasure E)]

/-- **Source-carrier threshold assembly for I.1.17.** Here `Λ` is any finite
normalized uncut random-measure law and `N` is a candidate canonical law on
`FiniteMeasure E`.  The mass predicate is definitionally
`lam ≤ (μ.mass : ℝ)`, matching `|K| ≥ lam * ζ` after the source
normalization. -/
theorem tendsto_finiteMeasure_thresholdLaw
    {l : Filter ι} {Λ : ι → Measure (FiniteMeasure E)}
    {N : Measure (FiniteMeasure E)} [∀ i, IsFiniteMeasure (Λ i)]
    (hwin : ∀ (a M : ℝ), 0 < a → a < M → ∀ F : FiniteMeasure E →ᵇ ℝ,
      Tendsto (fun i => ∫ μ, massWindow a M (μ.mass : ℝ) * F μ ∂Λ i) l
        (𝓝 (∫ μ, massWindow a M (μ.mass : ℝ) * F μ ∂N)))
    (hLevelFinite : ∀ b : ℝ, 0 < b →
      N {μ : FiniteMeasure E | b ≤ (μ.mass : ℝ)} < ∞)
    (hTail : ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
      (∀ᶠ i in l, (Λ i).real {μ : FiniteMeasure E | M < (μ.mass : ℝ)} ≤ ε) ∧
      N.real {μ : FiniteMeasure E | M < (μ.mass : ℝ)} ≤ ε ∧
      N {μ : FiniteMeasure E | M < (μ.mass : ℝ)} < ∞)
    {lam : ℝ} (hlam : 0 < lam)
    (hNoAtom : N {μ : FiniteMeasure E | (μ.mass : ℝ) = lam} = 0)
    (F : FiniteMeasure E →ᵇ ℝ) :
    Tendsto (fun i => ∫ μ in {μ : FiniteMeasure E | lam ≤ (μ.mass : ℝ)},
      F μ ∂Λ i) l
      (𝓝 (∫ μ in {μ : FiniteMeasure E | lam ≤ (μ.mass : ℝ)}, F μ ∂N)) := by
  let m : FiniteMeasure E → ℝ := fun μ => (μ.mass : ℝ)
  have hm : Continuous m := NNReal.continuous_coe.comp FiniteMeasure.continuous_mass
  refine tendsto_thresholdIntegral (m := m) (hm := hm) ?_
    hLevelFinite hTail hlam hNoAtom F
  intro a M ha hM G
  simpa only [composeMass_apply, BoundedContinuousFunction.mul_apply] using hwin a M ha hM G

end FiniteMeasureThreshold

end PercLib.CriticalLRP.I117.Threshold

#print axioms PercLib.CriticalLRP.I117.Threshold.hasCompactSupport_massWindow
#print axioms PercLib.CriticalLRP.I117.Threshold.integrable_BCF_of_forall_notMem_eq_zero
#print axioms PercLib.CriticalLRP.I117.Threshold.norm_integral_le_of_forall_notMem_eq_zero
#print axioms PercLib.CriticalLRP.I117.Threshold.dist_integral_massWindow
#print axioms PercLib.CriticalLRP.I117.Threshold.tendsto_integral_of_compactWindows_of_tail
#print axioms PercLib.CriticalLRP.I117.Threshold.tendsto_integral_lowerRamp
#print axioms PercLib.CriticalLRP.I117.Threshold.tendsto_integral_upperRamp
#print axioms PercLib.CriticalLRP.I117.Threshold.tendsto_thresholdIntegral_of_nonneg
#print axioms PercLib.CriticalLRP.I117.Threshold.tendsto_thresholdIntegral
#print axioms PercLib.CriticalLRP.I117.Threshold.tendsto_finiteMeasure_thresholdLaw
#print axioms PercLib.CriticalLRP.I117.Threshold.tendsto_integral_normalize_of_tendsto
#print axioms PercLib.CriticalLRP.I117.Threshold.tendsto_weightedLaw_of_windowedMoments
#print axioms PercLib.CriticalLRP.I117.Threshold.tendsto_weightedMoments_of_sourceMoments
#print axioms PercLib.CriticalLRP.I117.Threshold.tendsto_weightedMass_of_sourceMoment
#print axioms PercLib.CriticalLRP.I117.Threshold.integral_normalize_BCF
#print axioms PercLib.CriticalLRP.I117.Threshold.integrable_thresholdIndicator
