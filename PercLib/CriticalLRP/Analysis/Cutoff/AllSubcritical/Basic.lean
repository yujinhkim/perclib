/-
Source-faithful supporting analysis for Hutchcroft, Lemma I.4.9.

The real-valued bootstrap must pass a uniform subcritical estimate to the
critical parameter. This file performs that passage for extended nonnegative
real cluster means. Finiteness at the critical endpoint is a conclusion, not
an input, so no use is made of the identity `toReal ∞ = 0`.
-/
module

public import PercLib.CriticalLRP.Analysis.Cutoff.AllSubcritical.Defs
public import PercLib.CriticalLRP.VolumeMoments.FirstMoment.Main
public import PercLib.CriticalLRP.VolumeMoments.FirstMoment.CornerSafe
public import PercLib.CriticalLRP.VolumeMoments.FirstMoment.LogError
public import PercLib.CriticalLRP.Analysis.Cutoff.PowerLawI42
public import PercLib.CriticalLRP.VolumeMoments.I47
public import PercLib.CriticalLRP.Analysis.Cutoff.PowerLawCase2.LogError
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.WindowedEllThree.Windowed
public import PercLib.CriticalLRP.SharpnessInput

/-!
# Arbitrary-intensity cutoff data and first-moment Russo analysis.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

/-!
# Corner-safe bootstrap for Lemma I.4.9

This module constructs the uniform subcritical factor-2 estimate with an a.e.
radial ODE, then proves the exact `16` defect bound and the composite logarithmic
error at the canonical critical cutoff law. Arbitrary-intensity defect definitions
keep the remaining model inputs on the source's actual cutoff measures.
-/

@[expose] public section

open Filter Set
open scoped Topology ENNReal NNReal

namespace PercLib.CriticalLRP.E1Sign

open MeasureTheory
open PercLib.CriticalLRP.Orchestration

/-- The joint window mass at an arbitrary intensity, under the actual truncated law. -/
noncomputable def pairMassAt (M : SourceModelData) (β : ℝ≥0) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, clusterVol ω (0 : M.V) * ∑ y ∈ ballF M r, clusterVol ω y
    ∂(longRangeMeasure (M.cutKernel r) (M.cutKernel_nonneg r) β)

/-- The connected window mass at an arbitrary intensity. -/
noncomputable def connMassAt (M : SourceModelData) (β : ℝ≥0) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, clusterVol ω (0 : M.V) ^ 2 *
    ∑ y ∈ ballF M r, (cluster ω (0 : M.V)).indicator (fun _ => (1 : ℝ≥0∞)) y
      ∂(longRangeMeasure (M.cutKernel r) (M.cutKernel_nonneg r) β)

@[simp] theorem pairMassAt_betaCrit (M : SourceModelData) (r : ℝ) :
    pairMassAt M M.betaCrit r = pairMass M r := rfl

@[simp] theorem connMassAt_betaCrit (M : SourceModelData) (r : ℝ) :
    connMassAt M M.betaCrit r = connMass M r := rfl

end PercLib.CriticalLRP.E1Sign

namespace PercLib.CriticalLRP.PivotFlux

open MeasureTheory
open PercLib.CriticalLRP.Orchestration

/-- The source covariance defect at the cutoff law of arbitrary intensity `β`. -/
noncomputable def cutE1At (M : SourceModelData) (β : ℝ≥0) (r : ℝ) : ℝ :=
  VolumeMoments.cE1 (M.cutMassAtBeta β r 0).toReal
    (E1Sign.pairMassAt M β r).toReal (E1Sign.connMassAt M β r).toReal
    ((M.ball r).ncard : ℝ)

/-- The composite standardized error `1 - (1-E₀)(1-E₁)` at intensity `β`. -/
noncomputable def cutErrorAt (M : SourceModelData) (β : ℝ≥0) (r : ℝ) : ℝ :=
  1 - (1 - cutE0 M r) * (1 - cutE1At M β r)

@[simp] theorem cutE1At_betaCrit (M : SourceModelData) (r : ℝ) :
    cutE1At M M.betaCrit r = cutE1 M r := rfl

@[simp] theorem cutErrorAt_betaCrit (M : SourceModelData) (r : ℝ) :
    cutErrorAt M M.betaCrit r = I420Case3.cutError M r := rfl

end PercLib.CriticalLRP.PivotFlux

#print axioms PercLib.CriticalLRP.E1Sign.pairMassAt_betaCrit
#print axioms PercLib.CriticalLRP.E1Sign.connMassAt_betaCrit
#print axioms PercLib.CriticalLRP.PivotFlux.cutE1At_betaCrit
#print axioms PercLib.CriticalLRP.PivotFlux.cutErrorAt_betaCrit

namespace PercLib.CriticalLRP.VolumeMoments.FirstMoment

/-- An eventual extended-real upper bound survives a left-hand limit. The
endpoint is allowed to be infinite before the inequality is proved. -/
theorem le_of_tendsto_left_ennreal {A : ℝ → ℝ≥0∞} {acrit b : ℝ≥0∞} {βc : ℝ}
    (hlim : Tendsto A (𝓝[<] βc) (𝓝 acrit))
    (hbound : ∀ᶠ β in 𝓝[<] βc, A β ≤ b) : acrit ≤ b := by
  exact le_of_tendsto hlim hbound

/-- If an extended-real family converges from the left and satisfies a
nonnegative real upper bound eventually, then its endpoint is finite and
satisfies the same bound. Endpoint finiteness is proved before `toReal` is
used. -/
theorem finite_and_toReal_le_of_tendsto_left {A : ℝ → ℝ≥0∞} {acrit : ℝ≥0∞}
    {βc b : ℝ} (hb : 0 ≤ b) (hlim : Tendsto A (𝓝[<] βc) (𝓝 acrit))
    (hbound : ∀ᶠ β in 𝓝[<] βc, A β ≤ ENNReal.ofReal b) :
    acrit ≠ ∞ ∧ acrit.toReal ≤ b := by
  have hle : acrit ≤ ENNReal.ofReal b := le_of_tendsto_left_ennreal hlim hbound
  have hfin : acrit ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  refine ⟨hfin, ?_⟩
  calc
    acrit.toReal ≤ (ENNReal.ofReal b).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = b := ENNReal.toReal_ofReal hb

/-- The variable-bound form needed by Lemma I.4.9. Both the subcritical
mean and its radius-dependent comparison may vary with the intensity. The
critical endpoint is proved finite by comparison with the limiting extended
real number; no real-valued continuity theorem is applied to a possibly
infinite endpoint. -/
theorem finite_and_toReal_le_of_tendsto_left_of_bound
    {A : ℝ → ℝ≥0∞} {C : ℝ → ℝ} {acrit : ℝ≥0∞} {βc c : ℝ}
    (hc : 0 ≤ c) (hlim : Tendsto A (𝓝[<] βc) (𝓝 acrit))
    (hlimC : Tendsto C (𝓝[<] βc) (𝓝 c))
    (hbound : ∀ᶠ β in 𝓝[<] βc, A β ≤ ENNReal.ofReal (C β)) :
    acrit ≠ ∞ ∧ acrit.toReal ≤ c := by
  have hlimOf : Tendsto (fun β => ENNReal.ofReal (C β)) (𝓝[<] βc)
      (𝓝 (ENNReal.ofReal c)) := ENNReal.tendsto_ofReal hlimC
  have hle : acrit ≤ ENNReal.ofReal c := le_of_tendsto_of_tendsto hlim hlimOf hbound
  have hfin : acrit ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  refine ⟨hfin, ?_⟩
  calc
    acrit.toReal ≤ (ENNReal.ofReal c).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = c := ENNReal.toReal_ofReal hc

/-- **Uniform high-dimensional bootstrap with an extended-real critical
endpoint.** The hypotheses on the ordinary differential equation, positivity,
monotonicity, error and minimal a-priori threshold are required only at strictly
subcritical intensities. At every fixed radius the extended means converge
from the left. The conclusion includes both the paper's first-moment estimate
and finiteness of each large-radius critical cutoff mean.

Unlike `first_moment_bound_all_beta`, this theorem never asks for real-valued
left continuity at a possibly infinite endpoint. The remaining hypotheses are
still substantive model inputs; in particular this is not a proof of
subcritical sharpness or of the cutoff ODE. -/
theorem first_moment_bound_all_beta_ennreal
    {α d C βc R₁ : ℝ} (hα : 0 < α) (hβc : 0 < βc) (hC : 0 < C)
    (hγ : 0 < d - 3 * α) (hR₁ : 0 ≤ R₁)
    {A : ℝ → ℝ → ℝ≥0∞} {F' e : ℝ → ℝ → ℝ} {r₀ : ℝ → ℝ}
    (hfin : ∀ β r, βc / 2 ≤ β → β < βc → A β r ≠ ∞)
    (hderiv : ∀ β r, βc / 2 ≤ β → β < βc → 1 ≤ r →
      HasDerivAt (fun s => (A β s).toReal) (F' β r) r)
    (hODE : ∀ β r, βc / 2 ≤ β → β < βc → 1 ≤ r →
      F' β r = (1 - e β r) * β * r ^ (-α - 1) * (A β r).toReal ^ 2)
    (hpos : ∀ β r, βc / 2 ≤ β → β < βc → 1 ≤ r → 0 < (A β r).toReal)
    (hmono : ∀ β r s, βc / 2 ≤ β → β < βc → 1 ≤ r → r ≤ s →
      (A β r).toReal ≤ (A β s).toReal)
    (herr : ∀ β r, βc / 2 ≤ β → β < βc → R₁ ≤ r →
      |e β r| ≤ 1 / 8 + C * r ^ (3 * α - d) *
        ((A β r).toReal / (α / β * r ^ α)) ^ 3)
    (hr₀1 : ∀ β, βc / 2 ≤ β → β < βc → 1 ≤ r₀ β)
    (hbdd : ∀ β r, βc / 2 ≤ β → β < βc → r₀ β ≤ r →
      (A β r).toReal ≤ 2 * α / β * r ^ α)
    (hmin : ∀ β b, βc / 2 ≤ β → β < βc → 1 ≤ b →
      (∀ r, b ≤ r → (A β r).toReal ≤ 2 * α / β * r ^ α) → r₀ β ≤ b)
    (hmeet : ∀ r, Tendsto (fun β => A β r) (𝓝[<] βc) (𝓝 (A βc r))) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r, R ≤ r →
      A βc r ≠ ∞ ∧ (A βc r).toReal ≤ 2 * α / βc * r ^ α := by
  refine ⟨bootstrapThreshold α R₁ d C, ?_, ?_⟩
  · rw [bootstrapThreshold]
    exact le_max_left 1 _
  · intro r hr
    have hτ1 : 1 ≤ bootstrapThreshold α R₁ d C := by
      rw [bootstrapThreshold]
      exact le_max_left 1 _
    have hr1 : 1 ≤ r := le_trans hτ1 hr
    have hstep : ∀ β, βc / 2 ≤ β → β < βc →
        (A β r).toReal ≤ 2 * α / β * r ^ α := by
      intro β hβlo hβhi
      have hβpos : 0 < β := by linarith
      have hτ := bootstrap_perturbed (F := fun s => (A β s).toReal)
        (F' := F' β) (e := e β) (R₁ := R₁) hα hβpos hC hγ hR₁
        (fun s hs => hderiv β s hβlo hβhi hs)
        (fun s hs => hODE β s hβlo hβhi hs)
        (fun s hs => hpos β s hβlo hβhi hs)
        (fun s t hs hst => hmono β s t hβlo hβhi hs hst)
        (fun s hs => herr β s hβlo hβhi hs) (hr₀1 β hβlo hβhi)
        (fun s hs => hbdd β s hβlo hβhi hs)
        (fun b hb1 hb2 => hmin β b hβlo hβhi hb1 hb2)
      exact hbdd β r hβlo hβhi (le_trans hτ hr)
    have hlimR : Tendsto (fun β : ℝ => 2 * α / β * r ^ α) (𝓝[<] βc)
        (𝓝 (2 * α / βc * r ^ α)) := by
      have h1 : Tendsto (fun β : ℝ => β⁻¹) (𝓝[<] βc) (𝓝 βc⁻¹) :=
        (tendsto_inv₀ hβc.ne').mono_left nhdsWithin_le_nhds
      have h2 := h1.const_mul (2 * α * r ^ α)
      have h3 : (2 * α * r ^ α) * βc⁻¹ = 2 * α / βc * r ^ α := by
        field_simp
      rw [h3] at h2
      simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h2
    have hcritnonneg : 0 ≤ 2 * α / βc * r ^ α := by
      have hrpos : 0 < r := zero_lt_one.trans_le hr1
      positivity
    refine finite_and_toReal_le_of_tendsto_left_of_bound hcritnonneg
      (hmeet r) hlimR ?_
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds
        (eventually_gt_nhds (show βc / 2 < βc by linarith))] with β hβhi hβlo
    have hβlt : β < βc := hβhi
    have hβge : βc / 2 ≤ β := hβlo.le
    have hβpos : 0 < β := by linarith
    rw [← ENNReal.ofReal_toReal (hfin β r hβge hβlt)]
    exact ENNReal.ofReal_le_ofReal (hstep β hβge hβlt)

/-- **The printed constant in the second estimate of Lemma I.4.9.** The
immediate use of the factor-`2` first-moment estimate would give the weaker
constant `24` before accounting for the lattice-ball defect, not `16`. Once
the first-moment asymptotic is available, the ratio may instead be bounded by
`4/3`; a ball lower bound `b r ≥ r^d / 2` then yields
`3 * 2 * (4/3)^3 = 128/9 < 16`.

The required asymptotic is noncircular: the weaker polynomial estimate already
suffices for logarithmic integrability, and that is the input used to derive
the asymptotic. This theorem isolates only the final constant bookkeeping;
`E` and `b` represent the source's `E₁` and `|B_r|`. -/
theorem lemma_I_4_9_error_constant_of_asymptotic
    {α βc d r₀ : ℝ} {F E b : ℝ → ℝ}
    (hα : 0 < α) (hβc : 0 < βc) (hr₀ : 0 < r₀)
    (hball : ∀ r, r₀ ≤ r → (1 / 2 : ℝ) * r ^ d ≤ b r)
    (hFpos : ∀ r, r₀ ≤ r → 0 < F r)
    (hE : ∀ r, r₀ ≤ r → E r ≤ 3 * F r ^ 3 / b r)
    (hasym : Tendsto (fun r => F r / (α / βc * r ^ α)) atTop (𝓝 1)) :
    ∃ R : ℝ, r₀ ≤ R ∧ ∀ r, R ≤ r →
      E r ≤ 16 * α ^ 3 / βc ^ 3 * r ^ (3 * α - d) := by
  have hratio : ∀ᶠ r in atTop, F r / (α / βc * r ^ α) < 4 / 3 :=
    hasym (Iio_mem_nhds (by norm_num))
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 hratio
  refine ⟨max r₀ R₁, le_max_left _ _, fun r hr => ?_⟩
  have hr₀r : r₀ ≤ r := (le_max_left r₀ R₁).trans hr
  have hrpos : 0 < r := hr₀.trans_le hr₀r
  have hratio_r : F r / (α / βc * r ^ α) < 4 / 3 :=
    hR₁ r ((le_max_right r₀ R₁).trans hr)
  have hratio_nonneg : 0 ≤ F r / (α / βc * r ^ α) := by
    exact (div_pos (hFpos r hr₀r) (by positivity)).le
  have hcube : (F r / (α / βc * r ^ α)) ^ 3 ≤ (4 / 3 : ℝ) ^ 3 := by
    exact pow_le_pow_left₀ hratio_nonneg hratio_r.le 3
  have hmain := tree_graph_error_bound (E1 := E r) (A := F r) (b := b r)
    hα hβc (by norm_num : (0 : ℝ) < 1 / 2) hrpos (hFpos r hr₀r)
    (hball r hr₀r) (hE r hr₀r)
  have hcoef_nonneg : 0 ≤ (3 / (1 / 2 : ℝ)) * (α / βc) ^ 3 *
      r ^ (3 * α - d) := by positivity
  calc
    E r ≤ (3 / (1 / 2 : ℝ)) * (α / βc) ^ 3 * r ^ (3 * α - d) *
        (F r / (α / βc * r ^ α)) ^ 3 := hmain
    _ ≤ (3 / (1 / 2 : ℝ)) * (α / βc) ^ 3 * r ^ (3 * α - d) *
        (4 / 3 : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hcube hcoef_nonneg
    _ ≤ 16 * α ^ 3 / βc ^ 3 * r ^ (3 * α - d) := by
      have hpow_nonneg : 0 ≤ r ^ (3 * α - d) := Real.rpow_nonneg hrpos.le _
      have hcoef : (3 / (1 / 2 : ℝ)) * (α / βc) ^ 3 * (4 / 3 : ℝ) ^ 3 ≤
          16 * α ^ 3 / βc ^ 3 := by
        field_simp
        nlinarith [pow_pos hα 3, pow_pos hβc 3]
      calc
        (3 / (1 / 2 : ℝ)) * (α / βc) ^ 3 * r ^ (3 * α - d) *
            (4 / 3 : ℝ) ^ 3 =
            ((3 / (1 / 2 : ℝ)) * (α / βc) ^ 3 * (4 / 3 : ℝ) ^ 3) *
              r ^ (3 * α - d) := by ring
        _ ≤ (16 * α ^ 3 / βc ^ 3) * r ^ (3 * α - d) :=
          mul_le_mul_of_nonneg_right hcoef hpow_nonneg
        _ = 16 * α ^ 3 / βc ^ 3 * r ^ (3 * α - d) := rfl

/-- **Noncircular derivation of the printed error constant from the a-priori
first-moment estimate.** The factor-`2` estimate first gives an error bound with
constant `48 α³/βc³`. Lemma I.4.13 only needs its negative power, after which
`first_moment_asymptotic_at_critical` gives the first-moment asymptotic. The
previous theorem upgrades the constant to `16`.

The ODE, critical divergence, radial error regularity and factor-`2` estimate
remain explicit analytic inputs. This theorem neither proves the model's ODE
nor manufactures subcritical sharpness. -/
theorem lemma_I_4_9_error_constant_of_apriori
    {α βc d r₀ : ℝ} {F F' E0 E1 b : ℝ → ℝ}
    (hα : 0 < α) (hβc : 0 < βc) (hγ : 0 < d - 3 * α) (hr₀ : 0 < r₀)
    (hball : ∀ r, r₀ ≤ r → (1 / 2 : ℝ) * r ^ d ≤ b r)
    (hFpos : ∀ r, r₀ ≤ r → 0 < F r)
    (hFtwo : ∀ r, r₀ ≤ r → F r ≤ 2 * α / βc * r ^ α)
    (hE : ∀ r, r₀ ≤ r → E1 r ≤ 3 * F r ^ 3 / b r)
    (hEnonneg : ∀ r, r₀ ≤ r → 0 ≤ E1 r)
    (hderiv : ∀ r, r₀ ≤ r → HasDerivAt F (F' r) r)
    (hinf : Tendsto F atTop atTop)
    (hODE : ∀ r, r₀ ≤ r → F' r =
      (1 - (1 - (1 - E0 r) * (1 - E1 r))) * βc * r ^ (-α - 1) * F r ^ 2)
    (hE0 : Tendsto E0 atTop (𝓝 0))
    (hE0b : ∀ r, r₀ ≤ r → |E0 r| ≤ 1 / 8)
    (hmeas : Measurable (fun r => 1 - (1 - E0 r) * (1 - E1 r))) :
    ∃ R : ℝ, r₀ ≤ R ∧
      (∀ r, R ≤ r → E1 r ≤ 16 * α ^ 3 / βc ^ 3 * r ^ (3 * α - d)) ∧
      Tendsto (fun r => F r / (α / βc * r ^ α)) atTop (𝓝 1) := by
  have hweak : ∀ r, r₀ ≤ r → 0 ≤ E1 r ∧
      E1 r ≤ (48 * α ^ 3 / βc ^ 3) * r ^ (3 * α - d) := by
    intro r hr
    have hrpos : 0 < r := hr₀.trans_le hr
    have hratio_nonneg : 0 ≤ F r / (α / βc * r ^ α) := by
      exact (div_pos (hFpos r hr) (by positivity)).le
    have hratio : F r / (α / βc * r ^ α) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      convert hFtwo r hr using 1; ring
    have hcube : (F r / (α / βc * r ^ α)) ^ 3 ≤ (2 : ℝ) ^ 3 :=
      pow_le_pow_left₀ hratio_nonneg hratio 3
    have hmain := tree_graph_error_bound (E1 := E1 r) (A := F r) (b := b r)
      hα hβc (by norm_num : (0 : ℝ) < 1 / 2) hrpos (hFpos r hr)
      (hball r hr) (hE r hr)
    refine ⟨hEnonneg r hr, hmain.trans ?_⟩
    calc
      (3 / (1 / 2 : ℝ)) * (α / βc) ^ 3 * r ^ (3 * α - d) *
          (F r / (α / βc * r ^ α)) ^ 3 ≤
          (3 / (1 / 2 : ℝ)) * (α / βc) ^ 3 * r ^ (3 * α - d) *
            (2 : ℝ) ^ 3 := by
        apply mul_le_mul_of_nonneg_left hcube
        positivity
      _ = (48 * α ^ 3 / βc ^ 3) * r ^ (3 * α - d) := by
        field_simp
        ring
  have hc : 0 ≤ 48 * α ^ 3 / βc ^ 3 := by positivity
  have hasym : Tendsto (fun r => F r / (α / βc * r ^ α)) atTop (𝓝 1) :=
    first_moment_asymptotic_at_critical hα hβc hγ hc hr₀ hderiv hFpos hinf
      hODE hE0 hE0b hweak hmeas
  obtain ⟨R, hR, herror⟩ := lemma_I_4_9_error_constant_of_asymptotic hα hβc hr₀
    hball hFpos hE hasym
  exact ⟨R, hR, herror, hasym⟩

end PercLib.CriticalLRP.VolumeMoments.FirstMoment

#print axioms PercLib.CriticalLRP.VolumeMoments.FirstMoment.le_of_tendsto_left_ennreal
#print axioms PercLib.CriticalLRP.VolumeMoments.FirstMoment.finite_and_toReal_le_of_tendsto_left
#print axioms
  PercLib.CriticalLRP.VolumeMoments.FirstMoment.finite_and_toReal_le_of_tendsto_left_of_bound
#print axioms
  PercLib.CriticalLRP.VolumeMoments.FirstMoment.first_moment_bound_all_beta_ennreal
#print axioms
  PercLib.CriticalLRP.VolumeMoments.FirstMoment.lemma_I_4_9_error_constant_of_asymptotic
#print axioms
  PercLib.CriticalLRP.VolumeMoments.FirstMoment.lemma_I_4_9_error_constant_of_apriori


namespace PercLib.CriticalLRP.VolumeMoments.FirstMoment

/-- Corner-safe form of `bootstrap_perturbed`: compact absolute continuity and the ODE
almost everywhere replace the false everywhere-differentiability requirement at cutoff
corners. The same explicit threshold and all perturbation constants are retained. -/
theorem bootstrap_perturbed_ae
    {α β d C R₁ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hC : 0 < C) (hγ : 0 < d - 3 * α)
    (hR₁ : 0 ≤ R₁)
    {F e : ℝ → ℝ}
    (hac : ∀ R, 1 ≤ R → AbsolutelyContinuousOnInterval F 1 R)
    (hae : ∀ᵐ r ∂(MeasureTheory.volume.restrict (Set.Ici 1)),
      HasDerivAt F ((1 - e r) * β * r ^ (-α - 1) * (F r) ^ 2) r)
    (hemeas : Measurable e)
    (hpos : ∀ r, 1 ≤ r → 0 < F r)
    (hmono : ∀ r s, 1 ≤ r → r ≤ s → F r ≤ F s)
    (herr : ∀ r, R₁ ≤ r → |e r| ≤ 1 / 8 + C * r ^ (3 * α - d) *
      (F r / (α / β * r ^ α)) ^ 3)
    {r₀ : ℝ} (hr₀ : 1 ≤ r₀) (hbdd : ∀ r, r₀ ≤ r → F r ≤ 2 * α / β * r ^ α)
    (hmin : ∀ b, 1 ≤ b → (∀ r, b ≤ r → F r ≤ 2 * α / β * r ^ α) → r₀ ≤ b) :
    r₀ ≤ bootstrapThreshold α R₁ d C := by
  rw [bootstrapThreshold]
  set A1 : ℝ := R₁ * (128 * C) ^ (-(1 / (3 * α))) with hA1def
  set A2 : ℝ := R₁ ^ (d / (3 * α)) * (128 * C) ^ (-(1 / (3 * α))) with hA2def
  set A3 : ℝ := (128 * C) ^ (1 / (d - 3 * α)) with hA3def
  set A4 : ℝ := (128 * C) ^ (-(1 / (3 * α))) with hA4def
  set R : ℝ := max 1 (max A1 (max A2 (max A3 A4))) with hRdef
  have hdpos : 0 < d := by linarith
  have hPpos : 0 < 128 * C := by positivity
  by_contra hcon
  rw [not_le] at hcon
  have hlt : R < r₀ := hcon
  -- the five consequences of `r₀ > R`
  have hA1le : A1 ≤ R := by
    rw [hRdef]
    exact le_trans (le_max_left A1 _) (le_max_right 1 _)
  have hA2le : A2 ≤ R := by
    rw [hRdef]
    exact le_trans (le_max_left A2 _) (le_trans (le_max_right A1 _) (le_max_right 1 _))
  have hA3le : A3 ≤ R := by
    rw [hRdef]
    exact le_trans (le_max_left A3 A4)
      (le_trans (le_max_right A2 _) (le_trans (le_max_right A1 _) (le_max_right 1 _)))
  have hA4le : A4 ≤ R := by
    rw [hRdef]
    exact le_trans (le_max_right A3 A4)
      (le_trans (le_max_right A2 _) (le_trans (le_max_right A1 _) (le_max_right 1 _)))
  have h1le : (1:ℝ) ≤ R := by rw [hRdef]; exact le_max_left _ _
  have hR1 : A4 < r₀ := lt_of_le_of_lt hA4le hlt
  have hR2 : A1 < r₀ := lt_of_le_of_lt hA1le hlt
  have hR3 : A2 < r₀ := lt_of_le_of_lt hA2le hlt
  have hR4 : A3 < r₀ := lt_of_le_of_lt hA3le hlt
  have hr₀pos : 0 < r₀ := lt_of_lt_of_le zero_lt_one hr₀
  set P : ℝ := 128 * C with hPdef
  have hPpos' : 0 < P := by rw [hPdef]; exact hPpos
  -- keep the numeric lemmas in the `P` form
  have hR1' : P ^ (-(1 / (3 * α))) < r₀ := hR1
  have hR3' : R₁ ^ (d / (3 * α)) * P ^ (-(1 / (3 * α))) < r₀ := hR3
  have hR4' : P ^ (1 / (d - 3 * α)) < r₀ := hR4
  set r : ℝ := P ^ (1 / d) * r₀ ^ (3 * α / d) with hrdef
  have hr1 : 1 ≤ r := one_le_threshold hPpos' hα hdpos hR1'
  have hrR₁ : R₁ ≤ r := R₁_le_threshold hPpos' hα hdpos hR₁ hR3'
  have hrlt : r < r₀ := threshold_lt_self hPpos' hr₀pos hα hγ hR4'
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hrd : r ^ d = P * r₀ ^ (3 * α) := rpow_div_pow hPpos' hr₀pos hdpos
  -- the a priori bound with `max s r₀`
  have hFa : ∀ s, 1 ≤ s → F s ≤ (2 * α / β) * (max s r₀) ^ α := by
    intro s hs
    rcases le_total r₀ s with h | h
    · rw [max_eq_left h]; exact hbdd s h
    · rw [max_eq_right h]
      calc F s ≤ F r₀ := hmono s r₀ hs h
        _ ≤ 2 * α / β * r₀ ^ α := hbdd r₀ le_rfl
  -- the crucial smallness of the error on `[r, ∞)`
  have herr14 : ∀ s, r ≤ s → |e s| ≤ 1 / 4 := by
    intro s hrs
    have hs1 : 1 ≤ s := le_trans hr1 hrs
    have hsR₁ : R₁ ≤ s := le_trans hrR₁ hrs
    have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs1
    have hcube : (F s / (α / β * s ^ α)) ^ 3 ≤ 8 * (((max s r₀) / s) ^ (3 * α)) := by
      have hspos : 0 < s ^ α := Real.rpow_pos_of_pos hs0 α
      have hratio : F s / (α / β * s ^ α) ≤ 2 * (((max s r₀) / s) ^ α) := by
        rw [div_le_iff₀ (by positivity)]
        calc F s ≤ (2 * α / β) * ((max s r₀) ^ α) := hFa s hs1
          _ = 2 * (((max s r₀) / s) ^ α) * (α / β * s ^ α) := by
              rw [Real.div_rpow (by positivity) hs0.le]
              field_simp
      have hnonneg : 0 ≤ F s / (α / β * s ^ α) :=
        le_of_lt (div_pos (hpos s hs1) (by positivity))
      calc (F s / (α / β * s ^ α)) ^ 3 ≤ (2 * (((max s r₀) / s) ^ α)) ^ 3 :=
            pow_le_pow_left₀ hnonneg hratio 3
        _ = 8 * (((max s r₀) / s) ^ (3 * α)) := by
            rw [mul_pow, rpow_cube_of_pos (by positivity) (α)]
            norm_num
    have hstep : C * s ^ (3 * α - d) * (F s / (α / β * s ^ α)) ^ 3
        ≤ 8 * C * ((max s r₀) ^ (3 * α)) * s ^ (-d) := by
      have hA : (0:ℝ) ≤ C * s ^ (3 * α - d) :=
        mul_nonneg hC.le (Real.rpow_nonneg hs0.le _)
      have h1 : C * s ^ (3 * α - d) * (F s / (α / β * s ^ α)) ^ 3
          ≤ C * s ^ (3 * α - d) * (8 * (((max s r₀) / s) ^ (3 * α))) :=
        mul_le_mul_of_nonneg_left hcube hA
      have h2 : C * s ^ (3 * α - d) * (8 * (((max s r₀) / s) ^ (3 * α)))
          = 8 * C * ((max s r₀) ^ (3 * α)) * s ^ (-d) := by
        have hsplit : ((max s r₀) / s) ^ (3 * α)
            = (max s r₀) ^ (3 * α) * (s ^ (3 * α))⁻¹ := by
          rw [Real.div_rpow (by positivity) hs0.le, div_eq_mul_inv]
        have h3 : s ^ (3 * α - d) * (s ^ (3 * α))⁻¹ = s ^ (-d) := by
          rw [← Real.rpow_neg hs0.le, rpow_mul_absorb hs0 α d]
        rw [hsplit]
        calc C * s ^ (3 * α - d) * (8 * ((max s r₀) ^ (3 * α) * (s ^ (3 * α))⁻¹))
            = 8 * C * (max s r₀) ^ (3 * α) * (s ^ (3 * α - d) * (s ^ (3 * α))⁻¹) := by ring
          _ = 8 * C * (max s r₀) ^ (3 * α) * s ^ (-d) := by rw [h3]
      linarith [h1, le_of_eq h2]
    have hmax : ((max s r₀) ^ (3 * α)) * s ^ (-d) ≤ (r₀ ^ (3 * α)) * r ^ (-d) := by
      rcases le_total r₀ s with h | h
      · rw [max_eq_left h]
        have h1 : s ^ (3 * α - d) ≤ r₀ ^ (3 * α - d) :=
          Real.rpow_le_rpow_of_nonpos hr₀pos h (by linarith)
        have h2 : s ^ (3 * α - d) = s ^ (3 * α) * s ^ (-d) := by
          rw [← Real.rpow_add hs0]; ring_nf
        have hratio : 1 ≤ r₀ ^ d * r ^ (-d) := by
          rw [Real.rpow_neg hrpos.le, ← div_eq_mul_inv, ← Real.div_rpow hr₀pos.le hrpos.le]
          rw [← Real.one_rpow d]
          exact Real.rpow_le_rpow zero_le_one (le_of_lt ((one_lt_div hrpos).2 hrlt)) hdpos.le
        have h3 : r₀ ^ (3 * α - d) ≤ r₀ ^ (3 * α) * r ^ (-d) := by
          calc r₀ ^ (3 * α - d) = r₀ ^ (3 * α - d) * 1 := by ring
            _ ≤ r₀ ^ (3 * α - d) * (r₀ ^ d * r ^ (-d)) :=
                mul_le_mul_of_nonneg_left hratio (Real.rpow_nonneg hr₀pos.le _)
            _ = r₀ ^ (3 * α) * r ^ (-d) := by
                rw [← mul_assoc, ← Real.rpow_add hr₀pos, show 3 * α - d + d = 3 * α by ring]
        linarith [h1, h2, h3]
      · rw [max_eq_right h]
        have h4 : s ^ (-d) ≤ r ^ (-d) := Real.rpow_le_rpow_of_nonpos hrpos hrs (by linarith)
        have h5 : 0 ≤ r₀ ^ (3 * α) := Real.rpow_nonneg hr₀pos.le _
        exact mul_le_mul_of_nonneg_left h4 h5
    have hfinal : 8 * C * ((max s r₀) ^ (3 * α)) * s ^ (-d)
        ≤ 8 * C * (r₀ ^ (3 * α)) * r ^ (-d) := by
      have h8 : 0 ≤ 8 * C := by positivity
      nlinarith [hmax, h8]
    have hrpow2 : 8 * C * (r₀ ^ (3 * α)) * r ^ (-d) = 1 / 16 := by
      rw [Real.rpow_neg hrpos.le, hrd]
      have hPr : 0 < P * r₀ ^ (3 * α) := by positivity
      have hPval : P = 128 * C := hPdef
      field_simp
      nlinarith [hPr]
    have hbase := herr s hsR₁
    linarith [hbase, hstep, hfinal, hrpow2]
  have hadm : ∀ s, r ≤ s → F s ≤ (2 * α / β) * s ^ α := by
    intro s hs
    have hs1 : 1 ≤ s := le_trans hr1 hs
    have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs1
    let h : ℝ → ℝ := fun x => (4 * e x - 1) / 3
    have hac_r : ∀ R, r ≤ R → AbsolutelyContinuousOnInterval F r R := by
      intro R hR
      refine (hac R (le_trans hr1 hR)).mono ?_
      rw [Set.uIcc_of_le (le_trans hr1 hR), Set.uIcc_of_le hR]
      exact Set.Icc_subset_Icc hr1 le_rfl
    have hae_r : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ici r)),
        HasDerivAt F ((3 / 4 * β) * (1 - h x) * x ^ (-α - 1) * (F x) ^ 2) x := by
      have hae' : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
          x ∈ Set.Ici 1 → HasDerivAt F ((1 - e x) * β * x ^ (-α - 1) * (F x) ^ 2) x :=
        (MeasureTheory.ae_restrict_iff' measurableSet_Ici).1 hae
      refine (MeasureTheory.ae_restrict_iff' measurableSet_Ici).2 ?_
      filter_upwards [hae'] with x hx hxr
      have hx1 : 1 ≤ x := le_trans hr1 hxr
      have hderiv := hx hx1
      have hval : (3 / 4 * β) * (1 - h x) * x ^ (-α - 1) * (F x) ^ 2 =
          (1 - e x) * β * x ^ (-α - 1) * (F x) ^ 2 := by
        dsimp [h]
        ring
      rwa [hval]
    have hhmeas : Measurable h := by
      exact Measurable.div_const (Measurable.sub (Measurable.mul measurable_const hemeas)
        measurable_const) 3
    have hhC : ∀ x, r ≤ x → |h x| ≤ 2 / 3 := by
      intro x hx
      have he := abs_le.1 (herr14 x hx)
      rw [abs_le]
      constructor <;> dsimp [h] <;> linarith [he.1, he.2]
    have hhneg : ∀ x, r ≤ x → h x ≤ 0 := by
      intro x hx
      have he := abs_le.1 (herr14 x hx)
      dsimp [h]
      linarith [he.2]
    have hmain := CornerSafe.lemma_I_4_5_one_ae
      (f := F) (h := h) (A := 3 / 4 * β) (α := α) (r₀ := r) (C := 2 / 3)
      (by positivity) hα hrpos hac_r
      (fun x hx => hpos x (le_trans hr1 hx)) hae_r hhmeas hhC hhneg s hs
    have hcoef : α / (3 / 4 * β) = 4 * α / (3 * β) := by field_simp
    rw [hcoef] at hmain
    have hle2 : 4 * α / (3 * β) ≤ 2 * α / β := by
      have h3β : (0 : ℝ) < 3 * β := by positivity
      rw [div_le_iff₀ h3β]
      have h6 : 2 * α / β * (3 * β) = 6 * α := by
        field_simp
        ring
      rw [h6]
      linarith [hα]
    have hspos : 0 < s ^ α := Real.rpow_pos_of_pos hs0 α
    nlinarith [hmain, hle2, hspos]
  have hlast := hmin r hr1 hadm
  linarith


#print axioms PercLib.CriticalLRP.VolumeMoments.FirstMoment.bootstrap_perturbed_ae

end PercLib.CriticalLRP.VolumeMoments.FirstMoment


namespace PercLib.CriticalLRP.VolumeMoments.FirstMoment

/-- Uniform subcritical bootstrap with an extended-real critical endpoint and the
source-correct almost-everywhere radial ODE. No differentiability is asserted at an
attained cutoff radius, and no finiteness is assumed at the critical endpoint. -/
theorem first_moment_bound_all_beta_ennreal_ae
    {α d C βc R₁ : ℝ} (hα : 0 < α) (hβc : 0 < βc) (hC : 0 < C)
    (hγ : 0 < d - 3 * α) (hR₁ : 0 ≤ R₁)
    {A : ℝ → ℝ → ℝ≥0∞} {e : ℝ → ℝ → ℝ} {r₀ : ℝ → ℝ}
    (hfin : ∀ β r, βc / 2 ≤ β → β < βc → A β r ≠ ∞)
    (hac : ∀ β R, βc / 2 ≤ β → β < βc → 1 ≤ R →
      AbsolutelyContinuousOnInterval (fun s => (A β s).toReal) 1 R)
    (hae : ∀ β, βc / 2 ≤ β → β < βc →
      ∀ᵐ r ∂(MeasureTheory.volume.restrict (Set.Ici 1)),
        HasDerivAt (fun s => (A β s).toReal)
          ((1 - e β r) * β * r ^ (-α - 1) * (A β r).toReal ^ 2) r)
    (hemeas : ∀ β, βc / 2 ≤ β → β < βc → Measurable (e β))
    (hpos : ∀ β r, βc / 2 ≤ β → β < βc → 1 ≤ r → 0 < (A β r).toReal)
    (hmono : ∀ β r s, βc / 2 ≤ β → β < βc → 1 ≤ r → r ≤ s →
      (A β r).toReal ≤ (A β s).toReal)
    (herr : ∀ β r, βc / 2 ≤ β → β < βc → R₁ ≤ r →
      |e β r| ≤ 1 / 8 + C * r ^ (3 * α - d) *
        ((A β r).toReal / (α / β * r ^ α)) ^ 3)
    (hr₀1 : ∀ β, βc / 2 ≤ β → β < βc → 1 ≤ r₀ β)
    (hbdd : ∀ β r, βc / 2 ≤ β → β < βc → r₀ β ≤ r →
      (A β r).toReal ≤ 2 * α / β * r ^ α)
    (hmin : ∀ β b, βc / 2 ≤ β → β < βc → 1 ≤ b →
      (∀ r, b ≤ r → (A β r).toReal ≤ 2 * α / β * r ^ α) → r₀ β ≤ b)
    (hmeet : ∀ r, Tendsto (fun β => A β r) (𝓝[<] βc) (𝓝 (A βc r))) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r, R ≤ r →
      A βc r ≠ ∞ ∧ (A βc r).toReal ≤ 2 * α / βc * r ^ α := by
  refine ⟨bootstrapThreshold α R₁ d C, ?_, ?_⟩
  · rw [bootstrapThreshold]
    exact le_max_left 1 _
  · intro r hr
    have hτ1 : 1 ≤ bootstrapThreshold α R₁ d C := by
      rw [bootstrapThreshold]
      exact le_max_left 1 _
    have hr1 : 1 ≤ r := le_trans hτ1 hr
    have hstep : ∀ β, βc / 2 ≤ β → β < βc →
        (A β r).toReal ≤ 2 * α / β * r ^ α := by
      intro β hβlo hβhi
      have hβpos : 0 < β := by linarith
      have hτ := bootstrap_perturbed_ae (F := fun s => (A β s).toReal)
        (e := e β) (R₁ := R₁) hα hβpos hC hγ hR₁
        (fun R hR => hac β R hβlo hβhi hR)
        (hae β hβlo hβhi) (hemeas β hβlo hβhi)
        (fun s hs => hpos β s hβlo hβhi hs)
        (fun s t hs hst => hmono β s t hβlo hβhi hs hst)
        (fun s hs => herr β s hβlo hβhi hs) (hr₀1 β hβlo hβhi)
        (fun s hs => hbdd β s hβlo hβhi hs)
        (fun b hb1 hb2 => hmin β b hβlo hβhi hb1 hb2)
      exact hbdd β r hβlo hβhi (le_trans hτ hr)
    have hlimR : Tendsto (fun β : ℝ => 2 * α / β * r ^ α) (𝓝[<] βc)
        (𝓝 (2 * α / βc * r ^ α)) := by
      have h1 : Tendsto (fun β : ℝ => β⁻¹) (𝓝[<] βc) (𝓝 βc⁻¹) :=
        (tendsto_inv₀ hβc.ne').mono_left nhdsWithin_le_nhds
      have h2 := h1.const_mul (2 * α * r ^ α)
      have h3 : (2 * α * r ^ α) * βc⁻¹ = 2 * α / βc * r ^ α := by
        field_simp
      rw [h3] at h2
      simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h2
    have hcritnonneg : 0 ≤ 2 * α / βc * r ^ α := by
      have hrpos : 0 < r := zero_lt_one.trans_le hr1
      positivity
    refine finite_and_toReal_le_of_tendsto_left_of_bound hcritnonneg
      (hmeet r) hlimR ?_
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds
        (eventually_gt_nhds (show βc / 2 < βc by linarith))] with β hβhi hβlo
    have hβlt : β < βc := hβhi
    have hβge : βc / 2 ≤ β := hβlo.le
    have hβpos : 0 < β := by linarith
    rw [← ENNReal.ofReal_toReal (hfin β r hβge hβlt)]
    exact ENNReal.ofReal_le_ofReal (hstep β hβge hβlt)


#print axioms PercLib.CriticalLRP.VolumeMoments.FirstMoment.first_moment_bound_all_beta_ennreal_ae

end PercLib.CriticalLRP.VolumeMoments.FirstMoment


namespace PercLib.CriticalLRP.VolumeMoments.FirstMoment

/-- The noncircular `factor 2 → 48 → asymptotic → 16` chain with compact absolute
continuity and an a.e. ODE. This is the corner-safe form of
`lemma_I_4_9_error_constant_of_apriori`. -/
theorem lemma_I_4_9_error_constant_of_apriori_ae
    {α βc d r₀ : ℝ} {F E0 E1 b : ℝ → ℝ}
    (hα : 0 < α) (hβc : 0 < βc) (hγ : 0 < d - 3 * α) (hr₀ : 0 < r₀)
    (hball : ∀ r, r₀ ≤ r → (1 / 2 : ℝ) * r ^ d ≤ b r)
    (hFpos : ∀ r, r₀ ≤ r → 0 < F r)
    (hFtwo : ∀ r, r₀ ≤ r → F r ≤ 2 * α / βc * r ^ α)
    (hE : ∀ r, r₀ ≤ r → E1 r ≤ 3 * F r ^ 3 / b r)
    (hEnonneg : ∀ r, r₀ ≤ r → 0 ≤ E1 r)
    (hac : ∀ R, r₀ ≤ R → AbsolutelyContinuousOnInterval F r₀ R)
    (hinf : Tendsto F atTop atTop)
    (hae : ∀ᵐ r ∂(MeasureTheory.volume.restrict (Set.Ici r₀)),
      HasDerivAt F ((1 - (1 - (1 - E0 r) * (1 - E1 r))) * βc *
        r ^ (-α - 1) * F r ^ 2) r)
    (hE0 : Tendsto E0 atTop (𝓝 0))
    (hE0b : ∀ r, r₀ ≤ r → |E0 r| ≤ 1 / 8)
    (hE0meas : Measurable E0) (hE1meas : Measurable E1) :
    ∃ R : ℝ, r₀ ≤ R ∧
      (∀ r, R ≤ r → E1 r ≤ 16 * α ^ 3 / βc ^ 3 * r ^ (3 * α - d)) ∧
      Tendsto (fun r => F r / (α / βc * r ^ α)) atTop (𝓝 1) := by
  have hweak : ∀ r, r₀ ≤ r → 0 ≤ E1 r ∧
      E1 r ≤ (48 * α ^ 3 / βc ^ 3) * r ^ (3 * α - d) := by
    intro r hr
    have hrpos : 0 < r := hr₀.trans_le hr
    have hratio_nonneg : 0 ≤ F r / (α / βc * r ^ α) := by
      exact (div_pos (hFpos r hr) (by positivity)).le
    have hratio : F r / (α / βc * r ^ α) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      convert hFtwo r hr using 1; ring
    have hcube : (F r / (α / βc * r ^ α)) ^ 3 ≤ (2 : ℝ) ^ 3 :=
      pow_le_pow_left₀ hratio_nonneg hratio 3
    have hmain := tree_graph_error_bound (E1 := E1 r) (A := F r) (b := b r)
      hα hβc (by norm_num : (0 : ℝ) < 1 / 2) hrpos (hFpos r hr)
      (hball r hr) (hE r hr)
    refine ⟨hEnonneg r hr, hmain.trans ?_⟩
    calc
      (3 / (1 / 2 : ℝ)) * (α / βc) ^ 3 * r ^ (3 * α - d) *
          (F r / (α / βc * r ^ α)) ^ 3 ≤
          (3 / (1 / 2 : ℝ)) * (α / βc) ^ 3 * r ^ (3 * α - d) *
            (2 : ℝ) ^ 3 := by
        apply mul_le_mul_of_nonneg_left hcube
        positivity
      _ = (48 * α ^ 3 / βc ^ 3) * r ^ (3 * α - d) := by
        field_simp
        ring
  have hc : 0 ≤ 48 * α ^ 3 / βc ^ 3 := by positivity
  have hE1tend : Tendsto E1 atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (show Tendsto (fun r : ℝ => (48 * α ^ 3 / βc ^ 3) *
      r ^ (3 * α - d)) atTop (𝓝 0) by
        have hh := (tendsto_rpow_neg_atTop (show 0 < d - 3 * α by linarith)).const_mul
          (48 * α ^ 3 / βc ^ 3)
        simpa only [show 3 * α - d = -(d - 3 * α) by ring, mul_zero] using hh)
    · filter_upwards [eventually_ge_atTop r₀] with r hr
      exact (hweak r hr).1
    · filter_upwards [eventually_ge_atTop r₀] with r hr
      exact (hweak r hr).2
  let h : ℝ → ℝ := fun r => 1 - (1 - E0 r) * (1 - E1 r)
  have hh0 : Tendsto h atTop (𝓝 0) := CornerSafe.tendsto_one_sub_mul hE0 hE1tend
  have hhmeas : Measurable h := by
    exact measurable_const.sub ((measurable_const.sub hE0meas).mul
      (measurable_const.sub hE1meas))
  have hhb : ∀ r, r₀ ≤ r → |h r| ≤
      1 / 8 + (9 / 8) * ((48 * α ^ 3 / βc ^ 3) * r₀ ^ (3 * α - d)) := by
    intro r hr
    have hdec := error_decomp (hE0b r hr) (hEnonneg r hr)
    have hpow : r ^ (3 * α - d) ≤ r₀ ^ (3 * α - d) :=
      Real.rpow_le_rpow_of_nonpos hr₀ hr (by linarith)
    have hcoef : 0 ≤ 48 * α ^ 3 / βc ^ 3 := by positivity
    have hbound := (hweak r hr).2
    change |1 - (1 - E0 r) * (1 - E1 r)| ≤ _ at hdec
    dsimp [h]
    have hconst : 0 ≤ r₀ ^ (3 * α - d) := Real.rpow_nonneg hr₀.le _
    have hmul : (48 * α ^ 3 / βc ^ 3) * r ^ (3 * α - d) ≤
        (48 * α ^ 3 / βc ^ 3) * r₀ ^ (3 * α - d) :=
      mul_le_mul_of_nonneg_left hpow hcoef
    calc
      |1 - (1 - E0 r) * (1 - E1 r)| ≤ |E0 r| + 9 / 8 * E1 r := hdec
      _ ≤ 1 / 8 + 9 / 8 * ((48 * α ^ 3 / βc ^ 3) * r ^ (3 * α - d)) :=
        add_le_add (hE0b r hr)
          (mul_le_mul_of_nonneg_left hbound (show (0 : ℝ) ≤ 9 / 8 by norm_num))
      _ ≤ 1 / 8 + 9 / 8 * ((48 * α ^ 3 / βc ^ 3) * r₀ ^ (3 * α - d)) :=
        add_le_add (le_refl _)
          (mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ 9 / 8 by norm_num))
  have hae' : ∀ᵐ r ∂(MeasureTheory.volume.restrict (Set.Ici r₀)),
      HasDerivAt F (βc * (1 - h r) * r ^ (-α - 1) * F r ^ 2) r := by
    filter_upwards [hae] with r hr
    convert hr using 1
    dsimp [h]
    ring
  have hasym : Tendsto (fun r => F r / (α / βc * r ^ α)) atTop (𝓝 1) :=
    CornerSafe.first_moment_asymptotic_ae hβc hα hr₀ hac hFpos hinf hae' hhmeas hhb hh0
  obtain ⟨R, hR, herror⟩ := lemma_I_4_9_error_constant_of_asymptotic hα hβc hr₀
    hball hFpos hE hasym
  exact ⟨R, hR, herror, hasym⟩

#print axioms PercLib.CriticalLRP.VolumeMoments.FirstMoment.lemma_I_4_9_error_constant_of_apriori_ae

end PercLib.CriticalLRP.VolumeMoments.FirstMoment


namespace PercLib.CriticalLRP.PowerLawI42

open Filter Set MeasureTheory
open scoped Topology ENNReal NNReal

open PercLib.CriticalLRP.Orchestration

/-- Canonical-model assembly of Lemma I.4.9 from its uniform-subcritical factor-2
estimate. All later steps are proved at the actual critical cutoff law: the I.4.7
cubic defect estimate, compact absolute continuity, the a.e. standardized ODE,
critical divergence, the exact constant `16`, and logarithmic integrability of the
composite error `1 - (1-E₀)(1-E₁)`. -/
theorem sourceModelWitness_lemma_I_4_9_of_apriori
    (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α)
    (h3α : 3 * α < (d : ℝ))
    (hsub : (Witness.sourceModelWitness d hd α hα).SubcriticalFiniteMean)
    (htop : (Witness.sourceModelWitness d hd α hα).uncutMean
      (Witness.sourceModelWitness d hd α hα).betaCrit = ⊤)
    {R₂ : ℝ}
    (hFtwo : ∀ r : ℝ, R₂ ≤ r →
      (Witness.sourceModelWitness d hd α hα).cutMassAt r 0 ≠ ⊤ ∧
        (Witness.sourceModelWitness d hd α hα).cutMassReal r ≤
          2 * α / ((Witness.sourceModelWitness d hd α hα).betaCrit : ℝ) * r ^ α) :
    let M := Witness.sourceModelWitness d hd α hα
    ∃ R : ℝ, 1 ≤ R ∧
      (∀ r : ℝ, R ≤ r → M.cutMassAt r 0 ≠ ⊤ ∧
        M.cutMassReal r ≤ 2 * α / (M.betaCrit : ℝ) * r ^ α) ∧
      (∀ r : ℝ, R ≤ r → PivotFlux.cutE1 M r ≤
        16 * α ^ 3 / (M.betaCrit : ℝ) ^ 3 * r ^ (3 * α - (d : ℝ))) ∧
      Analysis.IsLogErrorFunction (I420Case3.cutError M) ∧
      Tendsto (fun r : ℝ => M.cutMassReal r / (α / (M.betaCrit : ℝ) * r ^ α))
        atTop (𝓝 1) := by
  let M := Witness.sourceModelWitness d hd α hα
  change ∃ R : ℝ, 1 ≤ R ∧
    (∀ r : ℝ, R ≤ r → M.cutMassAt r 0 ≠ ⊤ ∧
      M.cutMassReal r ≤ 2 * α / (M.betaCrit : ℝ) * r ^ α) ∧
    (∀ r : ℝ, R ≤ r → PivotFlux.cutE1 M r ≤
      16 * α ^ 3 / (M.betaCrit : ℝ) ^ 3 * r ^ (3 * α - (d : ℝ))) ∧
    Analysis.IsLogErrorFunction (I420Case3.cutError M) ∧
    Tendsto (fun r : ℝ => M.cutMassReal r / (α / (M.betaCrit : ℝ) * r ^ α))
      atTop (𝓝 1)
  have hβ : 0 < (M.betaCrit : ℝ) := betaCrit_pos_of_uncutMean_eq_top M htop
  have hβnn : 0 < M.betaCrit := by exact_mod_cast hβ
  have hMα : M.α = α := rfl
  have hMd : (M.d : ℝ) = (d : ℝ) := rfl
  have hball0 : ∀ᶠ r : ℝ in atTop,
      (1 / 2 : ℝ) * r ^ (d : ℝ) ≤ ((M.ball r).ncard : ℝ) := by
    simpa only [Real.rpow_natCast, show M.d = d from rfl] using M.eventually_half_card_le
  obtain ⟨Rb, hRb⟩ := eventually_atTop.1 hball0
  have hE0t : Tendsto (PivotFlux.cutE0 M) atTop (𝓝 0) := PivotFlux.tendsto_cutE0 M
  obtain ⟨Ne, hNe⟩ := (Metric.tendsto_atTop.1 hE0t) (1 / 8) (by norm_num)
  let r₀ := max 1 (max R₂ (max Rb Ne))
  have hr₀1 : 1 ≤ r₀ := le_max_left _ _
  have hr₀ : 0 < r₀ := zero_lt_one.trans_le hr₀1
  have hR₂r₀ : R₂ ≤ r₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hRbr₀ : Rb ≤ r₀ :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hNer₀ : Ne ≤ r₀ :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hfin : ∀ t : ℝ, r₀ ≤ t → M.cutMoment 1 t ≠ ⊤ := by
    intro t ht
    rw [← M.cutMassAt_zero_eq_cutMoment]
    exact (hFtwo t (hR₂r₀.trans ht)).1
  have hFpos : ∀ t : ℝ, r₀ ≤ t → 0 < M.cutMassReal t := by
    intro t ht
    have hne : M.cutMassAt t 0 ≠ ⊤ := by
      rw [M.cutMassAt_zero_eq_cutMoment]
      exact hfin t ht
    have hone : (1 : ℝ) ≤ M.cutMassReal t := by
      have h := ENNReal.toReal_mono hne (E1Sign.one_le_cutMassAt M t)
      simpa only [ENNReal.toReal_one, SourceModelData.cutMassReal] using h
    linarith
  have hinf : Tendsto M.cutMassReal atTop atTop := by
    apply I42C.tendsto_cutMassAt_toReal_atTop M
      (I42C.tendsto_cutMassAt_atTop_nhds_top M htop)
    filter_upwards [eventually_ge_atTop r₀] with t ht
    rw [M.cutMassAt_zero_eq_cutMoment]
    exact hfin t ht
  have hac : ∀ R : ℝ, r₀ ≤ R → AbsolutelyContinuousOnInterval M.cutMassReal r₀ R :=
    sourceModelWitness_cutMassReal_ac_tail d hd α hα hr₀ hfin
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Ici r₀)),
      HasDerivAt M.cutMassReal
        ((1 - (1 - (1 - PivotFlux.cutE0 M t) * (1 - PivotFlux.cutE1 M t))) *
          (M.betaCrit : ℝ) * t ^ (-α - 1) * (M.cutMassReal t) ^ 2) t := by
    have hbase : ∀ᵐ t ∂(volume.restrict (Set.Ici r₀)),
        HasDerivAt M.cutMassReal ((M.betaCrit : ℝ) * (1 - I420Case3.cutError M t) *
          t ^ (-α - 1) * (M.cutMassReal t) ^ 2) t :=
      sourceModelWitness_ae_cutMassReal_ode d hd α hα hr₀ hfin
    filter_upwards [hbase] with t ht
    convert ht using 1
    simp only [I420Case3.cutError]
    ring
  have hE0b : ∀ t : ℝ, r₀ ≤ t → |PivotFlux.cutE0 M t| ≤ 1 / 8 := by
    intro t ht
    have h := hNe t (hNer₀.trans ht)
    rw [Real.dist_eq, sub_zero] at h
    exact h.le
  have hE : ∀ t : ℝ, r₀ ≤ t → 0 ≤ PivotFlux.cutE1 M t ∧
      PivotFlux.cutE1 M t ≤ 3 * (M.cutMassReal t) ^ 3 / ((M.ball t).ncard : ℝ) := by
    intro t ht
    have hr : 0 < t := hr₀.trans_le ht
    simpa only [PivotFlux.cutE1, SourceModelData.cutMassReal, hMα] using
      (E1Sign.cE1_le_three_mul_cube_div_of_sharpness M hβnn hsub hr)
  obtain ⟨R, hR, herror, hasym⟩ :=
    VolumeMoments.FirstMoment.lemma_I_4_9_error_constant_of_apriori_ae
      (F := M.cutMassReal) (E0 := PivotFlux.cutE0 M) (E1 := PivotFlux.cutE1 M)
      (b := fun r => ((M.ball r).ncard : ℝ)) (d := (d : ℝ)) hα hβ
      (by linarith) hr₀ (fun r hr => hRb r (hRbr₀.trans hr)) hFpos
      (fun r hr => (hFtwo r (hR₂r₀.trans hr)).2)
      (fun r hr => (hE r hr).2) (fun r hr => (hE r hr).1)
      hac hinf hae hE0t hE0b (I420Case3.measurable_cutE0 M)
      (CutoffDefect.measurable_cutE1 M)
  have hR1 : 1 ≤ R := hr₀1.trans hR
  have hE1log : Analysis.IsLogErrorFunction (PivotFlux.cutE1 M) := by
    apply VolumeMoments.FirstMoment.lemma_I_4_9_logIntegrable hα hβ
      (by simpa only [hMd] using h3α) (hr₀.trans_le hR)
      (CutoffDefect.measurable_cutE1 M)
    intro r hr
    exact ⟨(hE r (hR.trans hr)).1, herror r hr⟩
  have hE0log : Analysis.IsLogErrorFunction (PivotFlux.cutE0 M) :=
    ⟨CaseOne.logIntegrable_cutE0 M, hE0t⟩
  have hbarlog : Analysis.IsLogErrorFunction (I420Case3.cutError M) := by
    have hcomp := isLogErrorFunction_one_sub_mul_of_eventually hE0log hE1log
      (B := 1 / 8) (r₀ := r₀) hE0b
    exact Analysis.isLogErrorFunction_congr hcomp
      (by filter_upwards with r; rfl) (E1Sign.measurable_cutError M)
  refine ⟨R, hR1, ?_, herror, hbarlog, ?_⟩
  · intro r hr
    exact hFtwo r (hR₂r₀.trans (hR.trans hr))
  · simpa only [SourceModelData.cutMassReal, hMα] using hasym

#print axioms PercLib.CriticalLRP.PowerLawI42.sourceModelWitness_lemma_I_4_9_of_apriori

end PercLib.CriticalLRP.PowerLawI42


namespace PercLib.CriticalLRP.VolumeMoments.FirstMoment

/-- Sharpness supplies the minimal eventual factor-2 thresholds used by the
corner-safe bootstrap. This version takes only a finite extended-real uniform
bound at each strictly subcritical intensity and constructs the least admissible
threshold internally. -/
theorem first_moment_bound_all_beta_ennreal_ae_of_sharpness
    {α d C βc R₁ : ℝ} (hα : 0 < α) (hβc : 0 < βc) (hC : 0 < C)
    (hγ : 0 < d - 3 * α) (hR₁ : 0 ≤ R₁)
    {A : ℝ → ℝ → ℝ≥0∞} {χ : ℝ → ℝ≥0∞} {e : ℝ → ℝ → ℝ}
    (hχfin : ∀ β, βc / 2 ≤ β → β < βc → χ β ≠ ∞)
    (hF : ∀ β r, βc / 2 ≤ β → β < βc → A β r ≤ χ β)
    (hmonoE : ∀ β r s, βc / 2 ≤ β → β < βc → r ≤ s → A β r ≤ A β s)
    (hac : ∀ β R, βc / 2 ≤ β → β < βc → 1 ≤ R →
      AbsolutelyContinuousOnInterval (fun s => (A β s).toReal) 1 R)
    (hae : ∀ β, βc / 2 ≤ β → β < βc →
      ∀ᵐ r ∂(MeasureTheory.volume.restrict (Set.Ici 1)),
        HasDerivAt (fun s => (A β s).toReal)
          ((1 - e β r) * β * r ^ (-α - 1) * (A β r).toReal ^ 2) r)
    (hemeas : ∀ β, βc / 2 ≤ β → β < βc → Measurable (e β))
    (hpos : ∀ β r, βc / 2 ≤ β → β < βc → 1 ≤ r → 0 < (A β r).toReal)
    (herr : ∀ β r, βc / 2 ≤ β → β < βc → R₁ ≤ r →
      |e β r| ≤ 1 / 8 + C * r ^ (3 * α - d) *
        ((A β r).toReal / (α / β * r ^ α)) ^ 3)
    (hmeet : ∀ r, Tendsto (fun β => A β r) (𝓝[<] βc) (𝓝 (A βc r))) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r, R ≤ r →
      A βc r ≠ ∞ ∧ (A βc r).toReal ≤ 2 * α / βc * r ^ α := by
  classical
  let good : ℝ → Prop := fun β => βc / 2 ≤ β ∧ β < βc
  have hex : ∀ β, good β → ∃ r₀ : ℝ, 1 ≤ r₀ ∧
      (∀ r : ℝ, r₀ ≤ r → (A β r).toReal ≤ 2 * α / β * r ^ α) ∧
      (∀ b : ℝ, 1 ≤ b → (∀ r : ℝ, b ≤ r →
        (A β r).toReal ≤ 2 * α / β * r ^ α) → r₀ ≤ b) := by
    intro β hβ
    have hβpos : 0 < β := by have := hβ.1; linarith
    exact exists_minimal_eventual_rpow_bound hα hβpos
      (hχfin β hβ.1 hβ.2) (fun r => hF β r hβ.1 hβ.2)
      (fun r s hrs => hmonoE β r s hβ.1 hβ.2 hrs)
  let r₀ : ℝ → ℝ := fun β => if h : good β then Classical.choose (hex β h) else 1
  have hr₀spec : ∀ β, good β → 1 ≤ r₀ β ∧
      (∀ r : ℝ, r₀ β ≤ r → (A β r).toReal ≤ 2 * α / β * r ^ α) ∧
      (∀ b : ℝ, 1 ≤ b → (∀ r : ℝ, b ≤ r →
        (A β r).toReal ≤ 2 * α / β * r ^ α) → r₀ β ≤ b) := by
    intro β hβ
    dsimp [r₀]
    rw [dite_eq_left hβ]
    exact Classical.choose_spec (hex β hβ)
  refine first_moment_bound_all_beta_ennreal_ae hα hβc hC hγ hR₁
    (r₀ := r₀) (e := e) ?_ hac hae hemeas hpos ?_ herr ?_ ?_ ?_ hmeet
  · intro β r hβlo hβhi
    exact ne_top_of_le_ne_top (hχfin β hβlo hβhi) (hF β r hβlo hβhi)
  · intro β r s hβlo hβhi _hrs hrs
    have hfinS : A β s ≠ ∞ :=
      ne_top_of_le_ne_top (hχfin β hβlo hβhi) (hF β s hβlo hβhi)
    exact ENNReal.toReal_mono hfinS (hmonoE β r s hβlo hβhi hrs)
  · intro β hβlo hβhi
    exact (hr₀spec β ⟨hβlo, hβhi⟩).1
  · intro β r hβlo hβhi hr
    exact (hr₀spec β ⟨hβlo, hβhi⟩).2.1 r hr
  · intro β b hβlo hβhi hb hbound
    exact (hr₀spec β ⟨hβlo, hβhi⟩).2.2 b hb hbound

#print axioms
  PercLib.CriticalLRP.VolumeMoments.FirstMoment.first_moment_bound_all_beta_ennreal_ae_of_sharpness

end PercLib.CriticalLRP.VolumeMoments.FirstMoment


namespace PercLib.CriticalLRP.PowerLawI42

open Filter Set MeasureTheory
open scoped Topology ENNReal NNReal

open PercLib.CriticalLRP.Orchestration

/-- The factor-2 cutoff estimate at an arbitrary source model, with sharpness,
left continuity and minimal-threshold construction discharged. The remaining
hypotheses are precisely the corner-safe ODE and the uniform error estimate on
the actual β-indexed cutoff family. -/
theorem cutMassAtBeta_factor_two_of_subcritical_ae
    (M : SourceModelData) {C R₁ : ℝ} (hC : 0 < C) (hR₁ : 0 ≤ R₁)
    (hβ : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean)
    (hγ : 0 < (M.d : ℝ) - 3 * M.α) (e : ℝ → ℝ → ℝ)
    (hac : ∀ β R, (M.betaCrit : ℝ) / 2 ≤ β → β < (M.betaCrit : ℝ) → 1 ≤ R →
      AbsolutelyContinuousOnInterval
        (fun s => (M.cutMassAtBeta β.toNNReal s 0).toReal) 1 R)
    (hae : ∀ β, (M.betaCrit : ℝ) / 2 ≤ β → β < (M.betaCrit : ℝ) →
      ∀ᵐ r ∂(volume.restrict (Set.Ici 1)),
        HasDerivAt (fun s => (M.cutMassAtBeta β.toNNReal s 0).toReal)
          ((1 - e β r) * β * r ^ (-M.α - 1) *
            (M.cutMassAtBeta β.toNNReal r 0).toReal ^ 2) r)
    (hemeas : ∀ β, (M.betaCrit : ℝ) / 2 ≤ β → β < (M.betaCrit : ℝ) →
      Measurable (e β))
    (herr : ∀ β r, (M.betaCrit : ℝ) / 2 ≤ β → β < (M.betaCrit : ℝ) → R₁ ≤ r →
      |e β r| ≤ 1 / 8 + C * r ^ (3 * M.α - (M.d : ℝ)) *
        ((M.cutMassAtBeta β.toNNReal r 0).toReal /
          (M.α / β * r ^ M.α)) ^ 3) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r : ℝ, R ≤ r → M.cutMassAt r 0 ≠ ⊤ ∧
      M.cutMassReal r ≤ 2 * M.α / (M.betaCrit : ℝ) * r ^ M.α := by
  let A : ℝ → ℝ → ℝ≥0∞ := fun β r => M.cutMassAtBeta β.toNNReal r 0
  let χ : ℝ → ℝ≥0∞ := fun β => M.uncutMean β.toNNReal
  have hβR : 0 < (M.betaCrit : ℝ) := by exact_mod_cast hβ
  have hχfin : ∀ β, (M.betaCrit : ℝ) / 2 ≤ β → β < (M.betaCrit : ℝ) →
      χ β ≠ ⊤ := by
    intro β _hβlo hβhi
    apply hsub
    simpa only [Real.toNNReal_coe] using
      (Real.toNNReal_lt_toNNReal_iff hβR).2 hβhi
  have hF : ∀ β r, (M.betaCrit : ℝ) / 2 ≤ β → β < (M.betaCrit : ℝ) →
      A β r ≤ χ β := by
    intro β r _hβlo _hβhi
    rcases le_total 0 r with hr | hr
    · exact M.cutMassAtBeta_le_law hr 0
    · calc
        A β r ≤ M.cutMassAtBeta β.toNNReal 0 0 :=
          M.cutMassAtBeta_mono_radius β.toNNReal hr
        _ ≤ χ β := M.cutMassAtBeta_le_law le_rfl 0
  have hmonoE : ∀ β r s, (M.betaCrit : ℝ) / 2 ≤ β → β < (M.betaCrit : ℝ) →
      r ≤ s → A β r ≤ A β s := by
    intro β r s _hβlo _hβhi hrs
    exact M.cutMassAtBeta_mono_radius β.toNNReal hrs
  have hpos : ∀ β r, (M.betaCrit : ℝ) / 2 ≤ β → β < (M.betaCrit : ℝ) →
      1 ≤ r → 0 < (A β r).toReal := by
    intro β r hβlo hβhi _hr
    have hfin : A β r ≠ ⊤ := ne_top_of_le_ne_top (hχfin β hβlo hβhi) (hF β r hβlo hβhi)
    have hone : (1 : ℝ) ≤ (A β r).toReal := by
      have h := ENNReal.toReal_mono hfin (M.one_le_cutMassAtBeta β.toNNReal r 0)
      simpa only [ENNReal.toReal_one] using h
    linarith
  have hmeet : ∀ r : ℝ, Tendsto (fun β => A β r) (𝓝[<] (M.betaCrit : ℝ))
      (𝓝 (A (M.betaCrit : ℝ) r)) := by
    intro r
    have hbase := PercLib.CriticalLRP.tendsto_lintegral_clusterVol_longRangeMeasure
      (J := M.cutKernel r) (M.cutKernel_nonneg r) hβR (0 : M.V)
    simpa only [A, SourceModelData.cutMassAtBeta, Real.toNNReal,
      max_eq_left hβR.le] using hbase
  have hmain := VolumeMoments.FirstMoment.first_moment_bound_all_beta_ennreal_ae_of_sharpness
    (A := A) (χ := χ) (e := e) M.hα hβR hC hγ hR₁ hχfin hF hmonoE
    hac hae hemeas hpos herr hmeet
  simpa only [A, Real.toNNReal_coe, SourceModelData.cutMassAtBeta_betaCrit,
    SourceModelData.cutMassReal] using hmain

#print axioms PercLib.CriticalLRP.PowerLawI42.cutMassAtBeta_factor_two_of_subcritical_ae

end PercLib.CriticalLRP.PowerLawI42


namespace PercLib.CriticalLRP.PowerLawI42

open Filter Set MeasureTheory
open scoped Topology ENNReal NNReal

open PercLib.CriticalLRP.Orchestration

/-- Lemma I.4.9 at the canonical exact-power-law model, with only its named
sharpness/divergence and all-subcritical corner-safe ODE/error inputs explicit.
The conclusion contains all three printed clauses, including the composite
log-error function. -/
theorem sourceModelWitness_lemma_I_4_9_of_subcritical_ae
    (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α)
    (h3α : 3 * α < (d : ℝ)) {C R₁ : ℝ} (hC : 0 < C) (hR₁ : 0 ≤ R₁)
    (hsub : (Witness.sourceModelWitness d hd α hα).SubcriticalFiniteMean)
    (htop : (Witness.sourceModelWitness d hd α hα).uncutMean
      (Witness.sourceModelWitness d hd α hα).betaCrit = ⊤)
    (hac : ∀ β R, ((Witness.sourceModelWitness d hd α hα).betaCrit : ℝ) / 2 ≤ β →
      β < ((Witness.sourceModelWitness d hd α hα).betaCrit : ℝ) → 1 ≤ R →
      AbsolutelyContinuousOnInterval
        (fun s => ((Witness.sourceModelWitness d hd α hα).cutMassAtBeta
          β.toNNReal s 0).toReal) 1 R)
    (hae : ∀ β, ((Witness.sourceModelWitness d hd α hα).betaCrit : ℝ) / 2 ≤ β →
      β < ((Witness.sourceModelWitness d hd α hα).betaCrit : ℝ) →
      ∀ᵐ r ∂(volume.restrict (Set.Ici 1)),
        HasDerivAt (fun s => ((Witness.sourceModelWitness d hd α hα).cutMassAtBeta
          β.toNNReal s 0).toReal)
          ((1 - PivotFlux.cutErrorAt
            (Witness.sourceModelWitness d hd α hα) β.toNNReal r) * β * r ^ (-α - 1) *
            ((Witness.sourceModelWitness d hd α hα).cutMassAtBeta
              β.toNNReal r 0).toReal ^ 2) r)
    (hemeas : ∀ β, ((Witness.sourceModelWitness d hd α hα).betaCrit : ℝ) / 2 ≤ β →
      β < ((Witness.sourceModelWitness d hd α hα).betaCrit : ℝ) →
      Measurable (fun r => PivotFlux.cutErrorAt
      (Witness.sourceModelWitness d hd α hα) β.toNNReal r))
    (herr : ∀ β r, ((Witness.sourceModelWitness d hd α hα).betaCrit : ℝ) / 2 ≤ β →
      β < ((Witness.sourceModelWitness d hd α hα).betaCrit : ℝ) → R₁ ≤ r →
      |PivotFlux.cutErrorAt (Witness.sourceModelWitness d hd α hα) β.toNNReal r| ≤
        1 / 8 + C * r ^ (3 * α - (d : ℝ)) *
        (((Witness.sourceModelWitness d hd α hα).cutMassAtBeta
          β.toNNReal r 0).toReal / (α / β * r ^ α)) ^ 3) :
    let M := Witness.sourceModelWitness d hd α hα
    ∃ R : ℝ, 1 ≤ R ∧
      (∀ r : ℝ, R ≤ r → M.cutMassAt r 0 ≠ ⊤ ∧
        M.cutMassReal r ≤ 2 * α / (M.betaCrit : ℝ) * r ^ α) ∧
      (∀ r : ℝ, R ≤ r → PivotFlux.cutE1 M r ≤
        16 * α ^ 3 / (M.betaCrit : ℝ) ^ 3 * r ^ (3 * α - (d : ℝ))) ∧
      Analysis.IsLogErrorFunction (I420Case3.cutError M) ∧
      Tendsto (fun r : ℝ => M.cutMassReal r / (α / (M.betaCrit : ℝ) * r ^ α))
        atTop (𝓝 1) := by
  let M := Witness.sourceModelWitness d hd α hα
  have hβ : 0 < M.betaCrit := by
    have h := betaCrit_pos_of_uncutMean_eq_top M htop
    exact_mod_cast h
  have hγ : 0 < (M.d : ℝ) - 3 * M.α := by
    change 0 < (d : ℝ) - 3 * α
    linarith
  obtain ⟨R₂, hR₂, hFtwo⟩ := cutMassAtBeta_factor_two_of_subcritical_ae
    M hC hR₁ hβ hsub hγ
    (fun β r => PivotFlux.cutErrorAt M β.toNNReal r) hac hae hemeas herr
  exact sourceModelWitness_lemma_I_4_9_of_apriori d hd α hα h3α hsub htop
    (R₂ := R₂) (fun r hr => hFtwo r hr)

#print axioms PercLib.CriticalLRP.PowerLawI42.sourceModelWitness_lemma_I_4_9_of_subcritical_ae

end PercLib.CriticalLRP.PowerLawI42

/-! ## Arbitrary-intensity integrated Russo data -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I49AllSubcritical

open Orchestration

/-- The actual derivative weight of the cutoff edge law at intensity `β`. -/
noncomputable def cutEdgeDerivAt (M : SourceModelData) (β : ℝ≥0) (r : ℝ) :
    Sym2 M.V → ℝ :=
  Sym2.lift ⟨fun x y =>
    if x = y then 0 else
      (if M.S.dist x y ≤ r then
        (β : ℝ) * (-(deriv M.K r)) *
          Real.exp (-((β : ℝ) *
            FiniteVolume.cutoffProfile M.K r (M.S.dist x y)))
       else 0), by
    intro x y
    by_cases h : x = y
    · subst h; simp
    · have h' : y ≠ x := fun hh => h hh.symm
      change (if x = y then (0 : ℝ) else
          (if M.S.dist x y ≤ r then
            (β : ℝ) * (-(deriv M.K r)) *
              Real.exp (-((β : ℝ) *
                FiniteVolume.cutoffProfile M.K r (M.S.dist x y)))
           else 0))
        = (if y = x then (0 : ℝ) else
          (if M.S.dist y x ≤ r then
            (β : ℝ) * (-(deriv M.K r)) *
              Real.exp (-((β : ℝ) *
                FiniteVolume.cutoffProfile M.K r (M.S.dist y x)))
           else 0))
      rw [ite_eq_right h, ite_eq_right h', SourceNormData.dist_comm M.S y x]⟩

/-- The two-point function of the arbitrary-intensity cutoff law. -/
def cutTwoPointAt (M : SourceModelData) (β : ℝ≥0) (r : ℝ) (x y : M.V) : ℝ :=
  (M.cutLawAt β r).real {ω : Config M.V | Connects ω x y}

/-- The real cutoff first moment at arbitrary intensity. -/
abbrev cutMassRealAt (M : SourceModelData) (β : ℝ≥0) (r : ℝ) : ℝ :=
  (M.cutMassAtBeta β r 0).toReal

/-- The excluded window mass at arbitrary intensity. -/
noncomputable def exclMassAt (M : SourceModelData) (β : ℝ≥0) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, clusterVol ω (0 : M.V) * ∑ y ∈ E1Sign.ballF M r,
    ((cluster ω (0 : M.V))ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) y * clusterVol ω y
      ∂(M.cutLawAt β r)

/-- The scalar excluded mass and unstandardized derivative value at arbitrary intensity. -/
noncomputable def exclScalarAt (M : SourceModelData) (β : ℝ≥0) (r : ℝ) : ℝ :=
  (exclMassAt M β r).toReal

noncomputable def rhsScalarAt (M : SourceModelData) (β : ℝ≥0) (r : ℝ) : ℝ :=
  (β : ℝ) * (-(deriv M.K r)) * exclScalarAt M β r

/-- The common `(y,e)` summand in the two orders of the Russo flux. -/
noncomputable def pairFluxAt (M : SourceModelData) (β : ℝ≥0) (r : ℝ)
    (y : M.V) (e : Sym2 M.V) : ℝ :=
  cutEdgeDerivAt M β r e * pivotalFlux (M.cutLawAt β r)
    (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V)) e

@[simp] theorem cutEdgeDerivAt_betaCrit (M : SourceModelData) (r : ℝ) :
    cutEdgeDerivAt M M.betaCrit r = M.cutEdgeDeriv r := rfl

@[simp] theorem cutTwoPointAt_betaCrit (M : SourceModelData) (r : ℝ) (x y : M.V) :
    cutTwoPointAt M M.betaCrit r x y = M.cutTwoPoint r x y := rfl

@[simp] theorem cutMassRealAt_betaCrit (M : SourceModelData) (r : ℝ) :
    cutMassRealAt M M.betaCrit r = M.cutMassReal r := rfl

@[simp] theorem exclMassAt_betaCrit (M : SourceModelData) (r : ℝ) :
    exclMassAt M M.betaCrit r = E1Sign.exclMass M r := rfl

@[simp] theorem rhsScalarAt_betaCrit (M : SourceModelData) (r : ℝ) :
    rhsScalarAt M M.betaCrit r = M.rhsScalar r := rfl

@[simp] theorem pairFluxAt_betaCrit (M : SourceModelData) (r : ℝ)
    (y : M.V) (e : Sym2 M.V) : pairFluxAt M M.betaCrit r y e = M.pairFlux r y e := rfl

lemma cutLawAt_eq_edgeMeasure (M : SourceModelData) (β : ℝ≥0) (r : ℝ) :
    M.cutLawAt β r = edgeMeasure (M.cutProbI41 β r) := rfl

lemma cutProbAt_coe_eq (M : SourceModelData) (β : ℝ≥0) (r : ℝ) (e : Sym2 M.V) :
    ((M.cutProbI41 β r e : unitInterval) : ℝ) =
      1 - Real.exp (-((β : ℝ) * M.cutKernel r e)) :=
  bernoulliEdgeProb_coe _ _ _ e

lemma cutMassAtBeta_eq_cutMomentAt (M : SourceModelData) (β : ℝ≥0) (r : ℝ) :
    M.cutMassAtBeta β r 0 = M.cutMomentAt β 1 r := by
  simp only [SourceModelData.cutMassAtBeta, SourceModelData.cutMomentAt, pow_one]

lemma cutTwoPointAt_nonneg (M : SourceModelData) (β : ℝ≥0) (r : ℝ) (x y : M.V) :
    0 ≤ cutTwoPointAt M β r x y := ENNReal.toReal_nonneg

lemma cutTwoPointAtE_eq_ofReal (M : SourceModelData) (β : ℝ≥0) (r : ℝ) (x y : M.V) :
    (M.cutLawAt β r) {ω : Config M.V | Connects ω x y} =
      ENNReal.ofReal (cutTwoPointAt M β r x y) := by
  rw [cutTwoPointAt, Measure.real, ENNReal.ofReal_toReal]
  exact measure_ne_top _ _

/-- The arbitrary-intensity row-sum formula for the cutoff first moment. -/
theorem tsum_cutTwoPointAtE_eq_cutMomentAt (M : SourceModelData) (β : ℝ≥0) (r : ℝ) :
    ∑' y : M.V, (M.cutLawAt β r) {ω : Config M.V | Connects ω (0 : M.V) y} =
      M.cutMomentAt β 1 r := by
  have hind : ∀ y : M.V,
      (fun ω : Config M.V => (cluster ω (0 : M.V)).indicator (fun _ => (1 : ℝ≥0∞)) y) =
        {ω : Config M.V | Connects ω (0 : M.V) y}.indicator (fun _ => (1 : ℝ≥0∞)) := by
    intro y
    funext ω
    by_cases hy : Connects ω (0 : M.V) y
    · have hy' : y ∈ cluster ω (0 : M.V) := mem_cluster_iff.mpr hy
      rw [show (cluster ω (0 : M.V)).indicator (fun _ => (1 : ℝ≥0∞)) y = 1 from
          Set.indicator_of_mem hy' _,
        show ({ω : Config M.V | Connects ω (0 : M.V) y}).indicator
          (fun _ => (1 : ℝ≥0∞)) ω = 1 from Set.indicator_of_mem
            (show ω ∈ {ω : Config M.V | Connects ω (0 : M.V) y} from hy) _]
    · have hy' : y ∉ cluster ω (0 : M.V) := fun hh => hy (mem_cluster_iff.mp hh)
      rw [show (cluster ω (0 : M.V)).indicator (fun _ => (1 : ℝ≥0∞)) y = 0 from
          Set.indicator_of_notMem hy' _,
        show ({ω : Config M.V | Connects ω (0 : M.V) y}).indicator
          (fun _ => (1 : ℝ≥0∞)) ω = 0 from Set.indicator_of_notMem
            (show ω ∉ {ω : Config M.V | Connects ω (0 : M.V) y} from hy) _]
  have hInt : ∀ y : M.V,
      ∫⁻ ω, (cluster ω (0 : M.V)).indicator (fun _ => (1 : ℝ≥0∞)) y ∂(M.cutLawAt β r) =
        (M.cutLawAt β r) {ω : Config M.V | Connects ω (0 : M.V) y} := by
    intro y
    rw [hind y, lintegral_indicator (measurableSet_connects (0 : M.V) y), setLIntegral_one]
  have hmeas : ∀ y : M.V, AEMeasurable
      (fun ω : Config M.V => (cluster ω (0 : M.V)).indicator (fun _ => (1 : ℝ≥0∞)) y)
      (M.cutLawAt β r) := by
    intro y
    rw [hind y]
    exact (measurable_const.indicator (measurableSet_connects (0 : M.V) y)).aemeasurable
  have hkey : M.cutMassAtBeta β r 0 =
      ∫⁻ ω, ∑' y : M.V, (cluster ω (0 : M.V)).indicator (fun _ => (1 : ℝ≥0∞)) y
        ∂(M.cutLawAt β r) := by
    rw [SourceModelData.cutMassAtBeta]
    exact lintegral_congr fun ω => clusterVol_eq_tsum ω (0 : M.V)
  rw [← cutMassAtBeta_eq_cutMomentAt, hkey, lintegral_tsum hmeas]
  exact tsum_congr fun y => (hInt y).symm

theorem tsum_ofReal_cutTwoPointAt_eq_cutMomentAt (M : SourceModelData) (β : ℝ≥0) (r : ℝ) :
    ∑' y : M.V, ENNReal.ofReal (cutTwoPointAt M β r 0 y) = M.cutMomentAt β 1 r := by
  rw [← tsum_cutTwoPointAtE_eq_cutMomentAt]
  exact tsum_congr fun y => (cutTwoPointAtE_eq_ofReal M β r 0 y).symm

theorem summable_cutTwoPointAt_of_finite (M : SourceModelData) (β : ℝ≥0) {r : ℝ}
    (hfin : M.cutMassAtBeta β r 0 ≠ ⊤) :
    Summable fun y : M.V => cutTwoPointAt M β r 0 y := by
  have hsum := tsum_ofReal_cutTwoPointAt_eq_cutMomentAt M β r
  have hne : ∑' y : M.V, ENNReal.ofReal (cutTwoPointAt M β r 0 y) ≠ ⊤ := by
    rw [hsum, ← cutMassAtBeta_eq_cutMomentAt]
    exact hfin
  have h := ENNReal.summable_toReal hne
  exact h.congr fun y => ENNReal.toReal_ofReal (cutTwoPointAt_nonneg M β r 0 y)

theorem cutMassRealAt_eq_tsum_cutTwoPointAt (M : SourceModelData) (β : ℝ≥0) {r : ℝ}
    (hfin : M.cutMassAtBeta β r 0 ≠ ⊤) :
    cutMassRealAt M β r = ∑' y : M.V, cutTwoPointAt M β r 0 y := by
  have hsum := tsum_ofReal_cutTwoPointAt_eq_cutMomentAt M β r
  have hsumm := summable_cutTwoPointAt_of_finite M β hfin
  have hof : M.cutMassAtBeta β r 0 =
      ENNReal.ofReal (∑' y : M.V, cutTwoPointAt M β r 0 y) := by
    rw [cutMassAtBeta_eq_cutMomentAt, ← hsum,
      ENNReal.ofReal_tsum_of_nonneg (fun y => cutTwoPointAt_nonneg M β r 0 y) hsumm]
  rw [cutMassRealAt, hof,
    ENNReal.toReal_ofReal (tsum_nonneg fun y => cutTwoPointAt_nonneg M β r 0 y)]

lemma cutEdgeDerivAt_mk (M : SourceModelData) (β : ℝ≥0) (r : ℝ) (x y : M.V) :
    cutEdgeDerivAt M β r s(x, y) =
      (if x = y then 0 else
        (if M.S.dist x y ≤ r then
          (β : ℝ) * (-(deriv M.K r)) *
            Real.exp (-((β : ℝ) *
              FiniteVolume.cutoffProfile M.K r (M.S.dist x y)))
         else 0)) := rfl

/-- Off an attained radius, the arbitrary-intensity edge law has the actual Russo derivative. -/
theorem hasDerivAt_cutProbAt_off (M : SourceModelData) (β : ℝ≥0) {r : ℝ}
    (hoff : r ∉ M.cornerRadii) (hKd : DifferentiableAt ℝ M.K r) (e : Sym2 M.V) :
    HasDerivAt (fun r' => ((M.cutProbI41 β r' e : unitInterval) : ℝ))
      (cutEdgeDerivAt M β r e) r := by
  induction e using Sym2.ind with
  | h x y =>
    rw [cutEdgeDerivAt_mk]
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left rfl]
      have hzero : ∀ r' : ℝ,
          ((M.cutProbI41 β r' s(x, x) : unitInterval) : ℝ) = 0 := by
        intro r'
        rw [cutProbAt_coe_eq, M.cutKernel_mk, ite_eq_left rfl]
        simp
      rw [show (fun r' => ((M.cutProbI41 β r' s(x, x) : unitInterval) : ℝ)) =
        fun _ => (0 : ℝ) from funext hzero]
      exact hasDerivAt_const (x := r) (c := (0 : ℝ))
    · rw [ite_eq_right hxy]
      have hne : M.S.dist x y ≠ r := fun h => hoff ⟨x, y, hxy, h⟩
      have hfun : (fun r' => ((M.cutProbI41 β r' s(x, y) : unitInterval) : ℝ)) =
          fun r' => longRangeEdgeProbability (β : ℝ)
            (FiniteVolume.cutoffProfile M.K r' (M.S.dist x y)) := by
        funext r'
        rw [cutProbAt_coe_eq, M.cutKernel_mk, ite_eq_right hxy]
        rfl
      rw [hfun]
      exact FiniteVolume.hasDerivAt_cutoffEdgeProbability_if (K := M.K)
        (K' := -(deriv M.K r)) (r := r) (s := M.S.dist x y) hne
        (by simpa using hKd.hasDerivAt) (β := (β : ℝ))

lemma integral_sMomentTrunc_singletonAt (M : SourceModelData) (β : ℝ≥0) (r : ℝ) (y : M.V) :
    ∫ ω, sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) {y} ω ∂(M.cutLawAt β r) =
      cutTwoPointAt M β r 0 y := by
  have hpt : ∀ ω : Config M.V, sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) {y} ω =
      {ω' : Config M.V | y ∈ cluster ω' (0 : M.V)}.indicator (1 : Config M.V → ℝ) ω := by
    intro ω
    rw [M.sMomentTrunc_singleton]
    by_cases h : y ∈ cluster ω (0 : M.V)
    · have h' : ω ∈ {ω' : Config M.V | y ∈ cluster ω' (0 : M.V)} := h
      rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
      rfl
    · have h' : ω ∉ {ω' : Config M.V | y ∈ cluster ω' (0 : M.V)} := h
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
  rw [show (fun ω => sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) {y} ω) =
      {ω' : Config M.V | y ∈ cluster ω' (0 : M.V)}.indicator (1 : Config M.V → ℝ) from
    funext hpt]
  rw [integral_indicator_one (measurableSet_cluster_mem (0 : M.V) y)]
  have hset : {ω : Config M.V | y ∈ cluster ω (0 : M.V)} =
      {ω : Config M.V | Connects ω (0 : M.V) y} := by
    ext ω
    exact mem_cluster_iff
  rw [hset]
  rfl

lemma cutEdgeDerivAt_nonneg (M : SourceModelData) (β : ℝ≥0) {r : ℝ}
    (hr : 0 < r) (e : Sym2 M.V) : 0 ≤ cutEdgeDerivAt M β r e := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [cutEdgeDerivAt_mk]
    by_cases hxy : x = y
    · simp [hxy]
    · rw [ite_eq_right hxy]
      split_ifs
      · exact mul_nonneg (mul_nonneg β.coe_nonneg (M.neg_deriv_K_nonneg hr))
          (Real.exp_nonneg _)
      · exact le_rfl

lemma pairFluxAt_nonneg (M : SourceModelData) (β : ℝ≥0) {r : ℝ}
    (hr : 0 < r) (y : M.V) (e : Sym2 M.V) : 0 ≤ pairFluxAt M β r y e := by
  rw [pairFluxAt, pivotalFlux]
  exact mul_nonneg (cutEdgeDerivAt_nonneg M β hr e)
    (integral_nonneg fun ω => M.flipDiff_sMomentTrunc_singleton_nonneg y e ω)

lemma nonneg_sMomentInfFluxAt (M : SourceModelData) (β : ℝ≥0) {r : ℝ}
    (hr : 0 < r) (y : M.V) :
    0 ≤ sMomentInfFlux (0 : M.V) ({y} : Finset M.V) (fun _ => (1 : ℝ))
      (M.cutProbI41 β) (cutEdgeDerivAt M β) r := by
  exact tsum_nonneg fun e => pairFluxAt_nonneg M β hr y e

lemma sMomentInfFluxAt_eq_tsum_pairFluxAt (M : SourceModelData) (β : ℝ≥0)
    (A : Finset M.V) (r : ℝ) :
    sMomentInfFlux (0 : M.V) A (fun _ => (1 : ℝ))
      (M.cutProbI41 β) (cutEdgeDerivAt M β) r =
      ∑' e : Sym2 M.V, cutEdgeDerivAt M β r e *
        pivotalFlux (M.cutLawAt β r) (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) A) e := rfl

/-- The arbitrary-intensity excluded mass is exactly the `p = 1` binomial term. -/
theorem exclMassAt_eq_i41Term (M : SourceModelData) (β : ℝ≥0) (r : ℝ) :
    exclMassAt M β r = PivotFlux.i41Term (M.cutLawAt β r) (PivotFlux.i41Closed M r) 1 1 := by
  unfold exclMassAt PivotFlux.i41Term
  congr 1
  funext ω
  rw [PivotFlux.i41Window_closed_eq_finset]
  simp [pow_one]

/-- The covariance decomposition uses m7's literal arbitrary-intensity pair and connected masses. -/
theorem pairMassAt_eq_connMassAt_add_exclMassAt (M : SourceModelData) (β : ℝ≥0) (r : ℝ) :
    E1Sign.pairMassAt M β r = E1Sign.connMassAt M β r + exclMassAt M β r := by
  have hf : Measurable fun ω : Config M.V => clusterVol ω (0 : M.V) ^ 2 *
      ∑ y ∈ E1Sign.ballF M r,
        (cluster ω (0 : M.V)).indicator (fun _ => (1 : ℝ≥0∞)) y :=
    ((measurable_clusterVol (0 : M.V)).pow_const 2).mul
      (Finset.measurable_sum _ fun y _ =>
        measurable_const.indicator (measurableSet_cluster_mem (0 : M.V) y))
  have hpt : ∀ ω : Config M.V, clusterVol ω (0 : M.V) *
      ∑ y ∈ E1Sign.ballF M r, clusterVol ω y =
      clusterVol ω (0 : M.V) ^ 2 * ∑ y ∈ E1Sign.ballF M r,
        (cluster ω (0 : M.V)).indicator (fun _ => (1 : ℝ≥0∞)) y +
      clusterVol ω (0 : M.V) * ∑ y ∈ E1Sign.ballF M r,
        ((cluster ω (0 : M.V))ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) y * clusterVol ω y := by
    intro ω
    rw [Finset.mul_sum, Finset.mul_sum (s := E1Sign.ballF M r)
      (a := clusterVol ω (0 : M.V) ^ 2), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => E1Sign.summand_split M ω y
  rw [E1Sign.pairMassAt, E1Sign.connMassAt, exclMassAt]
  calc ∫⁻ ω, clusterVol ω (0 : M.V) * ∑ y ∈ E1Sign.ballF M r, clusterVol ω y
      ∂(M.cutLawAt β r) =
      ∫⁻ ω, (clusterVol ω (0 : M.V) ^ 2 * ∑ y ∈ E1Sign.ballF M r,
          (cluster ω (0 : M.V)).indicator (fun _ => (1 : ℝ≥0∞)) y +
        clusterVol ω (0 : M.V) * ∑ y ∈ E1Sign.ballF M r,
          ((cluster ω (0 : M.V))ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) y * clusterVol ω y)
        ∂(M.cutLawAt β r) := lintegral_congr hpt
    _ = _ := lintegral_add_left hf _

end PercLib.CriticalLRP.I49AllSubcritical

#print axioms PercLib.CriticalLRP.I49AllSubcritical.hasDerivAt_cutProbAt_off
#print axioms PercLib.CriticalLRP.I49AllSubcritical.pairMassAt_eq_connMassAt_add_exclMassAt

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I49AllSubcritical

open Orchestration

lemma cutProbAt_mono (M : SourceModelData) (β : ℝ≥0) {r r' : ℝ}
    (hrr' : r ≤ r') (e : Sym2 M.V) : M.cutProbI41 β r e ≤ M.cutProbI41 β r' e := by
  exact PercLib.CriticalLRP.bernoulliEdgeProb_mono_kernel
    (fun e => M.cutKernel_mono hrr' e) (M.cutKernel_nonneg r) (M.cutKernel_nonneg r') β e

lemma clusterVol_atParameter_monoAt (M : SourceModelData) (β : ℝ≥0) {r r' : ℝ}
    (hrr' : r ≤ r') (u : Sym2 M.V → ℝ) (y : M.V) :
    clusterVol (atParameter (M.cutProbI41 β r) u) y ≤
      clusterVol (atParameter (M.cutProbI41 β r') u) y := by
  exact clusterVol_mono (fun e he =>
    lt_of_lt_of_le he (Subtype.coe_le_coe.mpr (cutProbAt_mono M β hrr' e))) y

lemma pairMassAt_eq_mark (M : SourceModelData) (β : ℝ≥0) (r : ℝ) :
    E1Sign.pairMassAt M β r = ∫⁻ u : Sym2 M.V → ℝ,
      clusterVol (atParameter (M.cutProbI41 β r) u) (0 : M.V) *
        ∑ y ∈ E1Sign.ballF M r, clusterVol (atParameter (M.cutProbI41 β r) u) y
        ∂(markMeasure M.V) := by
  rw [E1Sign.pairMassAt]
  change (∫⁻ ω, _ ∂(edgeMeasure (M.cutProbI41 β r))) = _
  rw [← markMeasure_map_atParameter]
  refine lintegral_map ?_ (measurable_atParameter _)
  exact (measurable_clusterVol (0 : M.V)).mul
    (Finset.measurable_sum _ fun y _ => measurable_clusterVol y)

lemma connMassAt_eq_mark (M : SourceModelData) (β : ℝ≥0) (r : ℝ) :
    E1Sign.connMassAt M β r = ∫⁻ u : Sym2 M.V → ℝ,
      clusterVol (atParameter (M.cutProbI41 β r) u) (0 : M.V) ^ 2 *
        ∑ y ∈ E1Sign.ballF M r,
          (cluster (atParameter (M.cutProbI41 β r) u) (0 : M.V)).indicator
            (fun _ => (1 : ℝ≥0∞)) y ∂(markMeasure M.V) := by
  rw [E1Sign.connMassAt]
  change (∫⁻ ω, _ ∂(edgeMeasure (M.cutProbI41 β r))) = _
  rw [← markMeasure_map_atParameter]
  refine lintegral_map ?_ (measurable_atParameter _)
  exact ((measurable_clusterVol (0 : M.V)).pow_const 2).mul
    (Finset.measurable_sum _ fun y _ =>
      measurable_const.indicator (measurableSet_cluster_mem (0 : M.V) y))

/-- Pair mass is globally radially monotone at every fixed intensity. -/
theorem pairMassAt_mono (M : SourceModelData) (β : ℝ≥0) :
    Monotone (E1Sign.pairMassAt M β) := by
  intro r r' hrr'
  rw [pairMassAt_eq_mark, pairMassAt_eq_mark]
  refine lintegral_mono fun u => ?_
  have hvol : ∀ y : M.V, clusterVol (atParameter (M.cutProbI41 β r) u) y ≤
      clusterVol (atParameter (M.cutProbI41 β r') u) y :=
    fun y => clusterVol_atParameter_monoAt M β hrr' u y
  have hsum1 : ∑ y ∈ E1Sign.ballF M r, clusterVol (atParameter (M.cutProbI41 β r) u) y ≤
      ∑ y ∈ E1Sign.ballF M r, clusterVol (atParameter (M.cutProbI41 β r') u) y :=
    Finset.sum_le_sum fun y _ => hvol y
  have hsum2 : ∑ y ∈ E1Sign.ballF M r, clusterVol (atParameter (M.cutProbI41 β r') u) y ≤
      ∑ y ∈ E1Sign.ballF M r', clusterVol (atParameter (M.cutProbI41 β r') u) y :=
    Finset.sum_le_sum_of_subset_of_nonneg (M.ballF_mono hrr') (fun _ _ _ => zero_le)
  exact mul_le_mul' (hvol 0) (hsum1.trans hsum2)

/-- Connected window mass is globally radially monotone at every fixed intensity. -/
theorem connMassAt_mono (M : SourceModelData) (β : ℝ≥0) :
    Monotone (E1Sign.connMassAt M β) := by
  intro r r' hrr'
  rw [connMassAt_eq_mark, connMassAt_eq_mark]
  refine lintegral_mono fun u => ?_
  have hle : atParameter (M.cutProbI41 β r) u ≤ atParameter (M.cutProbI41 β r') u := by
    intro e he
    exact lt_of_lt_of_le he (Subtype.coe_le_coe.mpr (cutProbAt_mono M β hrr' e))
  have hvol : ∀ y : M.V, clusterVol (atParameter (M.cutProbI41 β r) u) y ≤
      clusterVol (atParameter (M.cutProbI41 β r') u) y :=
    fun y => clusterVol_atParameter_monoAt M β hrr' u y
  have hcl : cluster (atParameter (M.cutProbI41 β r) u) (0 : M.V) ⊆
      cluster (atParameter (M.cutProbI41 β r') u) (0 : M.V) := cluster_mono hle 0
  have hsum1 : ∑ y ∈ E1Sign.ballF M r,
      (cluster (atParameter (M.cutProbI41 β r) u) (0 : M.V)).indicator
        (fun _ => (1 : ℝ≥0∞)) y ≤ ∑ y ∈ E1Sign.ballF M r,
      (cluster (atParameter (M.cutProbI41 β r') u) (0 : M.V)).indicator
        (fun _ => (1 : ℝ≥0∞)) y := by
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : y ∈ cluster (atParameter (M.cutProbI41 β r) u) (0 : M.V)
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hcl hy)]
    · rw [Set.indicator_of_notMem hy]
      exact zero_le
  have hsum2 : ∑ y ∈ E1Sign.ballF M r,
      (cluster (atParameter (M.cutProbI41 β r') u) (0 : M.V)).indicator
        (fun _ => (1 : ℝ≥0∞)) y ≤ ∑ y ∈ E1Sign.ballF M r',
      (cluster (atParameter (M.cutProbI41 β r') u) (0 : M.V)).indicator
        (fun _ => (1 : ℝ≥0∞)) y :=
    Finset.sum_le_sum_of_subset_of_nonneg (M.ballF_mono hrr') (fun _ _ _ => zero_le)
  exact mul_le_mul' (pow_le_pow_left' (hvol 0) 2) (hsum1.trans hsum2)

/-- The first cutoff moment is at most the second, since the root cluster contains its root. -/
theorem cutMomentAt_one_le_two (M : SourceModelData) (β : ℝ≥0) (r : ℝ) :
    M.cutMomentAt β 1 r ≤ M.cutMomentAt β 2 r := by
  refine lintegral_mono fun ω => ?_
  have h1 : (1 : ℝ≥0∞) ≤ clusterVol ω (0 : M.V) := by
    rw [clusterVol_eq_tsum]
    have h := ENNReal.le_tsum
      (f := fun w : M.V => (cluster ω (0 : M.V)).indicator (fun _ => (1 : ℝ≥0∞)) w) (0 : M.V)
    rwa [Set.indicator_of_mem (cluster_mem_self ω (0 : M.V))] at h
  calc (clusterVol ω (0 : M.V)) ^ 1 = clusterVol ω (0 : M.V) * 1 := by rw [pow_one, mul_one]
    _ ≤ clusterVol ω (0 : M.V) * clusterVol ω (0 : M.V) := mul_le_mul_right h1 _
    _ = (clusterVol ω (0 : M.V)) ^ 2 := by rw [pow_two]

theorem cutMomentAt_one_ne_top_of_two (M : SourceModelData) (β : ℝ≥0) {r : ℝ}
    (h2 : M.cutMomentAt β 2 r ≠ ⊤) : M.cutMomentAt β 1 r ≠ ⊤ :=
  ne_top_of_le_ne_top h2 (cutMomentAt_one_le_two M β r)

/-- A second cutoff moment bounds the arbitrary-intensity pair mass by an explicit finite sum. -/
theorem pairMassAt_le_secondMoment (M : SourceModelData) (β : ℝ≥0) (r : ℝ) :
    E1Sign.pairMassAt M β r ≤ ((M.ball r).ncard : ℝ≥0∞) *
      (M.cutMomentAt β 2 r + M.cutMomentAt β 2 r) := by
  simp only [E1Sign.pairMassAt, Finset.mul_sum]
  calc ∫⁻ ω, (∑ y ∈ E1Sign.ballF M r,
        clusterVol ω (0 : M.V) * clusterVol ω y) ∂(M.cutLawAt β r) =
      ∑ y ∈ E1Sign.ballF M r, ∫⁻ ω,
        clusterVol ω (0 : M.V) * clusterVol ω y ∂(M.cutLawAt β r) :=
      lintegral_finsetSum _ (fun y _ =>
        (measurable_clusterVol (0 : M.V)).mul (measurable_clusterVol y))
    _ ≤ ∑ y ∈ E1Sign.ballF M r, ∫⁻ ω,
        (clusterVol ω (0 : M.V) ^ 2 + clusterVol ω y ^ 2) ∂(M.cutLawAt β r) := by
      refine Finset.sum_le_sum fun y _ => lintegral_mono fun ω => ?_
      simpa only [pow_one] using PivotFlux.pow_mul_pow_le_add_pow
        (clusterVol ω (0 : M.V)) (clusterVol ω y) 1 1
    _ = ((M.ball r).ncard : ℝ≥0∞) *
        (M.cutMomentAt β 2 r + M.cutMomentAt β 2 r) := by
      have hterm : ∀ y ∈ E1Sign.ballF M r,
          (∫⁻ ω, (clusterVol ω (0 : M.V) ^ 2 + clusterVol ω y ^ 2) ∂(M.cutLawAt β r)) =
            M.cutMomentAt β 2 r + M.cutMomentAt β 2 r := by
        intro y _
        rw [lintegral_add_left ((measurable_clusterVol (0 : M.V)).pow_const 2),
          M.lintegral_clusterVol_pow_vertex_at β r y 2]
        rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, E1Sign.card_ballF, nsmul_eq_mul]

theorem pairMassAt_ne_top_of_secondMoment (M : SourceModelData) (β : ℝ≥0) {r : ℝ}
    (h2 : M.cutMomentAt β 2 r ≠ ⊤) : E1Sign.pairMassAt M β r ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (pairMassAt_le_secondMoment M β r)
  exact ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr ⟨h2, h2⟩)

theorem connMassAt_ne_top_of_secondMoment (M : SourceModelData) (β : ℝ≥0) {r : ℝ}
    (h2 : M.cutMomentAt β 2 r ≠ ⊤) : E1Sign.connMassAt M β r ≠ ⊤ := by
  have hp := pairMassAt_ne_top_of_secondMoment M β h2
  rw [pairMassAt_eq_connMassAt_add_exclMassAt] at hp
  exact (ENNReal.add_ne_top.1 hp).1

theorem exclMassAt_ne_top_of_secondMoment (M : SourceModelData) (β : ℝ≥0) {r : ℝ}
    (h2 : M.cutMomentAt β 2 r ≠ ⊤) : exclMassAt M β r ≠ ⊤ := by
  have hp := pairMassAt_ne_top_of_secondMoment M β h2
  rw [pairMassAt_eq_connMassAt_add_exclMassAt] at hp
  exact (ENNReal.add_ne_top.1 hp).2

theorem measurable_pairMassAtReal (M : SourceModelData) (β : ℝ≥0) :
    Measurable fun r : ℝ => (E1Sign.pairMassAt M β r).toReal := by
  exact ENNReal.measurable_toReal.comp (pairMassAt_mono M β).measurable

theorem measurable_connMassAtReal (M : SourceModelData) (β : ℝ≥0) :
    Measurable fun r : ℝ => (E1Sign.connMassAt M β r).toReal := by
  exact ENNReal.measurable_toReal.comp (connMassAt_mono M β).measurable

theorem measurable_cutMassRealAt (M : SourceModelData) (β : ℝ≥0) :
    Measurable (cutMassRealAt M β) := by
  have hmono : Monotone fun r : ℝ => M.cutMassAtBeta β r 0 :=
    fun _ _ h => M.cutMassAtBeta_mono_radius β h
  exact ENNReal.measurable_toReal.comp hmono.measurable

/-- Measurability is algebraic once m7's actual definitions are unfolded. -/
theorem measurable_cutE1At (M : SourceModelData) (β : ℝ≥0) :
    Measurable (PivotFlux.cutE1At M β) := by
  have hA := measurable_cutMassRealAt M β
  have hS := measurable_pairMassAtReal M β
  have hT := measurable_connMassAtReal M β
  have hb := CutoffDefect.measurable_ball_ncard M
  unfold PivotFlux.cutE1At PercLib.CriticalLRP.VolumeMoments.cE1
  measurability

theorem measurable_cutErrorAt (M : SourceModelData) (β : ℝ≥0) :
    Measurable (PivotFlux.cutErrorAt M β) := by
  exact measurable_const.sub ((measurable_const.sub (I420Case3.measurable_cutE0 M)).mul
    (measurable_const.sub (measurable_cutE1At M β)))

theorem exclScalarAt_eq_pair_sub_conn (M : SourceModelData) (β : ℝ≥0) {r : ℝ}
    (hT : E1Sign.connMassAt M β r ≠ ⊤) (hE : exclMassAt M β r ≠ ⊤) :
    exclScalarAt M β r =
      (E1Sign.pairMassAt M β r).toReal - (E1Sign.connMassAt M β r).toReal := by
  have hsplit : (E1Sign.pairMassAt M β r).toReal =
      (E1Sign.connMassAt M β r).toReal + exclScalarAt M β r := by
    rw [pairMassAt_eq_connMassAt_add_exclMassAt, ENNReal.toReal_add hT hE]
    rfl
  rw [hsplit]
  ring

/-- The excluded mass normalized by `|B_r| χ²` is exactly m7's `1 - cutE1At`. -/
theorem exclScalarAt_eq_norm_one_sub_cutE1At (M : SourceModelData) (β : ℝ≥0) {r : ℝ}
    (hr : 0 ≤ r) (h2 : M.cutMomentAt β 2 r ≠ ⊤) :
    exclScalarAt M β r = ((M.ball r).ncard : ℝ) * (M.cutMassAtBeta β r 0).toReal ^ 2 *
      (1 - PivotFlux.cutE1At M β r) := by
  have hA : M.cutMassAtBeta β r 0 ≠ ⊤ := by
    rw [cutMassAtBeta_eq_cutMomentAt]
    exact cutMomentAt_one_ne_top_of_two M β h2
  have h1 : M.cutMomentAt β 1 r ≠ ⊤ := by
    rw [← cutMassAtBeta_eq_cutMomentAt]
    exact hA
  have hA1 : (1 : ℝ) ≤ (M.cutMassAtBeta β r 0).toReal := by
    have h := ENNReal.toReal_mono hA (M.one_le_cutMassAtBeta β r 0)
    simpa using h
  have hApos : 0 < (M.cutMassAtBeta β r 0).toReal := by linarith
  have hzero : (0 : M.V) ∈ M.ball r := by
    change M.S.ρ (toVec (0 : M.V)) ≤ r
    have h0 : toVec (0 : M.V) = 0 := by funext i; simp [toVec]
    rw [h0, M.S.ρ_zero]
    exact hr
  have hbpos : 0 < (M.ball r).ncard := (Set.ncard_pos (M.finite_ball r)).mpr ⟨0, hzero⟩
  have hbR : 0 < ((M.ball r).ncard : ℝ) := by exact_mod_cast hbpos
  have hT := connMassAt_ne_top_of_secondMoment M β h2
  have hE := exclMassAt_ne_top_of_secondMoment M β h2
  have hST := exclScalarAt_eq_pair_sub_conn M β hT hE
  have hbA : ((M.ball r).ncard : ℝ) * (M.cutMassAtBeta β r 0).toReal ^ 2 ≠ 0 :=
    ne_of_gt (by positivity)
  rw [PivotFlux.cutE1At, hST]
  simp only [VolumeMoments.cE1]
  field_simp
  ring

/-- At arbitrary intensity the scalar Russo value is m7's exact standardized ODE value. -/
theorem rhsScalarAt_eq_ode (M : SourceModelData) (β : ℝ≥0) {t : ℝ}
    (ht : 0 < t) (h2 : M.cutMomentAt β 2 t ≠ ⊤) :
    rhsScalarAt M β t = (1 - PivotFlux.cutErrorAt M β t) * (β : ℝ) *
      t ^ (-M.α - 1) * (M.cutMassAtBeta β t 0).toReal ^ 2 := by
  have hA : M.cutMassAtBeta β t 0 ≠ ⊤ := by
    rw [cutMassAtBeta_eq_cutMomentAt]
    exact cutMomentAt_one_ne_top_of_two M β h2
  have hA1 : (1 : ℝ) ≤ (M.cutMassAtBeta β t 0).toReal := by
    have h := ENNReal.toReal_mono hA (M.one_le_cutMassAtBeta β t 0)
    simpa using h
  have hApos : 0 < (M.cutMassAtBeta β t 0).toReal := by linarith
  have hzero : (0 : M.V) ∈ M.ball t := by
    change M.S.ρ (toVec (0 : M.V)) ≤ t
    have h0 : toVec (0 : M.V) = 0 := by funext i; simp [toVec]
    rw [h0, M.S.ρ_zero]
    exact ht.le
  have hbpos : 0 < (M.ball t).ncard := (Set.ncard_pos (M.finite_ball t)).mpr ⟨0, hzero⟩
  have hbR : 0 < ((M.ball t).ncard : ℝ) := by exact_mod_cast hbpos
  have hST := exclScalarAt_eq_pair_sub_conn M β
    (connMassAt_ne_top_of_secondMoment M β h2) (exclMassAt_ne_top_of_secondMoment M β h2)
  have hEbar : VolumeMoments.oneSubEbar1 (PivotFlux.cutE1At M β t)
      |deriv M.K t| ((M.ball t).ncard : ℝ) t M.α =
      (1 - PivotFlux.cutE0 M t) * (1 - PivotFlux.cutE1At M β t) := by
    unfold VolumeMoments.oneSubEbar1 PivotFlux.cutE1At PivotFlux.cutE0
      VolumeMoments.oneSubE0
    ring
  have hkey := VolumeMoments.first_moment_ODE_of_pivot
    (A := (M.cutMassAtBeta β t 0).toReal) (S := (E1Sign.pairMassAt M β t).toReal)
    (T := (E1Sign.connMassAt M β t).toReal) (b := ((M.ball t).ncard : ℝ))
    (J := |deriv M.K t|) (β := (β : ℝ)) (r := t) (α := M.α) hApos hbR ht
  have hcoef : (1 - PivotFlux.cutErrorAt M β t) =
      VolumeMoments.oneSubEbar1 (PivotFlux.cutE1At M β t)
        |deriv M.K t| ((M.ball t).ncard : ℝ) t M.α := by
    rw [hEbar, PivotFlux.cutErrorAt]
    ring
  rw [rhsScalarAt, hST, hcoef, ← abs_of_nonpos (M.deriv_K_nonpos ht)]
  exact hkey

end PercLib.CriticalLRP.I49AllSubcritical

#print axioms PercLib.CriticalLRP.I49AllSubcritical.measurable_cutErrorAt
#print axioms PercLib.CriticalLRP.I49AllSubcritical.rhsScalarAt_eq_ode


@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I49AllSubcritical

open Orchestration

lemma cutMassRealAt_le_of_le (M : SourceModelData) (β : ℝ≥0) {r r' : ℝ}
    (hrr' : r ≤ r') (hfin : M.cutMassAtBeta β r' 0 ≠ ⊤) :
    cutMassRealAt M β r ≤ cutMassRealAt M β r' := by
  exact ENNReal.toReal_mono hfin (M.cutMassAtBeta_mono_radius β hrr')

theorem intervalIntegral_sMomentInfFluxAt_singleton_eq_cutTwoPointAt_sub_of_kdiff
    (M : SourceModelData) (β : ℝ≥0) (y : M.V)
    (S : ℕ → Finset (Sym2 M.V)) (hSmono : Monotone S)
    (hS : ∀ e : Sym2 M.V, ∃ n, e ∈ S n)
    {I : Set ℝ} {a b : ℝ} (hsubI : Set.uIcc a b ⊆ I)
    (hoff : ∀ r ∈ I, r ∉ M.cornerRadii)
    (hKd : ∀ r ∈ I, DifferentiableAt ℝ M.K r)
    (hdom : ∀ r ∈ I, Summable fun e : Sym2 M.V =>
      |cutEdgeDerivAt M β r e| * (2 * (M.cutLawAt β r).real
        {ω : Config M.V | e ∈ touchSet ω (0 : M.V)}))
    (hboundint : IntervalIntegrable
      (sMomentWeight (0 : M.V) ({y} : Finset M.V) (fun _ => (1 : ℝ))
        (M.cutProbI41 β) (cutEdgeDerivAt M β)) volume a b)
    (hmeasK : ∀ k : ℕ, AEStronglyMeasurable (windowFluxOf (0 : M.V)
      (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V))
        S (M.cutProbI41 β) (cutEdgeDerivAt M β) k) volume) :
    ∫ r in a..b, sMomentInfFlux (0 : M.V) ({y} : Finset M.V) (fun _ => (1 : ℝ))
        (M.cutProbI41 β) (cutEdgeDerivAt M β) r
      = cutTwoPointAt M β b (0 : M.V) y - cutTwoPointAt M β a (0 : M.V) y := by
  classical
  let m : ℝ := ∑ x ∈ ({y} : Finset M.V), |(1 : ℝ)|
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hbound : ∀ ω : Config M.V,
      |sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V) ω| ≤ m := by
    intro ω
    exact abs_sMomentTrunc_le (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V) ω
  have hbint : IntervalIntegrable (pivotalWeightOf (0 : M.V) m
      (M.cutProbI41 β) (cutEdgeDerivAt M β)) volume a b := by
    exact hboundint
  have hmain := intervalIntegral_infFluxOf_eq_sub (V := M.V) (o := (0 : M.V))
    S hSmono hS (M.cutProbI41 β) (cutEdgeDerivAt M β)
    (g := sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V))
    (m := m) hm hbound (measurable_sMomentTrunc _ _ _) (sMomentTrunc_dep _ _ _)
    (fun ω => by
      simpa only [cutFun] using tendsto_sMomentTrunc_cutConfig S hSmono hS
        (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V) ω)
    hsubI
    (fun e r hr => hasDerivAt_cutProbAt_off M β (hoff r hr) (hKd r hr) e)
    (fun r hr => by
      simpa [m, ← cutLawAt_eq_edgeMeasure M β] using hdom r hr)
    hbint hmeasK
  simpa only [sMomentInfFlux, ← cutLawAt_eq_edgeMeasure M β,
    integral_sMomentTrunc_singletonAt M β] using hmain

#print axioms PercLib.CriticalLRP.I49AllSubcritical.intervalIntegral_sMomentInfFluxAt_singleton_eq_cutTwoPointAt_sub_of_kdiff

theorem lintegral_tsum_sMomentInfFluxAt_eq_ofReal_sub_of_kdiff
    (M : SourceModelData) (β : ℝ≥0)
    (T : ℕ → Finset M.V) (hTmono : Monotone T) (hT : ∀ y : M.V, ∃ n, y ∈ T n)
    (S : ℕ → Finset (Sym2 M.V)) (hSmono : Monotone S) (hS : ∀ e : Sym2 M.V, ∃ n, e ∈ S n)
    {I : Set ℝ} {a b : ℝ} (hab : a ≤ b) (hsub : Set.uIcc a b ⊆ I)
    (hoff : ∀ r ∈ I, r ∉ M.cornerRadii)
    (hKd : ∀ r ∈ I, DifferentiableAt ℝ M.K r)
    (hdom : ∀ r ∈ I, Summable fun e : Sym2 M.V =>
      |cutEdgeDerivAt M β r e| * (2 * (M.cutLawAt β r).real {ω : Config M.V | e ∈ touchSet ω (0 : M.V)}))
    (hboundint : ∀ y : M.V, IntervalIntegrable
      (sMomentWeight (0 : M.V) {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β)) volume a b)
    (hmeasK : ∀ y : M.V, ∀ k : ℕ, AEStronglyMeasurable (windowFluxOf (0 : M.V)
      (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) {y}) S (M.cutProbI41 β) (cutEdgeDerivAt M β) k) volume)
    (hfin : ∀ r ∈ Set.uIcc a b, M.cutMassAtBeta β r 0 ≠ ⊤)
    (hfluxint : ∀ y : M.V, IntervalIntegrable (fun r =>
      sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r) volume a b)
    (hfluxnn : ∀ y : M.V, ∀ r ∈ Set.Ioc a b, 0 ≤
      sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r) :
    ∫⁻ r in Set.Ioc a b, (∑' y : M.V, ENNReal.ofReal
        (sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r))
      = ENNReal.ofReal (cutMassRealAt M β b - cutMassRealAt M β a) := by
  classical
  -- the exhaustion is cofinal for finite vertex sets
  have hTfin : ∀ s : Finset M.V, ∃ n, s ⊆ T n := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨0, Finset.empty_subset _⟩
    | insert y s _ ih =>
      obtain ⟨n₁, h₁⟩ := hT y
      obtain ⟨n₂, h₂⟩ := ih
      refine ⟨max n₁ n₂, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hTmono (le_max_left _ _) h₁
      · exact hTmono (le_max_right _ _) (h₂ hx)
  have htendT : Tendsto T atTop atTop := tendsto_atTop_atTop.mpr fun s => by
    obtain ⟨n, hn⟩ := hTfin s
    exact ⟨n, fun m hm => hn.trans (hTmono hm)⟩
  have hsum_int : ∀ A : Finset M.V, IntervalIntegrable (fun r => ∑ y ∈ A,
      sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r) volume a b := by
    intro A
    have h := IntervalIntegrable.sum A (f := fun y r =>
      sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r)
      (fun y _ => hfluxint y)
    have hfun : (∑ i ∈ A, (fun r =>
        sMomentInfFlux (0 : M.V) {i} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r))
        = fun r => ∑ i ∈ A,
            sMomentInfFlux (0 : M.V) {i} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r := by
      funext r
      rw [Finset.sum_apply]
    rw [hfun] at h
    exact h
  -- finite vertex sums of the integrated per-vertex identities
  have hIdN : ∀ N : ℕ, ∫ r in a..b,
      (∑ y ∈ T N, sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r)
      = (∑ y ∈ T N, cutTwoPointAt M β b 0 y) - (∑ y ∈ T N, cutTwoPointAt M β a 0 y) := by
    intro N
    calc
      (∫ r in a..b, ∑ y ∈ T N,
          sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r)
          = ∑ y ∈ T N, ∫ r in a..b,
            sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r := by
              apply intervalIntegral.integral_finsetSum
              intro y _
              exact hfluxint y
      _ = ∑ y ∈ T N, (cutTwoPointAt M β b (0 : M.V) y - cutTwoPointAt M β a (0 : M.V) y) := by
            apply Finset.sum_congr rfl
            intro y _
            exact intervalIntegral_sMomentInfFluxAt_singleton_eq_cutTwoPointAt_sub_of_kdiff M β y
              S hSmono hS hsub hoff hKd hdom
              (hboundint y) (hmeasK y)
      _ = (∑ y ∈ T N, cutTwoPointAt M β b 0 y) - (∑ y ∈ T N, cutTwoPointAt M β a 0 y) := by
            rw [Finset.sum_sub_distrib]
  -- the two endpoint limits
  have hlim : ∀ r : ℝ, r ∈ Set.uIcc a b →
      Tendsto (fun N => ∑ y ∈ T N, cutTwoPointAt M β r 0 y) atTop (𝓝 (cutMassRealAt M β r)) := by
    intro r hr
    have hsumm := summable_cutTwoPointAt_of_finite M β (hfin r hr)
    have h := hsumm.hasSum.comp htendT
    rw [← cutMassRealAt_eq_tsum_cutTwoPointAt M β (hfin r hr)] at h
    exact h
  have hconv : Tendsto (fun N => ∫ r in a..b,
      (∑ y ∈ T N, sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r))
      atTop (𝓝 (cutMassRealAt M β b - cutMassRealAt M β a)) := by
    have hsub' : Tendsto (fun N => (∑ y ∈ T N, cutTwoPointAt M β b 0 y) -
        (∑ y ∈ T N, cutTwoPointAt M β a 0 y)) atTop (𝓝 (cutMassRealAt M β b - cutMassRealAt M β a)) :=
      (hlim b Set.right_mem_uIcc).sub (hlim a Set.left_mem_uIcc)
    simpa only [hIdN] using hsub'
  -- monotone convergence
  have hmain := lintegral_iSup_ofReal_eq_ofReal_of_tendsto_intervalIntegral (f' := fun N r =>
      ∑ y ∈ T N, sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r)
    hab (fun N => hsum_int (T N))
    (fun N x hx => Finset.sum_nonneg fun y _ => hfluxnn y x hx)
    (fun x hx => monotone_nat_of_le_succ fun N => by
      refine Finset.sum_le_sum_of_subset_of_nonneg (hTmono (Nat.le_succ N)) ?_
      intro y _ _
      exact hfluxnn y x hx)
    hconv
  -- identify the supremum with the `y`-series
  have hstep : ∀ r ∈ Set.Ioc a b, (⨆ N, ENNReal.ofReal (∑ y ∈ T N,
      sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r))
      = ∑' y : M.V, ENNReal.ofReal
          (sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r) := by
    intro r hr
    have h1 : ∀ N, ENNReal.ofReal (∑ y ∈ T N,
        sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r)
        = ∑ y ∈ T N, ENNReal.ofReal
            (sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r) :=
      fun N => ENNReal.ofReal_sum_of_nonneg (fun y _ => hfluxnn y r hr)
    simp only [h1]
    rw [ENNReal.tsum_eq_iSup_sum]
    refine le_antisymm (iSup_le fun N => le_iSup (fun s : Finset M.V => ∑ y ∈ s,
      ENNReal.ofReal (sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r))
      (T N)) (iSup_le fun s => ?_)
    obtain ⟨N, hNs⟩ := hTfin s
    exact le_iSup_of_le N (Finset.sum_le_sum_of_subset_of_nonneg hNs fun y _ _ => zero_le)
  have hfin' : ∫⁻ r in Set.Ioc a b, (⨆ N, ENNReal.ofReal (∑ y ∈ T N,
      sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r))
      = ∫⁻ r in Set.Ioc a b, (∑' y : M.V, ENNReal.ofReal
          (sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hstep r hr
  rw [← hfin']
  exact hmain

#print axioms PercLib.CriticalLRP.I49AllSubcritical.lintegral_tsum_sMomentInfFluxAt_eq_ofReal_sub_of_kdiff

theorem intervalIntegral_tsum_sMomentInfFluxAt_eq_sub_of_kdiff
    (M : SourceModelData) (β : ℝ≥0)
    (T : ℕ → Finset M.V) (hTmono : Monotone T) (hT : ∀ y : M.V, ∃ n, y ∈ T n)
    (S : ℕ → Finset (Sym2 M.V)) (hSmono : Monotone S) (hS : ∀ e : Sym2 M.V, ∃ n, e ∈ S n)
    {I : Set ℝ} {a b : ℝ} (hab : a ≤ b) (hsub : Set.uIcc a b ⊆ I)
    (_ha0 : 0 < a)
    (hoff : ∀ r ∈ I, r ∉ M.cornerRadii)
    (hKd : ∀ r ∈ I, DifferentiableAt ℝ M.K r)
    (hdom : ∀ r ∈ I, Summable fun e : Sym2 M.V =>
      |cutEdgeDerivAt M β r e| * (2 * (M.cutLawAt β r).real {ω : Config M.V | e ∈ touchSet ω (0 : M.V)}))
    (hboundint : ∀ y : M.V, IntervalIntegrable
      (sMomentWeight (0 : M.V) {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β)) volume a b)
    (hmeasK : ∀ y : M.V, ∀ k : ℕ, AEStronglyMeasurable (windowFluxOf (0 : M.V)
      (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) {y}) S (M.cutProbI41 β) (cutEdgeDerivAt M β) k) volume)
    (hfin : ∀ r ∈ Set.uIcc a b, M.cutMassAtBeta β r 0 ≠ ⊤)
    (hfluxint : ∀ y : M.V, IntervalIntegrable (fun r =>
      sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r) volume a b)
    (hfluxnn : ∀ y : M.V, ∀ r ∈ Set.Ioc a b, 0 ≤
      sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r)
    (hsummable : ∀ r ∈ Set.Ioc a b, Summable fun y : M.V =>
      sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r) :
    ∫ r in a..b, (∑' y : M.V,
        sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r)
      = cutMassRealAt M β b - cutMassRealAt M β a := by
  classical
  have hLin := lintegral_tsum_sMomentInfFluxAt_eq_ofReal_sub_of_kdiff M β T hTmono hT
    S hSmono hS hab hsub hoff hKd hdom hboundint hmeasK hfin hfluxint hfluxnn
  have hstep : ∀ r ∈ Set.Ioc a b, ENNReal.ofReal (∑' y : M.V,
        sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r)
      = ∑' y : M.V, ENNReal.ofReal
        (sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r) :=
    fun r hr => ENNReal.ofReal_tsum_of_nonneg (fun y => hfluxnn y r hr) (hsummable r hr)
  have hcongr : ∫⁻ r in Set.Ioc a b, ENNReal.ofReal ((∑' y : M.V,
        sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r))
      = ENNReal.ofReal (cutMassRealAt M β b - cutMassRealAt M β a) := by
    rw [← hLin]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hstep r hr
  have hnonneg : ∀ᵐ r ∂(volume.restrict (Set.Ioc a b)), 0 ≤ (∑' y : M.V,
      sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact tsum_nonneg fun y => hfluxnn y r hr
  have hmeas : AEStronglyMeasurable (fun r => ∑' y : M.V,
      sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r)
      (volume.restrict (Set.Ioc a b)) := by
    refine AEStronglyMeasurable.tsum fun y => ?_
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun k => (hmeasK y k).mono_measure Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hrI : r ∈ I := hsub (Set.Icc_subset_uIcc (Set.Ioc_subset_Icc_self hr))
    let m : ℝ := ∑ x ∈ ({y} : Finset M.V), |(1 : ℝ)|
    have hm : 0 ≤ m := by dsimp [m]; positivity
    have hbound : ∀ ω : Config M.V,
        |sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V) ω| ≤ m := by
      intro ω
      exact abs_sMomentTrunc_le (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V) ω
    simpa only [windowFluxOf, sMomentInfFlux, infFluxOf, ← cutLawAt_eq_edgeMeasure M β] using
      tendsto_windowFlux (M.cutLawAt β r) S hm hbound
        (measurable_sMomentTrunc _ _ _) (sMomentTrunc_dep _ _ _)
        (fun ω => by
          simpa only [cutFun] using tendsto_sMomentTrunc_cutConfig S hSmono hS
            (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V) ω)
        (cutEdgeDerivAt M β r) (by
          simpa [m, ← cutLawAt_eq_edgeMeasure M β] using hdom r hrI)
  have hmono : cutMassRealAt M β a ≤ cutMassRealAt M β b :=
    cutMassRealAt_le_of_le M β hab (hfin b Set.right_mem_uIcc)
  calc ∫ r in a..b, (∑' y : M.V,
        sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r)
      = ∫ r, (∑' y : M.V,
          sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r)
          ∂(volume.restrict (Set.Ioc a b)) := by
        rw [intervalIntegral.integral_of_le hab]
    _ = (∫⁻ r in Set.Ioc a b, ENNReal.ofReal ((∑' y : M.V,
          sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r))).toReal := by
        rw [integral_eq_lintegral_of_nonneg_ae hnonneg hmeas]
    _ = (ENNReal.ofReal (cutMassRealAt M β b - cutMassRealAt M β a)).toReal := by rw [hcongr]
    _ = cutMassRealAt M β b - cutMassRealAt M β a := ENNReal.toReal_ofReal (sub_nonneg.mpr hmono)

#print axioms PercLib.CriticalLRP.I49AllSubcritical.intervalIntegral_tsum_sMomentInfFluxAt_eq_sub_of_kdiff

end PercLib.CriticalLRP.I49AllSubcritical

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I49AllSubcritical

open Orchestration

attribute [local instance] Classical.propDecidable
attribute [local instance 2000] Classical.decEq

lemma abs_cutEdgeDerivAt_le (M : SourceModelData) (β : ℝ≥0) {r : ℝ}
    (hr : 0 < r) (e : Sym2 M.V) :
    |cutEdgeDerivAt M β r e| ≤ (β : ℝ) * (-(deriv M.K r)) := by
  induction e using Sym2.ind with
  | _ x y =>
    by_cases hxy : x = y
    · subst hxy
      rw [cutEdgeDerivAt_mk, ite_eq_left rfl, abs_zero]
      exact mul_nonneg β.coe_nonneg (M.neg_deriv_K_nonneg hr)
    · by_cases hdist : M.S.dist x y ≤ r
      · rw [cutEdgeDerivAt_mk, ite_eq_right hxy, ite_eq_left hdist]
        have hβ : 0 ≤ (β : ℝ) := β.coe_nonneg
        have hneg : 0 ≤ -(deriv M.K r) := M.neg_deriv_K_nonneg hr
        have hk : 0 ≤ FiniteVolume.cutoffProfile M.K r (M.S.dist x y) := by
          have h := M.cutKernel_nonneg r s(x, y)
          rwa [M.cutKernel_mk, ite_eq_right hxy] at h
        have harg : -((β : ℝ) * FiniteVolume.cutoffProfile M.K r (M.S.dist x y)) ≤ 0 :=
          neg_nonpos.mpr (mul_nonneg hβ hk)
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg hβ hneg) (Real.exp_nonneg _))]
        calc (β : ℝ) * (-(deriv M.K r)) *
              Real.exp (-((β : ℝ) * FiniteVolume.cutoffProfile M.K r (M.S.dist x y))) ≤
            (β : ℝ) * (-(deriv M.K r)) * 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr harg) (mul_nonneg hβ hneg)
        _ = (β : ℝ) * (-(deriv M.K r)) := mul_one _
      · rw [cutEdgeDerivAt_mk, ite_eq_right hxy, ite_eq_right hdist, abs_zero]
        exact mul_nonneg β.coe_nonneg (M.neg_deriv_K_nonneg hr)

lemma cutEdgeDerivAt_eq_zero_of_not_support (M : SourceModelData) (β : ℝ≥0)
    {r : ℝ} {e : Sym2 M.V} (h : ¬ inSupport M r e) : cutEdgeDerivAt M β r e = 0 := by
  induction e using Sym2.ind with
  | h x y =>
    by_cases hxy : x = y
    · rw [hxy, cutEdgeDerivAt_mk, ite_eq_left rfl]
    · by_cases hd : M.S.dist x y ≤ r
      · exact absurd ⟨x, y, hxy, rfl, hd⟩ h
      · rw [cutEdgeDerivAt_mk, ite_eq_right hxy, ite_eq_right hd]

lemma weight_incidentAt_le (M : SourceModelData) (β : ℝ≥0) {r : ℝ}
    (hr : 0 < r) (x : M.V) (u : Finset (Sym2 M.V)) :
    ∑ e ∈ u, |cutEdgeDerivAt M β r e| * (if x ∈ e then (1 : ℝ) else 0) ≤
      ((β : ℝ) * (-(deriv M.K r))) * ((M.ball r).ncard : ℝ) := by
  have hnn : 0 ≤ (β : ℝ) * (-(deriv M.K r)) :=
    mul_nonneg β.coe_nonneg (M.neg_deriv_K_nonneg hr)
  have hterm : ∀ e ∈ u, |cutEdgeDerivAt M β r e| * (if x ∈ e then (1 : ℝ) else 0) ≤
      ((β : ℝ) * (-(deriv M.K r))) *
        (if x ∈ e ∧ inSupport M r e then (1 : ℝ) else 0) := by
    intro e _
    by_cases hx : x ∈ e
    · by_cases hs : inSupport M r e
      · rw [ite_eq_left hx, ite_eq_left ⟨hx, hs⟩, mul_one, mul_one]
        exact abs_cutEdgeDerivAt_le M β hr e
      · rw [cutEdgeDerivAt_eq_zero_of_not_support M β hs, abs_zero, ite_eq_left hx, zero_mul]
        simp [hs]
    · rw [ite_eq_right hx, mul_zero]
      simp [hx]
  calc ∑ e ∈ u, |cutEdgeDerivAt M β r e| * (if x ∈ e then (1 : ℝ) else 0)
      ≤ ∑ e ∈ u, ((β : ℝ) * (-(deriv M.K r))) *
          (if x ∈ e ∧ inSupport M r e then (1 : ℝ) else 0) := Finset.sum_le_sum hterm
    _ = ((β : ℝ) * (-(deriv M.K r))) *
          ∑ e ∈ u, (if x ∈ e ∧ inSupport M r e then (1 : ℝ) else 0) := by rw [Finset.mul_sum]
    _ = ((β : ℝ) * (-(deriv M.K r))) *
          ((u.filter (fun e => x ∈ e ∧ inSupport M r e)).card : ℝ) := by
      rw [Finset.card_filter]
      push_cast
      rfl
    _ ≤ ((β : ℝ) * (-(deriv M.K r))) * ((M.ball r).ncard : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hnn
      convert M.card_filter_incidentSupport_le r x u using 1
      norm_cast
      congr 1
      ext e
      simp

set_option maxHeartbeats 800000 in
-- The expanded arbitrary-intensity incident sum has a large elaboration term.
lemma summable_weight_touch_of_incidentAt (M : SourceModelData) (β : ℝ≥0)
    {o : M.V} {r : ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hdeg : ∀ x : M.V, ∀ u : Finset (Sym2 M.V),
      ∑ e ∈ u, |cutEdgeDerivAt M β r e| * (if x ∈ e then (1 : ℝ) else 0) ≤ D)
    (hvol : ∫⁻ ω, clusterVol ω o ∂(M.cutLawAt β r) ≠ ⊤) :
    Summable fun e : Sym2 M.V =>
      |cutEdgeDerivAt M β r e| * (2 * (M.cutLawAt β r).real {ω | e ∈ touchSet ω o}) := by
  have hdd : 0 ≤ 2 * D := mul_nonneg (by norm_num) hD
  have hhdeg : ∀ x : M.V, ∀ u : Finset (Sym2 M.V),
      ∑ e ∈ u, |2 * cutEdgeDerivAt M β r e| * (if x ∈ e then (1 : ℝ) else 0) ≤ 2 * D := by
    intro x u
    have hh := hdeg x u
    have heq : (∑ e ∈ u, |2 * cutEdgeDerivAt M β r e| * (if x ∈ e then (1 : ℝ) else 0)) =
        2 * ∑ e ∈ u, |cutEdgeDerivAt M β r e| * (if x ∈ e then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num), mul_assoc]
    rw [heq]
    exact mul_le_mul_of_nonneg_left hh (by norm_num)
  refine summable_of_sum_le (c := (2 * D) * (∫⁻ ω, clusterVol ω o ∂(M.cutLawAt β r)).toReal)
    (fun e => by positivity) (fun u => ?_)
  have hdeg' : ∀ x : M.V, ∀ u : Finset (Sym2 M.V),
      ∑ e ∈ u, |2 * cutEdgeDerivAt M β r e| * (if x ∈ e then (1 : ℝ) else 0) ≤ 2 * D := by
    intro x u
    calc ∑ e ∈ u, |2 * cutEdgeDerivAt M β r e| * (if x ∈ e then (1 : ℝ) else 0)
        = ∑ e ∈ u, |2 * cutEdgeDerivAt M β r e| * (if x ∈ e then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> simp_all
      _ ≤ 2 * D := hhdeg x u
  have h := PercLib.CriticalLRP.sum_abs_weight_touch_le (o := o) (M.cutLawAt β r)
    (fun e => 2 * cutEdgeDerivAt M β r e) hdd hdeg' hvol u
  calc ∑ e ∈ u, |cutEdgeDerivAt M β r e| *
        (2 * (M.cutLawAt β r).real {ω | e ∈ touchSet ω o}) =
      ∑ e ∈ u, |2 * cutEdgeDerivAt M β r e| *
        (M.cutLawAt β r).real {ω | e ∈ touchSet ω o} := by
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
        ring
    _ ≤ (2 * D) * (∫⁻ ω, clusterVol ω o ∂(M.cutLawAt β r)).toReal := h

/-- The finite-edge Russo domination input at arbitrary intensity, from a finite first moment. -/
theorem summable_hdomAt_of_cutMoment (M : SourceModelData) (β : ℝ≥0) {r : ℝ}
    (hr : 0 < r) (hvol : M.cutMomentAt β 1 r ≠ ⊤) :
    Summable fun e : Sym2 M.V => |cutEdgeDerivAt M β r e| *
      (2 * (M.cutLawAt β r).real {ω | e ∈ touchSet ω (0 : M.V)}) := by
  refine summable_weight_touch_of_incidentAt M β
    (D := ((β : ℝ) * (-(deriv M.K r))) * ((M.ball r).ncard : ℝ))
    (mul_nonneg (mul_nonneg β.coe_nonneg (M.neg_deriv_K_nonneg hr)) (Nat.cast_nonneg _)) ?_
    (by simpa only [M.cutMomentAt_eq_lintegral_cutLawAt, pow_one] using hvol)
  intro x u
  convert weight_incidentAt_le M β hr x u using 1

lemma monotone_real_edgeMeasureAt (M : SourceModelData) (β : ℝ≥0)
    {A : Set (Config M.V)} (hA : MeasurableSet A) (hinc : IsIncreasing A) :
    Monotone fun r => (edgeMeasure (M.cutProbI41 β r)).real A := by
  intro r r' hrr'
  have hp : edgeMeasure (M.cutProbI41 β r) A ≤ edgeMeasure (M.cutProbI41 β r') A :=
    edgeMeasure_mono_of_le (fun e => cutProbAt_mono M β hrr' e) hA hinc
  exact ENNReal.toReal_mono (measure_ne_top _ _) hp

lemma measurable_real_edgeMeasureAt (M : SourceModelData) (β : ℝ≥0)
    {A : Set (Config M.V)} (hA : MeasurableSet A) (hinc : IsIncreasing A) :
    Measurable fun r => (edgeMeasure (M.cutProbI41 β r)).real A :=
  (monotone_real_edgeMeasureAt M β hA hinc).measurable

lemma cutEdgeDerivAt_eq_mul_one_sub_cutProb (M : SourceModelData) (β : ℝ≥0)
    {x y : M.V} (hxy : x ≠ y) (r : ℝ) :
    cutEdgeDerivAt M β r (Sym2.mk x y) = (β : ℝ) * (-(deriv M.K r)) *
      (1 - ((M.cutProbI41 β r (Sym2.mk x y) : unitInterval) : ℝ)) *
        (if M.S.dist x y ≤ r then (1 : ℝ) else 0) := by
  rw [cutEdgeDerivAt_mk, ite_eq_right hxy]
  by_cases h : M.S.dist x y ≤ r
  · rw [ite_eq_left h, ite_eq_left h, cutProbAt_coe_eq, M.cutKernel_offdiag r hxy]
    have he : (1 : ℝ) - (1 - Real.exp (-((β : ℝ) *
        FiniteVolume.cutoffProfile M.K r (M.S.dist x y)))) =
        Real.exp (-((β : ℝ) * FiniteVolume.cutoffProfile M.K r (M.S.dist x y))) := by ring
    rw [he, mul_one]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

lemma measurable_cutEdgeDerivAt (M : SourceModelData) (β : ℝ≥0) (e : Sym2 M.V) :
    Measurable fun r => cutEdgeDerivAt M β r e := by
  induction e using Sym2.ind with
  | h x y =>
    by_cases hxy : x = y
    · subst hxy
      have hzero : (fun r => cutEdgeDerivAt M β r (Sym2.mk x x)) = fun _ => (0 : ℝ) := by
        funext r
        rw [cutEdgeDerivAt_mk, ite_eq_left rfl]
      rw [hzero]
      exact measurable_const
    · have hpt : (fun r => cutEdgeDerivAt M β r (Sym2.mk x y)) =
          fun r => (β : ℝ) * (-(deriv M.K r)) *
            (1 - ((M.cutProbI41 β r (Sym2.mk x y) : unitInterval) : ℝ)) *
              (if M.S.dist x y ≤ r then (1 : ℝ) else 0) := by
        funext r
        exact cutEdgeDerivAt_eq_mul_one_sub_cutProb M β hxy r
      rw [hpt]
      refine Measurable.mul (Measurable.mul (Measurable.mul measurable_const
        (measurable_deriv M.K).neg) ?_) ?_
      · exact measurable_const.sub
          (show Monotone (fun r => ((M.cutProbI41 β r (Sym2.mk x y) : unitInterval) : ℝ))
            from fun _ _ h => Subtype.coe_le_coe.mpr (cutProbAt_mono M β h _)).measurable
      · exact Measurable.indicator measurable_const measurableSet_Ici

lemma measurable_pivotalFlux_singletonAt (M : SourceModelData) (β : ℝ≥0)
    (y : M.V) (e : Sym2 M.V) :
    Measurable fun r => pivotalFlux (edgeMeasure (M.cutProbI41 β r))
      (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V)) e := by
  classical
  set E : Set (Config M.V) := {σ : Config M.V | y ∈ cluster σ (0 : M.V)} with hEdef
  have hE : MeasurableSet E := measurableSet_cluster_mem (0 : M.V) y
  have hEinc : IsIncreasing E := isIncreasing_cluster_mem (0 : M.V) y
  have h₁ : MeasurableSet (M.rawOpenEvent e E) := M.measurableSet_rawOpenEvent e hE
  have h₂ : MeasurableSet (M.rawClosedEvent e E) := M.measurableSet_rawClosedEvent e hE
  have h₁inc : IsIncreasing (M.rawOpenEvent e E) := M.isIncreasing_rawOpenEvent e hEinc
  have h₂inc : IsIncreasing (M.rawClosedEvent e E) := M.isIncreasing_rawClosedEvent e hEinc
  have hg : sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V) =
      E.indicator (fun _ => (1 : ℝ)) := by rw [M.sMomentTrunc_singleton_as_indicator y, hEdef]
  have hpt : ∀ r : ℝ, pivotalFlux (edgeMeasure (M.cutProbI41 β r))
      (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V)) e =
      (edgeMeasure (M.cutProbI41 β r)).real (M.rawOpenEvent e E) -
        (edgeMeasure (M.cutProbI41 β r)).real (M.rawClosedEvent e E) := by
    intro r
    have : IsProbabilityMeasure (edgeMeasure (M.cutProbI41 β r)) := inferInstance
    rw [pivotalFlux, hg]
    exact M.integral_flipDiff_indicator (edgeMeasure (M.cutProbI41 β r)) e hE
  rw [show (fun r => pivotalFlux (edgeMeasure (M.cutProbI41 β r))
      (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V)) e) =
      fun r => (edgeMeasure (M.cutProbI41 β r)).real (M.rawOpenEvent e E) -
        (edgeMeasure (M.cutProbI41 β r)).real (M.rawClosedEvent e E) from funext hpt]
  exact (measurable_real_edgeMeasureAt M β h₁ h₁inc).sub
    (measurable_real_edgeMeasureAt M β h₂ h₂inc)

lemma measurable_pivotalFlux_cutFun_singletonAt (M : SourceModelData) (β : ℝ≥0)
    (S : Finset (Sym2 M.V)) (y : M.V) (e : Sym2 M.V) :
    Measurable fun r => pivotalFlux (edgeMeasure (M.cutProbI41 β r))
      (cutFun S (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V))) e := by
  classical
  set E : Set (Config M.V) := {σ : Config M.V | y ∈ cluster σ (0 : M.V)} with hEdef
  have hE : MeasurableSet E := measurableSet_cluster_mem (0 : M.V) y
  have hEinc : IsIncreasing E := isIncreasing_cluster_mem (0 : M.V) y
  have h₁ : MeasurableSet (M.forcedOpenEvent S e E) := M.measurableSet_forcedOpenEvent S e hE
  have h₂ : MeasurableSet (M.forcedClosedEvent S e E) := M.measurableSet_forcedClosedEvent S e hE
  have h₁inc : IsIncreasing (M.forcedOpenEvent S e E) := M.isIncreasing_forcedOpenEvent S e hEinc
  have h₂inc : IsIncreasing (M.forcedClosedEvent S e E) :=
    M.isIncreasing_forcedClosedEvent S e hEinc
  have hg : cutFun S (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V)) =
      cutFun S (E.indicator (fun _ => (1 : ℝ))) := by
    rw [M.sMomentTrunc_singleton_as_indicator y, hEdef]
  have hpt : ∀ r : ℝ, pivotalFlux (edgeMeasure (M.cutProbI41 β r))
      (cutFun S (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V))) e =
      (edgeMeasure (M.cutProbI41 β r)).real (M.forcedOpenEvent S e E) -
        (edgeMeasure (M.cutProbI41 β r)).real (M.forcedClosedEvent S e E) := by
    intro r
    have : IsProbabilityMeasure (edgeMeasure (M.cutProbI41 β r)) := inferInstance
    rw [pivotalFlux, hg]
    exact M.integral_flipDiff_cutFun_indicator (edgeMeasure (M.cutProbI41 β r)) S e hE
  rw [show (fun r => pivotalFlux (edgeMeasure (M.cutProbI41 β r))
      (cutFun S (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V))) e) =
      fun r => (edgeMeasure (M.cutProbI41 β r)).real (M.forcedOpenEvent S e E) -
        (edgeMeasure (M.cutProbI41 β r)).real (M.forcedClosedEvent S e E) from funext hpt]
  exact (measurable_real_edgeMeasureAt M β h₁ h₁inc).sub
    (measurable_real_edgeMeasureAt M β h₂ h₂inc)

lemma measurable_windowFluxOf_singletonAt (M : SourceModelData) (β : ℝ≥0)
    (y : M.V) (S : ℕ → Finset (Sym2 M.V)) (k : ℕ) :
    Measurable fun r => windowFluxOf (0 : M.V)
      (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V))
      S (M.cutProbI41 β) (cutEdgeDerivAt M β) k r := by
  have hterm : ∀ e ∈ S k, Measurable fun r => cutEdgeDerivAt M β r e *
      pivotalFlux (edgeMeasure (M.cutProbI41 β r))
        (cutFun (S k) (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V))) e :=
    fun e _ => (measurable_cutEdgeDerivAt M β e).mul
      (measurable_pivotalFlux_cutFun_singletonAt M β (S k) y e)
  exact Finset.measurable_sum (S k) hterm

lemma aeStronglyMeasurable_windowFluxOf_singletonAt (M : SourceModelData) (β : ℝ≥0)
    (y : M.V) (S : ℕ → Finset (Sym2 M.V)) :
    ∀ k : ℕ, AEStronglyMeasurable (windowFluxOf (0 : M.V)
      (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V))
      S (M.cutProbI41 β) (cutEdgeDerivAt M β) k) volume :=
  fun k => (measurable_windowFluxOf_singletonAt M β y S k).aestronglyMeasurable

lemma measurable_sMomentInfFluxAt (M : SourceModelData) (β : ℝ≥0) (y : M.V) :
    Measurable fun r => sMomentInfFlux (0 : M.V) ({y} : Finset M.V)
      (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r := by
  exact Measurable.tsum fun e =>
    (measurable_cutEdgeDerivAt M β e).mul (measurable_pivotalFlux_singletonAt M β y e)

end PercLib.CriticalLRP.I49AllSubcritical

#print axioms PercLib.CriticalLRP.I49AllSubcritical.summable_hdomAt_of_cutMoment
#print axioms PercLib.CriticalLRP.I49AllSubcritical.measurable_windowFluxOf_singletonAt
#print axioms PercLib.CriticalLRP.I49AllSubcritical.measurable_sMomentInfFluxAt

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I49AllSubcritical

open Orchestration

attribute [local instance] Classical.propDecidable
attribute [local instance 2000] Classical.decEq

lemma abs_sMomentInfFluxAt_le (M : SourceModelData) (β : ℝ≥0)
    {o : M.V} (A : Finset M.V) (q : M.V → ℝ) {r : ℝ}
    (hdom : Summable fun e : Sym2 M.V => |cutEdgeDerivAt M β r e| *
      (2 * max (∑ x ∈ A, |q x|) 0 * (M.cutLawAt β r).real {ω : Config M.V | e ∈ touchSet ω o})) :
    |sMomentInfFlux o A q (M.cutProbI41 β) (cutEdgeDerivAt M β) r| ≤
      sMomentWeight o A q (M.cutProbI41 β) (cutEdgeDerivAt M β) r := by
  classical
  have hterm : ∀ e : Sym2 M.V, |cutEdgeDerivAt M β r e *
      pivotalFlux (edgeMeasure (M.cutProbI41 β r)) (sMomentTrunc q o A) e| ≤
      |cutEdgeDerivAt M β r e| * (2 * max (∑ x ∈ A, |q x|) 0 *
        (M.cutLawAt β r).real {ω : Config M.V | e ∈ touchSet ω o}) := by
    intro e
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact abs_pivotalFlux_le (o := o) (edgeMeasure (M.cutProbI41 β r)) (le_max_right _ _)
      (fun ω => (abs_sMomentTrunc_le q o A ω).trans (le_max_left _ _))
      (measurable_sMomentTrunc q o A) (sMomentTrunc_dep q o A) e
  have habs : Summable fun e : Sym2 M.V => |cutEdgeDerivAt M β r e *
      pivotalFlux (edgeMeasure (M.cutProbI41 β r)) (sMomentTrunc q o A) e| :=
    hdom.of_nonneg_of_le (fun e => abs_nonneg _) hterm
  calc |sMomentInfFlux o A q (M.cutProbI41 β) (cutEdgeDerivAt M β) r|
      = ‖∑' e : Sym2 M.V, cutEdgeDerivAt M β r e *
          pivotalFlux (edgeMeasure (M.cutProbI41 β r)) (sMomentTrunc q o A) e‖ := by
        rw [sMomentInfFlux, infFluxOf, Real.norm_eq_abs]
    _ ≤ ∑' e : Sym2 M.V, ‖cutEdgeDerivAt M β r e *
          pivotalFlux (edgeMeasure (M.cutProbI41 β r)) (sMomentTrunc q o A) e‖ :=
        norm_tsum_le_tsum_norm habs
    _ = ∑' e : Sym2 M.V, |cutEdgeDerivAt M β r e *
          pivotalFlux (edgeMeasure (M.cutProbI41 β r)) (sMomentTrunc q o A) e| :=
        tsum_congr fun e => Real.norm_eq_abs _
    _ ≤ ∑' e : Sym2 M.V, |cutEdgeDerivAt M β r e| * (2 * max (∑ x ∈ A, |q x|) 0 *
          (M.cutLawAt β r).real {ω : Config M.V | e ∈ touchSet ω o}) :=
        Summable.tsum_le_tsum hterm habs hdom
    _ = sMomentWeight o A q (M.cutProbI41 β) (cutEdgeDerivAt M β) r := rfl

lemma cutMomentAt_ne_top_of_le (M : SourceModelData) (β : ℝ≥0) {r r' : ℝ}
    (hrr' : r ≤ r') (p : ℕ) (hfin : M.cutMomentAt β p r' ≠ ⊤) :
    M.cutMomentAt β p r ≠ ⊤ :=
  ne_top_of_le_ne_top hfin (M.cutMomentAt_monotone β p hrr')

lemma sMomentWeightAt_le_of_sharpness (M : SourceModelData) (β : ℝ≥0)
    {a b C : ℝ} {r : ℝ} (hr : r ∈ Set.Icc a b) (ha : 0 < a)
    (hC : ∀ s ∈ Set.Icc a b, -(deriv M.K s) ≤ C) (hC0 : 0 ≤ C)
    (hvol : M.cutMomentAt β 1 b ≠ ⊤) (y : M.V) :
    sMomentWeight (0 : M.V) ({y} : Finset M.V) (fun _ => (1 : ℝ))
      (M.cutProbI41 β) (cutEdgeDerivAt M β) r ≤
      2 * ((β : ℝ) * C * ((M.ball b).ncard : ℝ)) * (M.cutMomentAt β 1 b).toReal := by
  let D : ℝ := (β : ℝ) * C * ((M.ball b).ncard : ℝ)
  have hD : 0 ≤ D := by
    exact mul_nonneg (mul_nonneg β.coe_nonneg hC0) (Nat.cast_nonneg _)
  have hdeg : ∀ x : M.V, ∀ u : Finset (Sym2 M.V),
      ∑ e ∈ u, |cutEdgeDerivAt M β r e| * (if x ∈ e then (1 : ℝ) else 0) ≤ D := by
    intro x u
    have hbase := weight_incidentAt_le M β (ha.trans_le hr.1) x u
    have hk : -(deriv M.K r) ≤ C := hC r hr
    have hcard : ((M.ball r).ncard : ℝ) ≤ ((M.ball b).ncard : ℝ) := by
      have hle : (M.ball r).ncard ≤ (M.ball b).ncard :=
        Set.ncard_le_ncard (fun y hy => hy.trans hr.2) (M.finite_ball b)
      exact_mod_cast hle
    dsimp [D]
    calc _ ≤ ((β : ℝ) * (-(deriv M.K r))) * ((M.ball r).ncard : ℝ) := hbase
      _ ≤ ((β : ℝ) * C) * ((M.ball b).ncard : ℝ) := by
        have hβ : 0 ≤ (β : ℝ) := β.coe_nonneg
        have hb : 0 ≤ ((M.ball b).ncard : ℝ) := Nat.cast_nonneg _
        have hleft : (β : ℝ) * (-(deriv M.K r)) ≤ (β : ℝ) * C :=
          mul_le_mul_of_nonneg_left hk hβ
        have hmul : 0 ≤ (β : ℝ) * C := mul_nonneg hβ hC0
        have hleft0 : 0 ≤ (β : ℝ) * (-(deriv M.K r)) :=
          mul_nonneg hβ (M.neg_deriv_K_nonneg (ha.trans_le hr.1))
        exact mul_le_mul hleft hcard (Nat.cast_nonneg _) hmul
  have hvolr : M.cutMomentAt β 1 r ≠ ⊤ := cutMomentAt_ne_top_of_le M β hr.2 1 hvol
  have hvol' : ∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.cutLawAt β r) ≠ ⊤ := by
    simpa only [M.cutMomentAt_eq_lintegral_cutLawAt, pow_one] using hvolr
  have h := sMomentWeight_le_of_sharpness (o := (0 : M.V)) ({y} : Finset M.V)
    (fun _ => (1 : ℝ)) (M.cutLawAt β r) (c := cutEdgeDerivAt M β r) hD hdeg hvol'
  have hmono : (M.cutMomentAt β 1 r).toReal ≤ (M.cutMomentAt β 1 b).toReal :=
    ENNReal.toReal_mono hvol (M.cutMomentAt_monotone β 1 hr.2)
  calc (sMomentWeight (0 : M.V) ({y} : Finset M.V) (fun _ => (1 : ℝ))
      (M.cutProbI41 β) (cutEdgeDerivAt M β) r) =
      ∑' e : Sym2 M.V, |cutEdgeDerivAt M β r e| *
        (2 * max (∑ x ∈ ({y} : Finset M.V), |(1 : ℝ)|) 0 *
          (M.cutLawAt β r).real {ω : Config M.V | e ∈ touchSet ω (0 : M.V)}) := rfl
    _ ≤ 2 * (∑ x ∈ ({y} : Finset M.V), |(1 : ℝ)|) * D *
        (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.cutLawAt β r)).toReal := h
    _ = 2 * D * (M.cutMomentAt β 1 r).toReal := by
      simp [D, M.cutMomentAt_eq_lintegral_cutLawAt]
    _ ≤ 2 * D * (M.cutMomentAt β 1 b).toReal := by
      have h2D : 0 ≤ 2 * D := mul_nonneg (by norm_num) hD
      exact mul_le_mul_of_nonneg_left hmono h2D
    _ = 2 * ((β : ℝ) * C * ((M.ball b).ncard : ℝ)) * (M.cutMomentAt β 1 b).toReal := rfl

lemma measurable_sMomentWeightAt (M : SourceModelData) (β : ℝ≥0) (y : M.V) :
    Measurable fun r => sMomentWeight (0 : M.V) ({y} : Finset M.V)
      (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r := by
  apply Measurable.tsum
  intro e
  have hc : Measurable fun r : ℝ =>
      (2 * max (∑ x ∈ ({y} : Finset M.V), |(1 : ℝ)|) 0) *
        (edgeMeasure (M.cutProbI41 β r)).real {ω : Config M.V | e ∈ touchSet ω (0 : M.V)} :=
    (measurable_real_edgeMeasureAt M β (measurableSet_touchSet_mem (o := (0 : M.V)) e)
      (isIncreasing_touchSet_mem (0 : M.V) e)).const_mul _
  exact (measurable_cutEdgeDerivAt M β e).abs.mul hc

/-- Compact-window interval integrability of the singleton pivotal weight at arbitrary intensity. -/
theorem intervalIntegrable_sMomentWeightAt_of_window (M : SourceModelData) (β : ℝ≥0)
    {a b C : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hC : ∀ r ∈ Set.Icc a b, -(deriv M.K r) ≤ C) (hC0 : 0 ≤ C)
    (hvol : M.cutMomentAt β 1 b ≠ ⊤) (y : M.V) :
    IntervalIntegrable (fun r => sMomentWeight (0 : M.V) ({y} : Finset M.V)
      (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r) volume a b := by
  refine (intervalIntegrable_const (c :=
    2 * ((β : ℝ) * C * ((M.ball b).ncard : ℝ)) * (M.cutMomentAt β 1 b).toReal)).mono_fun'
    (measurable_sMomentWeightAt M β y).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
  rw [Set.uIoc_of_le hab] at hr
  have hw := sMomentWeightAt_le_of_sharpness M β (Set.Ioc_subset_Icc_self hr) ha hC hC0 hvol y
  rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun e => by positivity)]
  exact hw

/-- Compact-window interval integrability of the singleton infinite flux at arbitrary intensity. -/
theorem intervalIntegrable_sMomentInfFluxAt_of_window (M : SourceModelData) (β : ℝ≥0)
    {a b C : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hC : ∀ r ∈ Set.Icc a b, -(deriv M.K r) ≤ C) (hC0 : 0 ≤ C)
    (hvol : M.cutMomentAt β 1 b ≠ ⊤) (y : M.V) :
    IntervalIntegrable (fun r => sMomentInfFlux (0 : M.V) ({y} : Finset M.V)
      (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r) volume a b := by
  refine (intervalIntegrable_const (c :=
    2 * ((β : ℝ) * C * ((M.ball b).ncard : ℝ)) * (M.cutMomentAt β 1 b).toReal)).mono_fun'
    (measurable_sMomentInfFluxAt M β y).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
  rw [Set.uIoc_of_le hab] at hr
  rw [Real.norm_eq_abs]
  have hrIcc : r ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hr
  have hdom : Summable fun e : Sym2 M.V => |cutEdgeDerivAt M β r e| *
      (2 * max (∑ x ∈ ({y} : Finset M.V), |(1 : ℝ)|) 0 *
        (M.cutLawAt β r).real {ω : Config M.V | e ∈ touchSet ω (0 : M.V)}) := by
    simpa only [Finset.sum_singleton, abs_one, max_eq_left zero_le_one, mul_one] using
      summable_hdomAt_of_cutMoment M β (ha.trans_le hrIcc.1)
        (cutMomentAt_ne_top_of_le M β hrIcc.2 1 hvol)
  exact (abs_sMomentInfFluxAt_le M β ({y} : Finset M.V) (fun _ => (1 : ℝ)) hdom).trans
    (sMomentWeightAt_le_of_sharpness M β hrIcc ha hC hC0 hvol y)

end PercLib.CriticalLRP.I49AllSubcritical

#print axioms PercLib.CriticalLRP.I49AllSubcritical.intervalIntegrable_sMomentWeightAt_of_window
#print axioms PercLib.CriticalLRP.I49AllSubcritical.intervalIntegrable_sMomentInfFluxAt_of_window

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I49AllSubcritical

open Orchestration

attribute [local instance] Classical.propDecidable
attribute [local instance 2000] Classical.decEq

noncomputable def openProbAt (M : SourceModelData) (β : ℝ≥0) (r : ℝ) (e : Sym2 M.V) : ℝ :=
  (M.cutLawAt β r).real {ω : Config M.V | e ∈ ω}

noncomputable def stdEdgeWeightAt (M : SourceModelData) (β : ℝ≥0) (r : ℝ) (e : Sym2 M.V) : ℝ :=
  cutEdgeDerivAt M β r e / openProbAt M β r e

noncomputable def mixedFluxDensityAt (M : SourceModelData) (β : ℝ≥0) (r : ℝ) (y : M.V) : ℝ :=
  (∫⁻ ω : Config M.V, clusterVol ω (0 : M.V) *
    (if y ∈ cluster ω (0 : M.V) then (1 : ℝ≥0∞) else 0) ∂(M.cutLawAt β r)).toReal

lemma openProbAt_eq (M : SourceModelData) (β : ℝ≥0) {r : ℝ} (e : Sym2 M.V) :
    openProbAt M β r e = 1 - Real.exp (-((β : ℝ) * M.cutKernel r e)) := by
  have hmeasure : (M.cutLawAt β r) {ω : Config M.V | e ∈ ω} =
      (↑(unitInterval.toNNReal (M.cutProbI41 β r e)) : ℝ≥0∞) := by
    rw [cutLawAt_eq_edgeMeasure]
    exact PercLib.Probability.prodBernoulli_setOf_mem (M.cutProbI41 β r) e
  have hreal : (M.cutLawAt β r).real {ω : Config M.V | e ∈ ω} =
      ((M.cutProbI41 β r e : unitInterval) : ℝ) := by
    rw [measureReal_def, hmeasure]
    simp
  rw [openProbAt, hreal, cutProbAt_coe_eq]

lemma cutEdgeDerivAt_mk_of_le (M : SourceModelData) (β : ℝ≥0) {r : ℝ}
    {x y : M.V} (hxy : x ≠ y) (hd : M.S.dist x y ≤ r) :
    cutEdgeDerivAt M β r s(x, y) = (β : ℝ) * (-(deriv M.K r)) *
      Real.exp (-((β : ℝ) * M.cutKernel r s(x, y))) := by
  rw [cutEdgeDerivAt_mk, ite_eq_right hxy, ite_eq_left hd, M.cutKernel_mk, ite_eq_right hxy]

section
attribute [-instance] Classical.decEq

lemma stdEdgeWeightAt_le_div_cutKernel (M : SourceModelData) (β : ℝ≥0) {r : ℝ}
    (e : Sym2 M.V) (hJ : 0 < M.cutKernel r e) (hK' : 0 ≤ -(deriv M.K r)) :
    stdEdgeWeightAt M β r e ≤ (-(deriv M.K r)) / M.cutKernel r e := by
  classical
  have hb0 : 0 ≤ (β : ℝ) := β.coe_nonneg
  rcases eq_or_lt_of_le hb0 with hbzero | hbpos
  · have hq0 : openProbAt M β r e = 0 := by
      rw [openProbAt_eq, ← hbzero]
      simp
    have hc0 : cutEdgeDerivAt M β r e = 0 := by
      induction e using Sym2.ind with
      | h x y =>
        rw [cutEdgeDerivAt_mk]
        by_cases hxy : x = y
        · rw [ite_eq_left hxy]
        · rw [ite_eq_right hxy, ← hbzero]
          split <;> ring
    rw [stdEdgeWeightAt, hq0, hc0, zero_div]
    exact div_nonneg hK' hJ.le
  · induction e using Sym2.ind with
    | h x y =>
      by_cases hxy : x = y
      · subst hxy
        rw [M.cutKernel_mk, ite_eq_left rfl] at hJ
        exact absurd hJ (lt_irrefl 0)
      · by_cases hsr : M.S.dist x y ≤ r
        · have hJpos : 0 < M.cutKernel r s(x, y) := hJ
          have hx0 : 0 ≤ (β : ℝ) * M.cutKernel r s(x, y) := by positivity
          have hexp := PercLib.CriticalLRP.mul_exp_neg_le_one_sub_exp_neg
            ((β : ℝ) * M.cutKernel r s(x, y))
          have hq : openProbAt M β r s(x, y) =
              1 - Real.exp (-((β : ℝ) * M.cutKernel r s(x, y))) :=
            openProbAt_eq M β (r := r) s(x, y)
          have hc : cutEdgeDerivAt M β r s(x, y) =
              (β : ℝ) * (-(deriv M.K r)) *
                Real.exp (-((β : ℝ) * M.cutKernel r s(x, y))) :=
            cutEdgeDerivAt_mk_of_le M β hxy hsr
          rw [stdEdgeWeightAt, hq, hc]
          set b : ℝ := (β : ℝ) with hbdef
          set J : ℝ := M.cutKernel r s(x, y) with hJdef
          set d : ℝ := -(deriv M.K r) with hddef
          have hbpos' : 0 < b := hbdef ▸ hbpos
          have hJpos' : 0 < J := hJdef ▸ hJpos
          have hd0 : 0 ≤ d := hddef ▸ hK'
          have hxpos : 0 < b * J := mul_pos hbpos' hJpos'
          have hlt : Real.exp (-(b * J)) < 1 := by
            rw [Real.exp_lt_one_iff]
            linarith
          have hqpos : 0 < 1 - Real.exp (-(b * J)) := by linarith
          have hden : b * J * Real.exp (-(b * J)) ≤ 1 - Real.exp (-(b * J)) := hexp
          have hdenpos : 0 < b * J * Real.exp (-(b * J)) :=
            mul_pos hxpos (Real.exp_pos _)
          have hnum : 0 ≤ b * d * Real.exp (-(b * J)) := by positivity
          calc b * d * Real.exp (-(b * J)) / (1 - Real.exp (-(b * J)))
              ≤ b * d * Real.exp (-(b * J)) / (b * J * Real.exp (-(b * J))) :=
                div_le_div_of_nonneg_left hnum hdenpos hden
            _ = d / J := by field_simp
        · have hk : M.cutKernel r s(x, y) = 0 := by
            rw [M.cutKernel_mk, ite_eq_right hxy, FiniteVolume.cutoffProfile,
              ite_eq_right hsr]
          rw [hk] at hJ
          exact absurd hJ (lt_irrefl 0)

end

lemma stdEdgeWeightAt_le_neg_deriv_div_gapFloor (M : SourceModelData) (β : ℝ≥0)
    {r : ℝ} (hr : 0 < r) {e : Sym2 M.V} (hsup : inSupport M r e) :
    stdEdgeWeightAt M β r e ≤ (-(deriv M.K r)) / M.gapFloor r := by
  classical
  have hK' : 0 ≤ -(deriv M.K r) := M.neg_deriv_K_nonneg hr
  have hγpos : 0 < M.gapFloor r := M.gapFloor_pos r
  obtain ⟨a, b, hab, heq, hd⟩ := hsup
  subst heq
  have hJeq : M.cutKernel r s(a, b) = M.K (M.S.dist a b) - M.K r := by
    rw [M.cutKernel_mk, ite_eq_right hab, FiniteVolume.cutoffProfile_of_le hd]
  by_cases hJ : M.cutKernel r s(a, b) = 0
  · have hq0 : openProbAt M β r s(a, b) = 0 := by
      rw [openProbAt_eq, hJ, mul_zero, neg_zero, Real.exp_zero, sub_self]
    rw [stdEdgeWeightAt, hq0, div_zero]
    exact div_nonneg hK' hγpos.le
  · have hJpos : 0 < M.cutKernel r s(a, b) :=
      lt_of_le_of_ne (M.cutKernel_nonneg r _) (Ne.symm hJ)
    have hne : M.S.dist a b ≠ r := by
      intro h
      rw [h, sub_self] at hJeq
      rw [hJeq] at hJpos
      exact lt_irrefl 0 hJpos
    have hmem : M.S.dist a b ∈ M.posGapRadii r := by
      refine ⟨⟨M.S.mem_attainedRadii_of_dist hab, lt_of_le_of_ne hd hne⟩, ?_⟩
      rw [← hJeq]
      exact hJpos
    have hγJ : M.gapFloor r ≤ M.cutKernel r s(a, b) := by
      rw [hJeq]
      exact M.gapFloor_le_of_pos hmem
    exact (stdEdgeWeightAt_le_div_cutKernel M β s(a, b) hJpos hK').trans
      (div_le_div_of_nonneg_left hK' hγpos hγJ)

lemma vertexWeight_stdEdgeWeightAt_le_stdDegree (M : SourceModelData) (β : ℝ≥0)
    {r : ℝ} (hr : 0 < r) (x : M.V) (u : Finset (Sym2 M.V)) :
    PercLib.CriticalLRP.vertexWeight (stdEdgeWeightAt M β r) x u ≤ M.stdDegree r := by
  classical
  have hK' : 0 ≤ -(deriv M.K r) := M.neg_deriv_K_nonneg hr
  have hγpos : 0 < M.gapFloor r := M.gapFloor_pos r
  have hterm : ∀ e ∈ u, stdEdgeWeightAt M β r e * (if x ∈ e then (1 : ℝ) else 0) ≤
      ((-(deriv M.K r)) / M.gapFloor r) *
        (if x ∈ e ∧ inSupport M r e then (1 : ℝ) else 0) := by
    intro e _
    by_cases hxe : x ∈ e
    · by_cases hsup : inSupport M r e
      · rw [ite_eq_left hxe, ite_eq_left ⟨hxe, hsup⟩, mul_one, mul_one]
        exact stdEdgeWeightAt_le_neg_deriv_div_gapFloor M β hr hsup
      · rw [stdEdgeWeightAt, cutEdgeDerivAt_eq_zero_of_not_support M β hsup, zero_div,
          ite_eq_left hxe]
        simp [hsup]
    · rw [ite_eq_right hxe]
      simp [hxe]
  calc PercLib.CriticalLRP.vertexWeight (stdEdgeWeightAt M β r) x u
      = ∑ e ∈ u, stdEdgeWeightAt M β r e * (if x ∈ e then (1 : ℝ) else 0) :=
        by
          unfold PercLib.CriticalLRP.vertexWeight
          apply Finset.sum_congr rfl
          intro e he
          by_cases hx : x ∈ e <;> simp [hx]
    _ ≤ ∑ e ∈ u, ((-(deriv M.K r)) / M.gapFloor r) *
          (if x ∈ e ∧ inSupport M r e then (1 : ℝ) else 0) := Finset.sum_le_sum hterm
    _ = ((-(deriv M.K r)) / M.gapFloor r) *
          ∑ e ∈ u, (if x ∈ e ∧ inSupport M r e then (1 : ℝ) else 0) := by rw [Finset.mul_sum]
    _ = ((-(deriv M.K r)) / M.gapFloor r) *
          ((u.filter (fun e => x ∈ e ∧ inSupport M r e)).card : ℝ) := by
        rw [Finset.card_filter]
        push_cast
        rfl
    _ ≤ ((-(deriv M.K r)) / M.gapFloor r) * ((M.ball r).ncard : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg hK' hγpos.le)
        convert M.card_filter_incidentSupport_le r x u using 1
        norm_cast
        congr 1
        ext e
        simp
    _ = M.stdDegree r := by unfold SourceModelData.stdDegree; ring

lemma openProbAt_pos_of_cutEdgeDeriv_ne_zero (M : SourceModelData) (β : ℝ≥0)
    {r : ℝ} (hr : 0 < r) (hoff : r ∉ M.attainedRadii) {e : Sym2 M.V}
    (hc : cutEdgeDerivAt M β r e ≠ 0) : 0 < openProbAt M β r e := by
  classical
  induction e using Sym2.ind with
  | h a b =>
    rw [cutEdgeDerivAt_mk] at hc
    by_cases hab : a = b
    · rw [ite_eq_left hab] at hc
      exact absurd rfl hc
    · rw [ite_eq_right hab] at hc
      by_cases hd : M.S.dist a b ≤ r
      · rw [ite_eq_left hd] at hc
        have hspos : 0 < M.S.dist a b := M.S.dist_pos hab
        have hJeq : M.cutKernel r s(a, b) = M.K (M.S.dist a b) - M.K r := by
          rw [M.cutKernel_mk, ite_eq_right hab, FiniteVolume.cutoffProfile_of_le hd]
        have hJpos : 0 < M.cutKernel r s(a, b) := by
          rcases lt_trichotomy (M.cutKernel r s(a, b)) 0 with hneg | hzero | hpos
          · linarith [M.cutKernel_nonneg r s(a, b)]
          · exfalso
            have hne : M.S.dist a b ≠ r :=
              fun h => hoff (h ▸ M.S.mem_attainedRadii_of_dist hab)
            have hlt : M.S.dist a b < r := lt_of_le_of_ne hd hne
            have hKeq : M.K (M.S.dist a b) = M.K r := by
              have h := hJeq.symm.trans hzero
              linarith
            have hconst : ∀ u : ℝ, M.S.dist a b < u → u < r → M.K u = M.K r := by
              intro u hu1 hu2
              have hu1pos : 0 < u := hspos.trans hu1
              have h1 : M.K r ≤ M.K u :=
                M.K_antitone (Set.mem_Ioi.mpr hu1pos) (Set.mem_Ioi.mpr hr) hu2.le
              have h2 : M.K u ≤ M.K (M.S.dist a b) :=
                M.K_antitone (Set.mem_Ioi.mpr hspos) (Set.mem_Ioi.mpr hu1pos) hu1.le
              rw [hKeq] at h2
              linarith
            have hd0 : deriv M.K r = 0 :=
              M.deriv_eq_zero_of_flat_left (lo := M.S.dist a b) (r := r) hlt hr hconst
            apply hc
            rw [hd0]
            ring
          · exact hpos
        have hβne : (β : ℝ) ≠ 0 := by
          rintro h0
          apply hc
          rw [h0]
          ring
        have hβpos : 0 < (β : ℝ) := β.coe_nonneg.lt_of_ne hβne.symm
        have harg : -((β : ℝ) * M.cutKernel r s(a, b)) < 0 := by nlinarith
        have hexp : Real.exp (-((β : ℝ) * M.cutKernel r s(a, b))) < 1 :=
          Real.exp_lt_one_iff.mpr harg
        rw [openProbAt_eq]
        linarith
      · rw [ite_eq_right hd] at hc
        exact absurd rfl hc

lemma openProbAt_eq_zero_imp_cutEdgeDeriv_eq_zero (M : SourceModelData) (β : ℝ≥0)
    {r : ℝ} (hr : 0 < r) (hoff : r ∉ M.attainedRadii) {e : Sym2 M.V}
    (hq : openProbAt M β r e = 0) : cutEdgeDerivAt M β r e = 0 := by
  by_contra hc
  have hpos := openProbAt_pos_of_cutEdgeDeriv_ne_zero M β hr hoff hc
  rw [hq] at hpos
  exact lt_irrefl 0 hpos

/-- The mixed cluster density is summable in the vertex from one finite second moment. -/
theorem summable_mixedFluxDensityAt (M : SourceModelData) (β : ℝ≥0) {r : ℝ}
    (h2 : M.cutMomentAt β 2 r ≠ ⊤) : Summable (mixedFluxDensityAt M β r) := by
  have hmeas : ∀ y : M.V, AEMeasurable (fun ω : Config M.V => clusterVol ω (0 : M.V) *
      (if y ∈ cluster ω (0 : M.V) then (1 : ℝ≥0∞) else 0)) (M.cutLawAt β r) := by
    intro y
    exact ((measurable_clusterVol (0 : M.V)).mul
      (Measurable.ite (measurableSet_cluster_mem (0 : M.V) y) measurable_const
        measurable_const)).aemeasurable
  have hpt : ∀ ω : Config M.V, (∑' y : M.V, clusterVol ω (0 : M.V) *
      (if y ∈ cluster ω (0 : M.V) then (1 : ℝ≥0∞) else 0)) =
      (clusterVol ω (0 : M.V)) ^ 2 := by
    intro ω
    rw [ENNReal.tsum_mul_left, M.tsum_cluster_indicator, pow_two]
  have htot : (∑' y : M.V, ∫⁻ ω : Config M.V, clusterVol ω (0 : M.V) *
      (if y ∈ cluster ω (0 : M.V) then (1 : ℝ≥0∞) else 0) ∂(M.cutLawAt β r)) =
      M.cutMomentAt β 2 r := by
    rw [← lintegral_tsum hmeas]
    exact lintegral_congr hpt
  have hne : (∑' y : M.V, ∫⁻ ω : Config M.V, clusterVol ω (0 : M.V) *
      (if y ∈ cluster ω (0 : M.V) then (1 : ℝ≥0∞) else 0) ∂(M.cutLawAt β r)) ≠ ⊤ := by
    rw [htot]
    exact h2
  exact ENNReal.summable_toReal hne

end PercLib.CriticalLRP.I49AllSubcritical

/-! ## Arbitrary-intensity summed singleton flux -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I49AllSubcritical

open Orchestration

attribute [local instance] Classical.propDecidable

lemma openProbAt_mul_real_preimage_le (M : SourceModelData) (β : ℝ≥0) {r : ℝ}
    (e : Sym2 M.V) {S : Set (Config M.V)} (hS : MeasurableSet S) :
    openProbAt M β r e *
        (M.cutLawAt β r).real ((forceOn ({e} : Set (Sym2 M.V)) ({e} : Config M.V)) ⁻¹' S) ≤
      (M.cutLawAt β r).real S := by
  have h := PercLib.CriticalLRP.measure_preimage_forceOn_le_div
    (V := M.V) (M.cutProbI41 β r) e hS
  rw [← cutLawAt_eq_edgeMeasure M β] at h
  calc openProbAt M β r e *
        (M.cutLawAt β r).real ((forceOn ({e} : Set (Sym2 M.V)) ({e} : Config M.V)) ⁻¹' S)
      = (((M.cutLawAt β r) ((forceOn ({e} : Set (Sym2 M.V)) ({e} : Config M.V)) ⁻¹' S)) *
          ((M.cutLawAt β r) {ω : Config M.V | e ∈ ω})).toReal := by
        rw [ENNReal.toReal_mul, mul_comm]
        rfl
    _ ≤ ((M.cutLawAt β r) S).toReal := ENNReal.toReal_mono (measure_ne_top _ _) h
    _ = (M.cutLawAt β r).real S := rfl

lemma cutEdgeDerivAt_mul_pivotalFlux_le (M : SourceModelData) (β : ℝ≥0)
    {r : ℝ} {y : M.V} {e : Sym2 M.V}
    (hpos : 0 ≤ cutEdgeDerivAt M β r e) (hq : 0 < openProbAt M β r e) :
    cutEdgeDerivAt M β r e * pivotalFlux (M.cutLawAt β r)
        (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V)) e ≤
      stdEdgeWeightAt M β r e * (M.cutLawAt β r).real
        ({ω : Config M.V | y ∈ cluster ω (0 : M.V)} ∩
          {ω : Config M.V | e ∈ touchSet ω (0 : M.V)}) := by
  classical
  set S : Set (Config M.V) := {ω : Config M.V | y ∈ cluster ω (0 : M.V)} ∩
    {ω : Config M.V | e ∈ touchSet ω (0 : M.V)} with hSdef
  have hS : MeasurableSet S :=
    (measurableSet_cluster_mem (0 : M.V) y).inter (measurableSet_touchSet_mem e)
  have hpre : MeasurableSet ((forceOn ({e} : Set (Sym2 M.V)) ({e} : Config M.V)) ⁻¹' S) :=
    hS.preimage (measurable_forceOn _ _)
  have hsupport : ∀ ω : Config M.V,
      flipDiff (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V)) e ω ≤
        ((forceOn ({e} : Set (Sym2 M.V)) ({e} : Config M.V)) ⁻¹' S).indicator
          (fun _ => (1 : ℝ)) ω := by
    intro ω
    have h := M.flipDiff_sMomentTrunc_singleton_le y e ω
    have hsub : touchSet ω (0 : M.V) ⊆
        touchSet (forceOn ({e} : Set (Sym2 M.V)) ({e} : Config M.V) ω) (0 : M.V) := by
      intro e' he'
      obtain ⟨v, hv, hcv⟩ := mem_touchSet.mp he'
      have hbase : ∀ e' : Sym2 M.V, e' ∈ ω →
          e' ∈ forceOn ({e} : Set (Sym2 M.V)) ({e} : Config M.V) ω := by
        intro e' he'
        simp only [forceOn, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff,
          Set.mem_singleton_iff]
        by_cases h : e' = e
        · exact Or.inr ⟨h, h⟩
        · exact Or.inl ⟨he', h⟩
      exact mem_touchSet.mpr ⟨v, hv, cluster_mono hbase (0 : M.V) hcv⟩
    have hnn : (0 : ℝ) ≤
        ((forceOn ({e} : Set (Sym2 M.V)) ({e} : Config M.V)) ⁻¹' S).indicator
          (fun _ => (1 : ℝ)) ω := Set.indicator_nonneg (fun _ => by norm_num) ω
    by_cases hy : y ∈ cluster (forceOn ({e} : Set (Sym2 M.V)) ({e} : Config M.V) ω) (0 : M.V)
    · by_cases ht : e ∈ touchSet ω (0 : M.V)
      · have hmem : ω ∈ (forceOn ({e} : Set (Sym2 M.V)) ({e} : Config M.V)) ⁻¹' S := by
          rw [Set.mem_preimage, hSdef, Set.mem_inter_iff]
          exact ⟨hy, hsub ht⟩
        rw [Set.indicator_of_mem hmem]
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem ht, mul_one] at h
        linarith
      · rw [Set.indicator_of_notMem ht, mul_zero] at h
        linarith
    · rw [Set.indicator_of_notMem hy, zero_mul] at h
      linarith
  have hpiv_nodiv : pivotalFlux (M.cutLawAt β r)
        (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V)) e ≤
      (M.cutLawAt β r).real ((forceOn ({e} : Set (Sym2 M.V)) ({e} : Config M.V)) ⁻¹' S) := by
    rw [pivotalFlux]
    calc ∫ ω, flipDiff (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V)) e ω
          ∂(M.cutLawAt β r)
        ≤ ∫ ω, ((forceOn ({e} : Set (Sym2 M.V)) ({e} : Config M.V)) ⁻¹' S).indicator
            (fun _ => (1 : ℝ)) ω ∂(M.cutLawAt β r) :=
          integral_mono_of_nonneg
            (Eventually.of_forall fun ω => M.flipDiff_sMomentTrunc_singleton_nonneg y e ω)
            ((integrable_const (1 : ℝ)).indicator hpre) (Eventually.of_forall hsupport)
      _ = (M.cutLawAt β r).real ((forceOn ({e} : Set (Sym2 M.V)) ({e} : Config M.V)) ⁻¹' S) :=
          integral_indicator_one hpre
  have hq_piv : openProbAt M β r e * pivotalFlux (M.cutLawAt β r)
        (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V)) e ≤
      (M.cutLawAt β r).real S := by
    have h1 : openProbAt M β r e * pivotalFlux (M.cutLawAt β r)
          (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V)) e ≤
        openProbAt M β r e * (M.cutLawAt β r).real
          ((forceOn ({e} : Set (Sym2 M.V)) ({e} : Config M.V)) ⁻¹' S) :=
      mul_le_mul_of_nonneg_left hpiv_nodiv ENNReal.toReal_nonneg
    have h2 := openProbAt_mul_real_preimage_le M β (r := r) e hS
    linarith
  have hpiv' : pivotalFlux (M.cutLawAt β r)
        (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V)) e ≤
      (M.cutLawAt β r).real S / openProbAt M β r e := by
    rw [le_div_iff₀ hq, mul_comm]
    exact hq_piv
  calc cutEdgeDerivAt M β r e * pivotalFlux (M.cutLawAt β r)
        (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V)) e
      ≤ cutEdgeDerivAt M β r e * ((M.cutLawAt β r).real S / openProbAt M β r e) :=
        mul_le_mul_of_nonneg_left hpiv' hpos
    _ = stdEdgeWeightAt M β r e * (M.cutLawAt β r).real S := by
        rw [stdEdgeWeightAt]
        ring

lemma lintegral_mixedAt_le_cutMomentAt_two (M : SourceModelData) (β : ℝ≥0) (r : ℝ) (y : M.V) :
    (∫⁻ ω, clusterVol ω (0 : M.V) *
      (if y ∈ cluster ω (0 : M.V) then (1 : ℝ≥0∞) else 0) ∂(M.cutLawAt β r)) ≤
      M.cutMomentAt β 2 r := by
  rw [SourceModelData.cutMomentAt]
  refine lintegral_mono fun ω => ?_
  have hvol : (1 : ℝ≥0∞) ≤ clusterVol ω (0 : M.V) := by
    rw [clusterVol_eq_tsum]
    have h := ENNReal.le_tsum
      (f := fun w : M.V => (cluster ω (0 : M.V)).indicator (fun _ => (1 : ℝ≥0∞)) w) (0 : M.V)
    rwa [Set.indicator_of_mem (cluster_mem_self ω (0 : M.V))] at h
  by_cases hy : y ∈ cluster ω (0 : M.V)
  · simp only [hy, ite_true, pow_two]
    exact mul_le_mul_right hvol _
  · simp [hy]

lemma mixedAt_ne_top_of_cutMomentAt_two (M : SourceModelData) (β : ℝ≥0) {r : ℝ}
    (h2 : M.cutMomentAt β 2 r ≠ ⊤) (y : M.V) :
    (∫⁻ ω, clusterVol ω (0 : M.V) *
      (if y ∈ cluster ω (0 : M.V) then (1 : ℝ≥0∞) else 0) ∂(M.cutLawAt β r)) ≠ ⊤ :=
  ne_top_of_le_ne_top h2 (lintegral_mixedAt_le_cutMomentAt_two M β r y)

lemma abs_pairFluxAt_le_stdEdgeWeightAt_mul_evEdge (M : SourceModelData) (β : ℝ≥0)
    {r : ℝ} (hr : 0 < r) (hoff : r ∉ M.attainedRadii) (y : M.V) (e : Sym2 M.V) :
    |pairFluxAt M β r y e| ≤ stdEdgeWeightAt M β r e *
      (M.cutLawAt β r).real (evEdge (o := (0 : M.V)) (y := y) e) := by
  classical
  have hpos : ∀ e : Sym2 M.V, 0 ≤ cutEdgeDerivAt M β r e := cutEdgeDerivAt_nonneg M β hr
  have hq0 : ∀ e : Sym2 M.V, openProbAt M β r e = 0 → cutEdgeDerivAt M β r e = 0 :=
    fun e hq => openProbAt_eq_zero_imp_cutEdgeDeriv_eq_zero M β hr hoff hq
  have hpiv : ∀ e : Sym2 M.V, 0 ≤ pivotalFlux (M.cutLawAt β r)
      (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V)) e := by
    intro e
    rw [pivotalFlux]
    exact integral_nonneg fun ω => M.flipDiff_sMomentTrunc_singleton_nonneg y e ω
  rw [pairFluxAt, abs_mul, abs_of_nonneg (hpos e), abs_of_nonneg (hpiv e)]
  by_cases hq : openProbAt M β r e = 0
  · rw [stdEdgeWeightAt, hq0 e hq, hq, zero_div, zero_mul, zero_mul]
  · exact cutEdgeDerivAt_mul_pivotalFlux_le M β (hpos e)
      (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq))

lemma summable_stdEdgeWeightAt_mul_evEdge (M : SourceModelData) (β : ℝ≥0)
    {r : ℝ} (hr : 0 < r) (y : M.V)
    (hfin : ∫⁻ ω, clusterVol ω (0 : M.V) *
      (if y ∈ cluster ω (0 : M.V) then (1 : ℝ≥0∞) else 0) ∂(M.cutLawAt β r) ≠ ⊤) :
    Summable fun e : Sym2 M.V => stdEdgeWeightAt M β r e *
      (M.cutLawAt β r).real (evEdge (o := (0 : M.V)) (y := y) e) := by
  classical
  have hpos : ∀ e : Sym2 M.V, 0 ≤ cutEdgeDerivAt M β r e := cutEdgeDerivAt_nonneg M β hr
  have hD : (0 : ℝ) ≤ M.stdDegree r := M.stdDegree_nonneg hr
  have hdeg : ∀ x : M.V, ∀ u : Finset (Sym2 M.V),
      PercLib.CriticalLRP.vertexWeight (stdEdgeWeightAt M β r) x u ≤ M.stdDegree r :=
    fun x u => vertexWeight_stdEdgeWeightAt_le_stdDegree M β hr x u
  have hw : ∀ e : Sym2 M.V, 0 ≤ stdEdgeWeightAt M β r e := by
    intro e
    rw [stdEdgeWeightAt]
    have hqnn : 0 ≤ openProbAt M β r e := measureReal_nonneg
    rcases eq_or_lt_of_le hqnn with h | h
    · rw [← h, div_zero]
    · exact div_nonneg (hpos e) h.le
  refine summable_of_sum_le (c := M.stdDegree r * (∫⁻ ω, clusterVol ω (0 : M.V) *
    (if y ∈ cluster ω (0 : M.V) then (1 : ℝ≥0∞) else 0) ∂(M.cutLawAt β r)).toReal)
    (fun e => mul_nonneg (hw e) measureReal_nonneg) fun u => ?_
  exact PercLib.CriticalLRP.sum_weight_mixed_le (o := (0 : M.V)) (y := y)
    (M.cutLawAt β r) (stdEdgeWeightAt M β r) hD hw hdeg hfin u

lemma summable_abs_pairFluxAt (M : SourceModelData) (β : ℝ≥0)
    {r : ℝ} (hr : 0 < r) (hoff : r ∉ M.attainedRadii) (y : M.V)
    (hfin : ∫⁻ ω, clusterVol ω (0 : M.V) *
      (if y ∈ cluster ω (0 : M.V) then (1 : ℝ≥0∞) else 0) ∂(M.cutLawAt β r) ≠ ⊤) :
    Summable fun e : Sym2 M.V => |pairFluxAt M β r y e| :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun e => abs_pairFluxAt_le_stdEdgeWeightAt_mul_evEdge M β hr hoff y e)
    (summable_stdEdgeWeightAt_mul_evEdge M β hr y hfin)

lemma summable_pairFluxAt (M : SourceModelData) (β : ℝ≥0)
    {r : ℝ} (hr : 0 < r) (hoff : r ∉ M.attainedRadii) (y : M.V)
    (hfin : ∫⁻ ω, clusterVol ω (0 : M.V) *
      (if y ∈ cluster ω (0 : M.V) then (1 : ℝ≥0∞) else 0) ∂(M.cutLawAt β r) ≠ ⊤) :
    Summable fun e : Sym2 M.V => pairFluxAt M β r y e :=
  Summable.of_norm (by simpa only [Real.norm_eq_abs] using
    summable_abs_pairFluxAt M β hr hoff y hfin)

lemma tsum_abs_pairFluxAt_le_stdDegree_mixed (M : SourceModelData) (β : ℝ≥0)
    {r : ℝ} (hr : 0 < r) (hoff : r ∉ M.attainedRadii) (y : M.V)
    (hfin : ∫⁻ ω, clusterVol ω (0 : M.V) *
      (if y ∈ cluster ω (0 : M.V) then (1 : ℝ≥0∞) else 0) ∂(M.cutLawAt β r) ≠ ⊤) :
    ∑' e : Sym2 M.V, |pairFluxAt M β r y e| ≤ M.stdDegree r * mixedFluxDensityAt M β r y := by
  classical
  have hpos : ∀ e : Sym2 M.V, 0 ≤ cutEdgeDerivAt M β r e := cutEdgeDerivAt_nonneg M β hr
  have hD : (0 : ℝ) ≤ M.stdDegree r := M.stdDegree_nonneg hr
  have hdeg : ∀ x : M.V, ∀ u : Finset (Sym2 M.V),
      PercLib.CriticalLRP.vertexWeight (stdEdgeWeightAt M β r) x u ≤ M.stdDegree r :=
    fun x u => vertexWeight_stdEdgeWeightAt_le_stdDegree M β hr x u
  have hw : ∀ e : Sym2 M.V, 0 ≤ stdEdgeWeightAt M β r e := by
    intro e
    rw [stdEdgeWeightAt]
    have hqnn : 0 ≤ openProbAt M β r e := measureReal_nonneg
    rcases eq_or_lt_of_le hqnn with h | h
    · rw [← h, div_zero]
    · exact div_nonneg (hpos e) h.le
  have hmain := PercLib.CriticalLRP.tsum_weight_mixed_touch_le (o := (0 : M.V)) (y := y)
    (M.cutLawAt β r) (stdEdgeWeightAt M β r) hD hw hdeg hfin
  calc ∑' e : Sym2 M.V, |pairFluxAt M β r y e|
      ≤ ∑' e : Sym2 M.V, stdEdgeWeightAt M β r e *
          (M.cutLawAt β r).real (evEdge (o := (0 : M.V)) (y := y) e) :=
        (summable_abs_pairFluxAt M β hr hoff y hfin).tsum_le_tsum
          (fun e => abs_pairFluxAt_le_stdEdgeWeightAt_mul_evEdge M β hr hoff y e)
          (summable_stdEdgeWeightAt_mul_evEdge M β hr y hfin)
    _ ≤ M.stdDegree r * (∫⁻ ω, clusterVol ω (0 : M.V) *
          (if y ∈ cluster ω (0 : M.V) then (1 : ℝ≥0∞) else 0) ∂(M.cutLawAt β r)).toReal := hmain
    _ = M.stdDegree r * mixedFluxDensityAt M β r y := rfl

lemma abs_sMomentInfFluxAt_le_stdDegree_mixed (M : SourceModelData) (β : ℝ≥0)
    {r : ℝ} (hr : 0 < r) (hoff : r ∉ M.attainedRadii) (y : M.V)
    (hfin : ∫⁻ ω, clusterVol ω (0 : M.V) *
      (if y ∈ cluster ω (0 : M.V) then (1 : ℝ≥0∞) else 0) ∂(M.cutLawAt β r) ≠ ⊤) :
    |sMomentInfFlux (0 : M.V) ({y} : Finset M.V) (fun _ => (1 : ℝ))
        (M.cutProbI41 β) (cutEdgeDerivAt M β) r| ≤ M.stdDegree r * mixedFluxDensityAt M β r y := by
  have hs := summable_abs_pairFluxAt M β hr hoff y hfin
  have hs' : Summable fun e : Sym2 M.V => ‖pairFluxAt M β r y e‖ := by
    simpa only [Real.norm_eq_abs] using hs
  rw [sMomentInfFluxAt_eq_tsum_pairFluxAt]
  calc |∑' e : Sym2 M.V, pairFluxAt M β r y e|
      ≤ ∑' e : Sym2 M.V, ‖pairFluxAt M β r y e‖ := norm_tsum_le_tsum_norm hs'
    _ = ∑' e : Sym2 M.V, |pairFluxAt M β r y e| := tsum_congr fun e => Real.norm_eq_abs _
    _ ≤ M.stdDegree r * mixedFluxDensityAt M β r y :=
        tsum_abs_pairFluxAt_le_stdDegree_mixed M β hr hoff y hfin

lemma summable_abs_sMomentInfFluxAt_of_cutMomentAt_two (M : SourceModelData) (β : ℝ≥0)
    {r : ℝ} (hr : 0 < r) (hoff : r ∉ M.attainedRadii) (h2 : M.cutMomentAt β 2 r ≠ ⊤) :
    Summable fun y : M.V => |sMomentInfFlux (0 : M.V) ({y} : Finset M.V) (fun _ => (1 : ℝ))
      (M.cutProbI41 β) (cutEdgeDerivAt M β) r| :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun y => abs_sMomentInfFluxAt_le_stdDegree_mixed M β hr hoff y
      (mixedAt_ne_top_of_cutMomentAt_two M β h2 y))
    ((summable_mixedFluxDensityAt M β h2).mul_left (M.stdDegree r))

lemma summable_sMomentInfFluxAt_of_cutMomentAt_two (M : SourceModelData) (β : ℝ≥0)
    {r : ℝ} (hr : 0 < r) (hoff : r ∉ M.attainedRadii) (h2 : M.cutMomentAt β 2 r ≠ ⊤) :
    Summable fun y : M.V => sMomentInfFlux (0 : M.V) ({y} : Finset M.V) (fun _ => (1 : ℝ))
      (M.cutProbI41 β) (cutEdgeDerivAt M β) r :=
  Summable.of_norm (by simpa only [Real.norm_eq_abs] using
    summable_abs_sMomentInfFluxAt_of_cutMomentAt_two M β hr hoff h2)

end PercLib.CriticalLRP.I49AllSubcritical

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I49AllSubcritical

open Orchestration

attribute [local instance] Classical.propDecidable

lemma integral_pivotWeightAt_shift (M : SourceModelData) (β : ℝ≥0) (r : ℝ)
    (a b c t : M.V) :
    ∫⁻ ω, PivotFlux.pivotWeight M r ω (a + t) (b + t) (c + t) ∂(M.cutLawAt β r) =
      ∫⁻ ω, PivotFlux.pivotWeight M r ω a b c ∂(M.cutLawAt β r) := by
  calc ∫⁻ ω, PivotFlux.pivotWeight M r ω (a + t) (b + t) (c + t) ∂(M.cutLawAt β r)
      = ∫⁻ ω, PivotFlux.pivotWeight M r (shiftConfig (-t) ω) a b c ∂(M.cutLawAt β r) := by
        refine lintegral_congr fun ω => ?_
        simpa using (PivotFlux.pivotWeight_shift M r (-t) ω (a + t) (b + t) (c + t)).symm
    _ = ∫⁻ ω, PivotFlux.pivotWeight M r ω a b c ∂(M.cutLawAt β r).map (shiftConfig (-t)) := by
        rw [lintegral_map (PivotFlux.measurable_pivotWeight M r a b c) (measurable_shiftConfig (-t))]
    _ = _ := by rw [M.cutLawAt_map_shiftConfig β r (-t)]

lemma massTransportAt (M : SourceModelData) (β : ℝ≥0) (r : ℝ) :
    (∑' b : M.V, ∑' c : M.V,
      ∫⁻ ω, PivotFlux.pivotWeight M r ω 0 b c ∂(M.cutLawAt β r)) =
    ∑' a : M.V, ∑' c : M.V,
      ∫⁻ ω, PivotFlux.pivotWeight M r ω a 0 c ∂(M.cutLawAt β r) :=
  PercLib.CriticalLRP.tsum_mass_transport₃
    (fun a b c => ∫⁻ ω, PivotFlux.pivotWeight M r ω a b c ∂(M.cutLawAt β r))
    (fun a b c t => integral_pivotWeightAt_shift M β r a b c t)

lemma lintegral_paperSumAt_eq_exclMassAt (M : SourceModelData) (β : ℝ≥0) (r : ℝ) :
    ∫⁻ ω, PivotFlux.paperSum M r ω ∂(M.cutLawAt β r) = exclMassAt M β r := by
  unfold PivotFlux.paperSum
  calc ∫⁻ ω, (∑' b : M.V, ∑' c : M.V, PivotFlux.pivotWeight M r ω 0 b c)
        ∂(M.cutLawAt β r)
      = ∑' b : M.V, ∑' c : M.V,
          ∫⁻ ω, PivotFlux.pivotWeight M r ω 0 b c ∂(M.cutLawAt β r) :=
        PivotFlux.lintegral_paperSum M _ r
    _ = ∑' a : M.V, ∑' c : M.V,
          ∫⁻ ω, PivotFlux.pivotWeight M r ω a 0 c ∂(M.cutLawAt β r) := massTransportAt M β r
    _ = ∫⁻ ω, (∑' a : M.V, ∑' c : M.V, PivotFlux.pivotWeight M r ω a 0 c)
          ∂(M.cutLawAt β r) := (PivotFlux.lintegral_reindexed M _ r).symm
    _ = ∫⁻ ω, PivotFlux.exclIntegrand M r ω ∂(M.cutLawAt β r) :=
        lintegral_congr fun ω => PivotFlux.tsum_tsum_pivotWeight_eq M r ω
    _ = exclMassAt M β r := by
        rw [exclMassAt]
        exact lintegral_congr fun ω => by
          rw [PivotFlux.exclIntegrand, PivotFlux.ballSum_eq_finset M r ω]

lemma exclMassAt_eq_iSup_lintegral_pairIncr (M : SourceModelData) (β : ℝ≥0) (r : ℝ) :
    exclMassAt M β r = ⨆ A : Finset M.V,
      ∫⁻ ω, (∑' p : M.V × M.V,
        Orchestration.pairIncr (Orchestration.cutDist M r) ω 0 A p.1 p.2)
        ∂(M.cutLawAt β r) := by
  calc exclMassAt M β r
      = ∫⁻ ω, PivotFlux.paperSum M r ω ∂(M.cutLawAt β r) :=
        (lintegral_paperSumAt_eq_exclMassAt M β r).symm
    _ = ∫⁻ ω, ⨆ A : Finset M.V, (∑' p : M.V × M.V,
          Orchestration.pairIncr (Orchestration.cutDist M r) ω 0 A p.1 p.2)
          ∂(M.cutLawAt β r) :=
        lintegral_congr fun ω => Orchestration.paperSum_eq_iSup_tsum_pairIncr M r ω
    _ = ⨆ A : Finset M.V, ∫⁻ ω, (∑' p : M.V × M.V,
          Orchestration.pairIncr (Orchestration.cutDist M r) ω 0 A p.1 p.2)
          ∂(M.cutLawAt β r) :=
        lintegral_iSup_directed
          (fun A => (Orchestration.measurable_tsum_pairIncr
            (Orchestration.cutDist M r) 0 A).aemeasurable)
          (Orchestration.directed_tsum_pairIncr (Orchestration.cutDist M r) 0)

lemma iSup_lintegral_windowSumAt (M : SourceModelData) (β : ℝ≥0) (A : Finset M.V) (r : ℝ) :
    (⨆ X : Finset M.V, ∫⁻ ω,
      Orchestration.windowSum (Orchestration.cutDist M r) ω 0 A X ∂(M.cutLawAt β r)) =
    ∫⁻ ω, (∑' p : M.V × M.V,
      Orchestration.pairIncr (Orchestration.cutDist M r) ω 0 A p.1 p.2)
      ∂(M.cutLawAt β r) := by
  rw [← lintegral_iSup_directed
    (f := fun X : Finset M.V => fun ω =>
      Orchestration.windowSum (Orchestration.cutDist M r) ω 0 A X)
    (fun X => (Orchestration.measurable_windowSum
      (Orchestration.cutDist M r) 0 A X).aemeasurable)
    (fun X Y => ⟨X ∪ Y,
      fun ω => Orchestration.monotone_windowSum_window
        (Orchestration.cutDist M r) ω 0 A Finset.subset_union_left,
      fun ω => Orchestration.monotone_windowSum_window
        (Orchestration.cutDist M r) ω 0 A Finset.subset_union_right⟩)]
  exact lintegral_congr fun ω =>
    Orchestration.iSup_windowSum_eq_tsum (Orchestration.cutDist M r) ω 0 A

lemma exclMassAt_eq_iSup_iSup_lintegral_window (M : SourceModelData) (β : ℝ≥0) (r : ℝ) :
    exclMassAt M β r = ⨆ A : Finset M.V, ⨆ X : Finset M.V,
      ∫⁻ ω, Orchestration.windowSum (Orchestration.cutDist M r) ω 0 A X
        ∂(M.cutLawAt β r) := by
  rw [exclMassAt_eq_iSup_lintegral_pairIncr]
  exact iSup_congr fun A => (iSup_lintegral_windowSumAt M β A r).symm

lemma iSup_codeWindow_diag_lintegralAt (M : SourceModelData) (β : ℝ≥0) (r : ℝ) :
    (⨆ k : ℕ, ∫⁻ ω, Orchestration.windowSum (Orchestration.cutDist M r) ω 0
      (codeWindow M.V k) (codeWindow M.V k) ∂(M.cutLawAt β r)) = exclMassAt M β r := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun k => ?_
    rw [exclMassAt_eq_iSup_iSup_lintegral_window]
    exact le_iSup_of_le (f := fun A : Finset M.V => ⨆ X : Finset M.V,
      ∫⁻ ω, Orchestration.windowSum (Orchestration.cutDist M r) ω 0 A X ∂(M.cutLawAt β r))
      (codeWindow M.V k) (le_iSup_of_le (f := fun X : Finset M.V =>
        ∫⁻ ω, Orchestration.windowSum (Orchestration.cutDist M r) ω 0
          (codeWindow M.V k) X ∂(M.cutLawAt β r)) (codeWindow M.V k) le_rfl)
  · rw [exclMassAt_eq_iSup_iSup_lintegral_window]
    refine iSup_le fun A => iSup_le fun X => ?_
    obtain ⟨k, hk⟩ := Orchestration.exists_codeWindow_subset M.V (A ∪ X)
    refine le_iSup_of_le k (lintegral_mono fun ω => ?_)
    exact Orchestration.windowSum_le_windowSum_of_subsets
      (Orchestration.cutDist M r) ω 0
      (fun x hx => hk (Finset.mem_union_left _ hx)) (fun x hx => hk (Finset.mem_union_right _ hx))

lemma tendsto_lintegral_codeWindow_diagAt (M : SourceModelData) (β : ℝ≥0) (r : ℝ) :
    Tendsto (fun k : ℕ => ∫⁻ ω, Orchestration.windowSum (Orchestration.cutDist M r) ω 0
      (codeWindow M.V k) (codeWindow M.V k) ∂(M.cutLawAt β r)) atTop (𝓝 (exclMassAt M β r)) := by
  rw [← iSup_codeWindow_diag_lintegralAt]
  refine tendsto_atTop_iSup fun i j hij => lintegral_mono fun ω => ?_
  exact Orchestration.windowSum_le_windowSum_of_subsets
    (Orchestration.cutDist M r) ω 0 (monotone_codeWindow M.V hij) (monotone_codeWindow M.V hij)

end PercLib.CriticalLRP.I49AllSubcritical

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I49AllSubcritical

open Orchestration

attribute [local instance] Classical.propDecidable

lemma one_sub_cutProbAt_eq_exp (M : SourceModelData) (β : ℝ≥0) (r : ℝ)
    {x y : M.V} (hxy : x ≠ y) (hdist : M.S.dist x y ≤ r) :
    1 - ((M.cutProbI41 β r s(x, y) : unitInterval) : ℝ) =
      Real.exp (-((β : ℝ) * FiniteVolume.cutoffProfile M.K r (M.S.dist x y))) := by
  rw [cutProbAt_coe_eq, M.cutKernel_mk, ite_eq_right hxy,
    FiniteVolume.cutoffProfile_of_le hdist]
  ring

lemma cutEdgeDerivAt_mul_pivotalFlux_eq (M : SourceModelData) (β : ℝ≥0)
    (A : Finset M.V) {r : ℝ} {x y : M.V} (hxy : x ≠ y) (hdist : M.S.dist x y ≤ r) :
    cutEdgeDerivAt M β r s(x, y) * pivotalFlux (M.cutLawAt β r)
        (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) A) s(x, y) =
      (β : ℝ) * (-(deriv M.K r)) *
        ∫ ω, (if s(x, y) ∈ ω then 0 else
          (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) A (ω ∪ {s(x, y)}) -
            sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) A ω)) ∂(M.cutLawAt β r) := by
  classical
  have hG : Measurable (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) A) :=
    measurable_sMomentTrunc _ _ _
  have hC : ∀ ω : Config M.V, |sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) A ω| ≤
      (A.card : ℝ) := by
    intro ω
    simpa using abs_sMomentTrunc_le (fun _ => (1 : ℝ)) (0 : M.V) A ω
  have hcoef : cutEdgeDerivAt M β r s(x, y) = (β : ℝ) * (-(deriv M.K r)) *
      (1 - ((M.cutProbI41 β r s(x, y) : unitInterval) : ℝ)) := by
    rw [cutEdgeDerivAt_mk, ite_eq_right hxy, ite_eq_left hdist,
      ← one_sub_cutProbAt_eq_exp M β r hxy hdist]
  have hflip := Orchestration.one_sub_mul_pivotalFlux_eq
    (M.cutProbI41 β r) s(x, y) hG (C := (A.card : ℝ)) hC
  have hlaw : M.cutLawAt β r = PercLib.Percolation.Bond.law (M.cutProbI41 β r) :=
    cutLawAt_eq_edgeMeasure M β r
  rw [hlaw, hcoef]
  calc (β : ℝ) * (-(deriv M.K r)) *
        (1 - ((M.cutProbI41 β r s(x, y) : unitInterval) : ℝ)) *
        pivotalFlux (PercLib.Percolation.Bond.law (M.cutProbI41 β r))
          (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) A) s(x, y)
      = (β : ℝ) * (-(deriv M.K r)) *
        ((1 - ((M.cutProbI41 β r s(x, y) : unitInterval) : ℝ)) *
          pivotalFlux (PercLib.Percolation.Bond.law (M.cutProbI41 β r))
            (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) A) s(x, y)) := by ring
    _ = (β : ℝ) * (-(deriv M.K r)) *
        ∫ ω, (if s(x, y) ∈ ω then 0 else
          (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) A (ω ∪ {s(x, y)}) -
            sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) A ω))
          ∂(PercLib.Percolation.Bond.law (M.cutProbI41 β r)) := by rw [hflip]

lemma cutEdgeDerivAt_mul_pivotalFlux_eq_excl (M : SourceModelData) (β : ℝ≥0)
    (A : Finset M.V) {r : ℝ} {x y : M.V} (hxy : x ≠ y) (hdist : M.S.dist x y ≤ r) :
    cutEdgeDerivAt M β r s(x, y) * pivotalFlux (M.cutLawAt β r)
        (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) A) s(x, y) =
      (β : ℝ) * (-(deriv M.K r)) * ∫ ω, (if s(x, y) ∈ ω then 0 else
        ((if Connects ω (0 : M.V) x ∧ ¬Connects ω (0 : M.V) y then
            sMomentTrunc (fun _ => (1 : ℝ)) y A ω else 0) +
          (if Connects ω (0 : M.V) y ∧ ¬Connects ω (0 : M.V) x then
            sMomentTrunc (fun _ => (1 : ℝ)) x A ω else 0))) ∂(M.cutLawAt β r) := by
  rw [cutEdgeDerivAt_mul_pivotalFlux_eq M β A hxy hdist]
  have hpt : ∀ ω : Config M.V,
      (if s(x, y) ∈ ω then (0 : ℝ) else
        (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) A (ω ∪ {s(x, y)}) -
          sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) A ω)) =
      (if s(x, y) ∈ ω then (0 : ℝ) else
        ((if Connects ω (0 : M.V) x ∧ ¬Connects ω (0 : M.V) y then
            sMomentTrunc (fun _ => (1 : ℝ)) y A ω else 0) +
          (if Connects ω (0 : M.V) y ∧ ¬Connects ω (0 : M.V) x then
            sMomentTrunc (fun _ => (1 : ℝ)) x A ω else 0))) := by
    intro ω
    by_cases h : s(x, y) ∈ ω
    · simp [h]
    · simp only [h, ite_false]
      exact Orchestration.sMomentTrunc_union_edge_sub A 0 ω hxy
  rw [show (fun ω => (if s(x, y) ∈ ω then (0 : ℝ) else
      (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) A (ω ∪ {s(x, y)}) -
        sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) A ω))) =
    (fun ω => (if s(x, y) ∈ ω then (0 : ℝ) else
      ((if Connects ω (0 : M.V) x ∧ ¬Connects ω (0 : M.V) y then
          sMomentTrunc (fun _ => (1 : ℝ)) y A ω else 0) +
        (if Connects ω (0 : M.V) y ∧ ¬Connects ω (0 : M.V) x then
          sMomentTrunc (fun _ => (1 : ℝ)) x A ω else 0)))) from funext hpt]

lemma cutEdgeDerivAt_mul_pivotalFlux_eq_edgeIncr_of_dist (M : SourceModelData) (β : ℝ≥0)
    (A : Finset M.V) {r : ℝ} {x y : M.V} (hxy : x ≠ y) (hdist : M.S.dist x y ≤ r) :
    cutEdgeDerivAt M β r s(x, y) * pivotalFlux (M.cutLawAt β r)
        (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) A) s(x, y) =
      (β : ℝ) * (-(deriv M.K r)) *
        (∫⁻ ω, Orchestration.edgeIncr (Orchestration.cutDist M r)
          (Orchestration.cutDist_symm M r) ω 0 A s(x, y) ∂(M.cutLawAt β r)).toReal := by
  rw [cutEdgeDerivAt_mul_pivotalFlux_eq_excl M β A hxy hdist]
  have hpt : ∀ ω : Config M.V,
      (if s(x, y) ∈ ω then (0 : ℝ) else Orchestration.exclIncr ω 0 A x y) =
        (Orchestration.edgeIncr (Orchestration.cutDist M r)
          (Orchestration.cutDist_symm M r) ω 0 A s(x, y)).toReal := by
    intro ω
    have hyx : Orchestration.cutDist M r y x := (Orchestration.cutDist_symm M r x y).mp hdist
    rw [← Orchestration.ofReal_closed_exclIncr_eq_edgeIncr
      (Orchestration.cutDist M r) (Orchestration.cutDist_symm M r) ω 0 A x y hyx]
    refine (ENNReal.toReal_ofReal ?_).symm
    by_cases h : s(x, y) ∈ ω
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      exact Orchestration.exclIncr_nonneg ω 0 A x y
  have hEq : (∫ ω, (if s(x, y) ∈ ω then (0 : ℝ) else
        Orchestration.exclIncr ω 0 A x y) ∂(M.cutLawAt β r)) =
      ∫ ω, (Orchestration.edgeIncr (Orchestration.cutDist M r)
        (Orchestration.cutDist_symm M r) ω 0 A s(x, y)).toReal ∂(M.cutLawAt β r) :=
    integral_congr_ae (Eventually.of_forall hpt)
  rw [hEq, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun ω => ENNReal.toReal_nonneg)
    ((Orchestration.measurable_edgeIncr (Orchestration.cutDist M r)
      (Orchestration.cutDist_symm M r) 0 A s(x, y)).ennreal_toReal.aestronglyMeasurable)]
  exact congrArg (fun t => (β : ℝ) * (-(deriv M.K r)) * t)
    (congrArg ENNReal.toReal (lintegral_congr fun ω => ENNReal.ofReal_toReal
      (Orchestration.edgeIncr_ne_top (Orchestration.cutDist M r)
        (Orchestration.cutDist_symm M r) ω 0 A s(x, y))))

lemma cutEdgeDerivAt_mul_pivotalFlux_eq_edgeIncr (M : SourceModelData) (β : ℝ≥0)
    (A : Finset M.V) (r : ℝ) (e : Sym2 M.V) :
    cutEdgeDerivAt M β r e * pivotalFlux (M.cutLawAt β r)
        (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) A) e =
      (β : ℝ) * (-(deriv M.K r)) *
        (∫⁻ ω, Orchestration.edgeIncr (Orchestration.cutDist M r)
          (Orchestration.cutDist_symm M r) ω 0 A e ∂(M.cutLawAt β r)).toReal := by
  classical
  induction e using Sym2.ind with
  | _ x y =>
    by_cases hxy : x = y
    · subst hxy
      rw [cutEdgeDerivAt_mk, ite_eq_left rfl, zero_mul]
      simp [Orchestration.edgeIncr_loop]
    · by_cases hdist : M.S.dist x y ≤ r
      · exact cutEdgeDerivAt_mul_pivotalFlux_eq_edgeIncr_of_dist M β A hxy hdist
      · rw [cutEdgeDerivAt_mk, ite_eq_right hxy, ite_eq_right hdist, zero_mul]
        have hedge : (fun ω : Config M.V => Orchestration.edgeIncr
            (Orchestration.cutDist M r) (Orchestration.cutDist_symm M r) ω 0 A s(x, y)) =
          fun _ => 0 := by
          funext ω
          rw [Orchestration.edgeIncr_mk]
          have h1 : ¬ Orchestration.cutDist M r x y := hdist
          have h2 : ¬ Orchestration.cutDist M r y x :=
            fun hh => hdist ((Orchestration.cutDist_symm M r y x).mp hh)
          simp [Orchestration.pairIncr, h1, h2]
        rw [hedge]
        simp

lemma lintegral_edgeIncrAt_ne_top (M : SourceModelData) (β : ℝ≥0)
    (A : Finset M.V) (r : ℝ) (e : Sym2 M.V) :
    ∫⁻ ω, Orchestration.edgeIncr (Orchestration.cutDist M r)
      (Orchestration.cutDist_symm M r) ω 0 A e ∂(M.cutLawAt β r) ≠ ⊤ := by
  have hb : ∀ ω : Config M.V, Orchestration.edgeIncr (Orchestration.cutDist M r)
      (Orchestration.cutDist_symm M r) ω 0 A e ≤ (A.card : ℝ≥0∞) + (A.card : ℝ≥0∞) := by
    induction e using Sym2.ind with
    | _ x y =>
      intro ω
      rw [Orchestration.edgeIncr_mk]
      have h1 : Orchestration.pairIncr (Orchestration.cutDist M r) ω 0 A x y ≤
          (A.card : ℝ≥0∞) := by
        refine le_trans ?_ (Orchestration.sMomentTruncENN_one_le_card y A ω)
        rw [Orchestration.pairIncr]
        have h2 : (if Connects ω (0 : M.V) x then (1 : ℝ≥0∞) else 0) ≤ 1 := by split <;> simp
        have h3 : (if Orchestration.cutDist M r y x then (1 : ℝ≥0∞) else 0) ≤ 1 := by
          split <;> simp
        have h4 : (if ¬Connects ω x y then (1 : ℝ≥0∞) else 0) ≤ 1 := by split <;> simp
        calc
          _ ≤ 1 * 1 * 1 * sMomentTruncENN (fun _ => (1 : ℝ)) y A ω := by gcongr
          _ = sMomentTruncENN (fun _ => (1 : ℝ)) y A ω := by simp
      have h5 : Orchestration.pairIncr (Orchestration.cutDist M r) ω 0 A y x ≤
          (A.card : ℝ≥0∞) := by
        refine le_trans ?_ (Orchestration.sMomentTruncENN_one_le_card x A ω)
        rw [Orchestration.pairIncr]
        have h2 : (if Connects ω (0 : M.V) y then (1 : ℝ≥0∞) else 0) ≤ 1 := by split <;> simp
        have h3 : (if Orchestration.cutDist M r x y then (1 : ℝ≥0∞) else 0) ≤ 1 := by
          split <;> simp
        have h4 : (if ¬Connects ω y x then (1 : ℝ≥0∞) else 0) ≤ 1 := by split <;> simp
        calc
          _ ≤ 1 * 1 * 1 * sMomentTruncENN (fun _ => (1 : ℝ)) x A ω := by gcongr
          _ = sMomentTruncENN (fun _ => (1 : ℝ)) x A ω := by simp
      exact add_le_add h1 h5
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hb)
  simp

lemma sum_cutEdgeDerivAt_mul_pivotalFlux_eq_sum_pairIncr (M : SourceModelData) (β : ℝ≥0)
    (A X : Finset M.V) (r : ℝ) :
    ∑ e ∈ X.sym2, cutEdgeDerivAt M β r e * pivotalFlux (M.cutLawAt β r)
        (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) A) e =
      (β : ℝ) * (-(deriv M.K r)) *
        (∫⁻ ω, (∑ x ∈ X, ∑ y ∈ X, Orchestration.pairIncr
          (Orchestration.cutDist M r) ω 0 A x y) ∂(M.cutLawAt β r)).toReal := by
  rw [Finset.sum_congr rfl (fun e _ => cutEdgeDerivAt_mul_pivotalFlux_eq_edgeIncr M β A r e)]
  rw [← Finset.mul_sum]
  congr 1
  rw [← ENNReal.toReal_sum (fun e _ => lintegral_edgeIncrAt_ne_top M β A r e)]
  rw [← lintegral_finsetSum (μ := M.cutLawAt β r)
    (f := fun e ω => Orchestration.edgeIncr (Orchestration.cutDist M r)
      (Orchestration.cutDist_symm M r) ω 0 A e) (s := X.sym2)
    (fun e _ => Orchestration.measurable_edgeIncr
      (Orchestration.cutDist M r) (Orchestration.cutDist_symm M r) 0 A e)]
  exact congrArg ENNReal.toReal (lintegral_congr fun ω =>
    (Orchestration.sum_pairIncr_eq_sum_edgeIncr (Orchestration.cutDist M r)
      (Orchestration.cutDist_symm M r) ω 0 A X).symm)

lemma tendsto_sum_cutEdgeDerivAt_mul_pivotalFlux (M : SourceModelData) (β : ℝ≥0) (r : ℝ)
    (hE : exclMassAt M β r ≠ ⊤) :
    Tendsto (fun k : ℕ => ∑ e ∈ (codeWindow M.V k).sym2, cutEdgeDerivAt M β r e *
      pivotalFlux (M.cutLawAt β r) (sMomentTrunc (fun _ => (1 : ℝ)) 0
        (codeWindow M.V k)) e) atTop
      (𝓝 ((β : ℝ) * (-(deriv M.K r)) * (exclMassAt M β r).toReal)) := by
  have h : Tendsto (fun k : ℕ => (∫⁻ ω,
      Orchestration.windowSum (Orchestration.cutDist M r) ω 0
        (codeWindow M.V k) (codeWindow M.V k) ∂(M.cutLawAt β r)).toReal)
      atTop (𝓝 ((exclMassAt M β r).toReal)) :=
    (ENNReal.tendsto_toReal hE).comp (tendsto_lintegral_codeWindow_diagAt M β r)
  have h2 := h.const_mul ((β : ℝ) * (-(deriv M.K r)))
  refine h2.congr' ?_
  filter_upwards with k
  exact (sum_cutEdgeDerivAt_mul_pivotalFlux_eq_sum_pairIncr M β
    (codeWindow M.V k) (codeWindow M.V k) r).symm

lemma integrable_flipDiff_sMomentTruncAt_singleton (M : SourceModelData) (β : ℝ≥0)
    (r : ℝ) (y : M.V) (e : Sym2 M.V) :
    Integrable (flipDiff (sMomentTrunc (fun _ => (1 : ℝ)) 0 ({y} : Finset M.V)) e)
      (M.cutLawAt β r) :=
  Integrable.of_bound (M.measurable_flipDiff_sMomentTrunc_singleton y e).aestronglyMeasurable 2
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact M.abs_flipDiff_sMomentTrunc_singleton_le y e ω)

lemma pivotalFlux_sMomentTruncAt_eq_sum_singleton (M : SourceModelData) (β : ℝ≥0)
    (r : ℝ) (A : Finset M.V) (e : Sym2 M.V) :
    pivotalFlux (M.cutLawAt β r) (sMomentTrunc (fun _ => (1 : ℝ)) 0 A) e =
      ∑ y ∈ A, pivotalFlux (M.cutLawAt β r)
        (sMomentTrunc (fun _ => (1 : ℝ)) 0 ({y} : Finset M.V)) e := by
  have hsplit : sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) A = fun ω => ∑ y ∈ A,
      sMomentTrunc (fun _ => (1 : ℝ)) 0 ({y} : Finset M.V) ω := by
    funext ω
    simp [sMomentTrunc]
  rw [pivotalFlux, hsplit]
  have hfun : (fun ω => flipDiff (fun ω => ∑ y ∈ A,
      sMomentTrunc (fun _ => (1 : ℝ)) 0 ({y} : Finset M.V) ω) e ω) =
      fun ω => ∑ y ∈ A, flipDiff (sMomentTrunc (fun _ => (1 : ℝ)) 0
        ({y} : Finset M.V)) e ω := funext fun ω => M.flipDiff_finsetSum
  rw [hfun]
  exact integral_finsetSum A fun y _ => integrable_flipDiff_sMomentTruncAt_singleton M β r y e

lemma sum_cutEdgeDerivAt_mul_pivotalFlux_eq_sum_pairFluxAt (M : SourceModelData) (β : ℝ≥0)
    (A X : Finset M.V) (r : ℝ) :
    ∑ e ∈ X.sym2, cutEdgeDerivAt M β r e * pivotalFlux (M.cutLawAt β r)
        (sMomentTrunc (fun _ => (1 : ℝ)) 0 A) e =
      ∑ y ∈ A, ∑ e ∈ X.sym2, pairFluxAt M β r y e := by
  have h : ∀ e ∈ X.sym2, cutEdgeDerivAt M β r e * pivotalFlux (M.cutLawAt β r)
      (sMomentTrunc (fun _ => (1 : ℝ)) 0 A) e = ∑ y ∈ A, pairFluxAt M β r y e := by
    intro e _
    rw [pivotalFlux_sMomentTruncAt_eq_sum_singleton, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => rfl
  rw [Finset.sum_congr rfl h, Finset.sum_comm]

lemma tendsto_sum_rect_pairFluxAt (M : SourceModelData) (β : ℝ≥0) {r : ℝ}
    (habs : Summable fun p : M.V × Sym2 M.V => |pairFluxAt M β r p.1 p.2|) :
    Tendsto (fun k : ℕ => ∑ p ∈ codeWindow M.V k ×ˢ (codeWindow M.V k).sym2,
      pairFluxAt M β r p.1 p.2) atTop (𝓝 (∑' p : M.V × Sym2 M.V, pairFluxAt M β r p.1 p.2)) :=
  ((Summable.of_norm (by simpa [Real.norm_eq_abs] using habs)).hasSum).comp
    M.tendsto_codeWindow_product

lemma summable_abs_pairFluxAt_of_nonneg (M : SourceModelData) (β : ℝ≥0) {r : ℝ}
    (hnn : ∀ (y : M.V) (e : Sym2 M.V), 0 ≤ pairFluxAt M β r y e)
    (hinner : ∀ y : M.V, Summable fun e : Sym2 M.V => pairFluxAt M β r y e)
    (hsumm : Summable fun y : M.V => sMomentInfFlux 0 {y} (fun _ => (1 : ℝ))
      (M.cutProbI41 β) (cutEdgeDerivAt M β) r) :
    Summable fun p : M.V × Sym2 M.V => |pairFluxAt M β r p.1 p.2| := by
  have hfluxnn : ∀ y : M.V, 0 ≤ sMomentInfFlux 0 {y} (fun _ => (1 : ℝ))
      (M.cutProbI41 β) (cutEdgeDerivAt M β) r := fun y => tsum_nonneg fun e => hnn y e
  refine summable_of_sum_le (f := fun p : M.V × Sym2 M.V => |pairFluxAt M β r p.1 p.2|)
    (c := ∑' y : M.V, sMomentInfFlux 0 {y} (fun _ => (1 : ℝ))
      (M.cutProbI41 β) (cutEdgeDerivAt M β) r) (fun p => abs_nonneg _) fun s => ?_
  have hrect : ∀ p : M.V × Sym2 M.V, |pairFluxAt M β r p.1 p.2| = pairFluxAt M β r p.1 p.2 :=
    fun p => abs_of_nonneg (hnn p.1 p.2)
  rw [Finset.sum_congr rfl fun p _ => hrect p]
  calc ∑ p ∈ s, pairFluxAt M β r p.1 p.2
      ≤ ∑ p ∈ s.image Prod.fst ×ˢ s.image Prod.snd, pairFluxAt M β r p.1 p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun p hp => Finset.mem_product.mpr
            ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩)
          (fun p _ _ => hnn p.1 p.2)
    _ = ∑ y ∈ s.image Prod.fst, ∑ e ∈ s.image Prod.snd, pairFluxAt M β r y e :=
      Finset.sum_product _ _ _
    _ ≤ ∑ y ∈ s.image Prod.fst, ∑' e : Sym2 M.V, pairFluxAt M β r y e :=
      Finset.sum_le_sum fun y _ => (hinner y).sum_le_tsum _ fun e _ => hnn y e
    _ = ∑ y ∈ s.image Prod.fst, sMomentInfFlux 0 {y} (fun _ => (1 : ℝ))
        (M.cutProbI41 β) (cutEdgeDerivAt M β) r :=
      Finset.sum_congr rfl fun y _ => (sMomentInfFluxAt_eq_tsum_pairFluxAt M β {y} r).symm
    _ ≤ ∑' y : M.V, sMomentInfFlux 0 {y} (fun _ => (1 : ℝ))
        (M.cutProbI41 β) (cutEdgeDerivAt M β) r :=
      hsumm.sum_le_tsum _ fun y _ => hfluxnn y

lemma tsum_sMomentInfFluxAt_eq_mul_exclMassAt (M : SourceModelData) (β : ℝ≥0) {r : ℝ}
    (hE : exclMassAt M β r ≠ ⊤)
    (habs : Summable fun p : M.V × Sym2 M.V => |pairFluxAt M β r p.1 p.2|) :
    (∑' y : M.V, sMomentInfFlux 0 {y} (fun _ => (1 : ℝ))
      (M.cutProbI41 β) (cutEdgeDerivAt M β) r) =
      (β : ℝ) * (-(deriv M.K r)) * (exclMassAt M β r).toReal := by
  have hrect := tendsto_sum_rect_pairFluxAt M β habs
  have hD := tendsto_sum_cutEdgeDerivAt_mul_pivotalFlux M β r hE
  have hcongr : (fun k : ℕ => ∑ e ∈ (codeWindow M.V k).sym2, cutEdgeDerivAt M β r e *
      pivotalFlux (M.cutLawAt β r) (sMomentTrunc (fun _ => (1 : ℝ)) 0
        (codeWindow M.V k)) e) =
      fun k : ℕ => ∑ p ∈ codeWindow M.V k ×ˢ (codeWindow M.V k).sym2,
        pairFluxAt M β r p.1 p.2 := by
    funext k
    rw [sum_cutEdgeDerivAt_mul_pivotalFlux_eq_sum_pairFluxAt, Finset.sum_product]
  have hval : (∑' p : M.V × Sym2 M.V, pairFluxAt M β r p.1 p.2) =
      (β : ℝ) * (-(deriv M.K r)) * (exclMassAt M β r).toReal :=
    tendsto_nhds_unique hrect (hcongr ▸ hD)
  have hsum : Summable fun p : M.V × Sym2 M.V => pairFluxAt M β r p.1 p.2 :=
    Summable.of_norm (by simpa [Real.norm_eq_abs] using habs)
  calc (∑' y : M.V, sMomentInfFlux 0 {y} (fun _ => (1 : ℝ))
      (M.cutProbI41 β) (cutEdgeDerivAt M β) r)
      = ∑' y : M.V, ∑' e : Sym2 M.V, pairFluxAt M β r y e :=
        tsum_congr fun y => sMomentInfFluxAt_eq_tsum_pairFluxAt M β {y} r
    _ = ∑' p : M.V × Sym2 M.V, pairFluxAt M β r p.1 p.2 :=
      (hsum.tsum_prod (f := fun p : M.V × Sym2 M.V => pairFluxAt M β r p.1 p.2)).symm
    _ = (β : ℝ) * (-(deriv M.K r)) * (exclMassAt M β r).toReal := hval

lemma tsum_sMomentInfFluxAt_eq_rhsScalarAt (M : SourceModelData) (β : ℝ≥0)
    {r : ℝ} (hr : 0 < r) (hoff : r ∉ M.attainedRadii) (h2 : M.cutMomentAt β 2 r ≠ ⊤) :
    (∑' y : M.V, sMomentInfFlux 0 {y} (fun _ => (1 : ℝ))
      (M.cutProbI41 β) (cutEdgeDerivAt M β) r) = rhsScalarAt M β r := by
  have hE := exclMassAt_ne_top_of_secondMoment M β h2
  have hsumm := summable_sMomentInfFluxAt_of_cutMomentAt_two M β hr hoff h2
  have hinner : ∀ y : M.V, Summable fun e : Sym2 M.V => pairFluxAt M β r y e := fun y =>
    summable_pairFluxAt M β hr hoff y (mixedAt_ne_top_of_cutMomentAt_two M β h2 y)
  have habs := summable_abs_pairFluxAt_of_nonneg M β
    (fun y e => pairFluxAt_nonneg M β hr y e) hinner hsumm
  rw [tsum_sMomentInfFluxAt_eq_mul_exclMassAt M β hE habs, rhsScalarAt, exclScalarAt]

end PercLib.CriticalLRP.I49AllSubcritical

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I49AllSubcritical

open Orchestration

attribute [local instance] Classical.propDecidable

lemma cutProbAt_lt_one (M : SourceModelData) (β : ℝ≥0) (r : ℝ) (e : Sym2 M.V) :
    M.cutProbI41 β r e < 1 := by
  have hcoe : ((M.cutProbI41 β r e : unitInterval) : ℝ) =
      1 - Real.exp (-((β : ℝ) * M.cutKernel r e)) := cutProbAt_coe_eq M β r e
  have hpos : 0 < Real.exp (-((β : ℝ) * M.cutKernel r e)) := Real.exp_pos _
  rw [← Subtype.coe_lt_coe, hcoe]
  have hone : ((1 : unitInterval) : ℝ) = 1 := rfl
  rw [hone]
  linarith

lemma pairAt_le (M : SourceModelData) (β : ℝ≥0) (r : ℝ) (y : M.V) :
    ∫⁻ ω, clusterVol ω (0 : M.V) * clusterVol ω y ∂(M.cutLawAt β r) ≤
      M.cutMassAtBeta β r 0 * M.cutMassAtBeta β r 0 +
        ∫⁻ ω, clusterVol ω (0 : M.V) ^ 2 *
          (connSet (0 : M.V) y).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂(M.cutLawAt β r) := by
  have h := PercLib.CriticalLRP.edgeMeasure_clusterVol_pair_le
    (M.cutProbI41 β r) (cutProbAt_lt_one M β r) (0 : M.V) y
  rw [← cutLawAt_eq_edgeMeasure M β] at h
  have htrans : ∫⁻ ω, clusterVol ω y ∂(M.cutLawAt β r) = M.cutMassAtBeta β r 0 := by
    have h' := M.lintegral_clusterVol_pow_vertex_at β r y 1
    simp only [pow_one] at h'
    calc
      (∫⁻ ω, clusterVol ω y ∂(M.cutLawAt β r)) = M.cutMomentAt β 1 r := by simpa using h'
      _ = M.cutMassAtBeta β r 0 := (cutMassAtBeta_eq_cutMomentAt M β r).symm
  rw [htrans] at h
  change _ ≤ (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.cutLawAt β r)) *
    M.cutMassAtBeta β r 0 + _
  exact h

lemma pairMassAt_le (M : SourceModelData) (β : ℝ≥0) (r : ℝ) :
    E1Sign.pairMassAt M β r ≤ ((M.ball r).ncard : ℝ≥0∞) *
      (M.cutMassAtBeta β r 0) ^ 2 + E1Sign.connMassAt M β r := by
  have hsplit : ∀ ω : Config M.V, clusterVol ω (0 : M.V) *
      ∑ y ∈ E1Sign.ballF M r, clusterVol ω y =
      ∑ y ∈ E1Sign.ballF M r, clusterVol ω (0 : M.V) * clusterVol ω y := fun ω =>
    Finset.mul_sum (s := E1Sign.ballF M r) (f := fun y => clusterVol ω y)
      (a := clusterVol ω (0 : M.V))
  have hsum : ∑ y ∈ E1Sign.ballF M r, ∫⁻ ω, clusterVol ω (0 : M.V) ^ 2 *
      (connSet (0 : M.V) y).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂(M.cutLawAt β r) =
      ∫⁻ ω, clusterVol ω (0 : M.V) ^ 2 * ∑ y ∈ E1Sign.ballF M r,
        (connSet (0 : M.V) y).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂(M.cutLawAt β r) := by
    rw [← lintegral_finsetSum]
    · exact lintegral_congr fun ω => (Finset.mul_sum (s := E1Sign.ballF M r)
      (f := fun y => (connSet (0 : M.V) y).indicator (fun _ => (1 : ℝ≥0∞)) ω)
      (a := clusterVol ω (0 : M.V) ^ 2)).symm
    · intro y _
      exact ((measurable_clusterVol (0 : M.V)).pow_const 2).mul
        (measurable_const.indicator (measurableSet_connects (0 : M.V) y))
  rw [E1Sign.pairMassAt, E1Sign.connMassAt]
  calc ∫⁻ ω, clusterVol ω (0 : M.V) * ∑ y ∈ E1Sign.ballF M r, clusterVol ω y
        ∂(M.cutLawAt β r)
      = ∫⁻ ω, ∑ y ∈ E1Sign.ballF M r, clusterVol ω (0 : M.V) * clusterVol ω y
          ∂(M.cutLawAt β r) := lintegral_congr hsplit
    _ = ∑ y ∈ E1Sign.ballF M r, ∫⁻ ω, clusterVol ω (0 : M.V) * clusterVol ω y
          ∂(M.cutLawAt β r) :=
        lintegral_finsetSum _ (fun y _ => (measurable_clusterVol (0 : M.V)).mul
          (measurable_clusterVol y))
    _ ≤ ∑ y ∈ E1Sign.ballF M r, (M.cutMassAtBeta β r 0 * M.cutMassAtBeta β r 0 +
          ∫⁻ ω, clusterVol ω (0 : M.V) ^ 2 *
            (connSet (0 : M.V) y).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂(M.cutLawAt β r)) :=
        Finset.sum_le_sum fun y _ => pairAt_le M β r y
    _ = ((M.ball r).ncard : ℝ≥0∞) * (M.cutMassAtBeta β r 0 * M.cutMassAtBeta β r 0) +
          ∑ y ∈ E1Sign.ballF M r, ∫⁻ ω, clusterVol ω (0 : M.V) ^ 2 *
            (connSet (0 : M.V) y).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂(M.cutLawAt β r) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, E1Sign.card_ballF, nsmul_eq_mul]
    _ = ((M.ball r).ncard : ℝ≥0∞) * (M.cutMassAtBeta β r 0) ^ 2 +
          ∫⁻ ω, clusterVol ω (0 : M.V) ^ 2 * ∑ y ∈ E1Sign.ballF M r,
            (cluster ω (0 : M.V)).indicator (fun _ => (1 : ℝ≥0∞)) y ∂(M.cutLawAt β r) := by
        have hpt : ∀ ω : Config M.V, clusterVol ω (0 : M.V) ^ 2 *
            ∑ y ∈ E1Sign.ballF M r, (connSet (0 : M.V) y).indicator
              (fun _ => (1 : ℝ≥0∞)) ω =
            clusterVol ω (0 : M.V) ^ 2 * ∑ y ∈ E1Sign.ballF M r,
              (cluster ω (0 : M.V)).indicator (fun _ => (1 : ℝ≥0∞)) y := by
          intro ω
          congr 1
        rw [hsum, lintegral_congr hpt, pow_two]

lemma exclMassAt_le (M : SourceModelData) (β : ℝ≥0) (r : ℝ)
    (hT : E1Sign.connMassAt M β r ≠ ⊤) :
    exclMassAt M β r ≤ ((M.ball r).ncard : ℝ≥0∞) * (M.cutMassAtBeta β r 0) ^ 2 := by
  have h1 := pairMassAt_le M β r
  have h2 := pairMassAt_eq_connMassAt_add_exclMassAt M β r
  rw [h2, add_comm (E1Sign.connMassAt M β r) (exclMassAt M β r)] at h1
  exact ENNReal.le_of_add_le_add_right hT h1

lemma exclMassAt_le_ball_mul_cutMomentAt_two (M : SourceModelData) (β : ℝ≥0)
    {r b : ℝ} (hrb : r ≤ b) (h2b : M.cutMomentAt β 2 b ≠ ⊤) :
    exclMassAt M β r ≤ ((M.ball b).ncard : ℝ≥0∞) * (M.cutMomentAt β 2 b) ^ 2 := by
  have h2r : M.cutMomentAt β 2 r ≠ ⊤ := cutMomentAt_ne_top_of_le M β hrb 2 h2b
  have hT : E1Sign.connMassAt M β r ≠ ⊤ := connMassAt_ne_top_of_secondMoment M β h2r
  have hcard : ((M.ball r).ncard : ℝ≥0∞) ≤ ((M.ball b).ncard : ℝ≥0∞) := by
    exact_mod_cast Set.ncard_le_ncard (PercLib.CriticalLRP.BallAverage.ball_mono M hrb)
      (M.finite_ball b)
  have hcut : M.cutMassAtBeta β r 0 ≤ M.cutMomentAt β 2 b := by
    rw [cutMassAtBeta_eq_cutMomentAt]
    exact (cutMomentAt_one_le_two M β r).trans (M.cutMomentAt_monotone β 2 hrb)
  calc exclMassAt M β r
      ≤ ((M.ball r).ncard : ℝ≥0∞) * (M.cutMassAtBeta β r 0) ^ 2 := exclMassAt_le M β r hT
    _ ≤ ((M.ball b).ncard : ℝ≥0∞) * (M.cutMomentAt β 2 b) ^ 2 :=
      mul_le_mul hcard (pow_le_pow_left' hcut 2) bot_le bot_le

lemma exclScalarAt_le_of_le (M : SourceModelData) (β : ℝ≥0) {r b : ℝ}
    (hrb : r ≤ b) (h2b : M.cutMomentAt β 2 b ≠ ⊤) :
    exclScalarAt M β r ≤ ((M.ball b).ncard : ℝ) * (M.cutMomentAt β 2 b).toReal ^ 2 := by
  have htop : ((M.ball b).ncard : ℝ≥0∞) * (M.cutMomentAt β 2 b) ^ 2 ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top h2b)
  have h := ENNReal.toReal_mono htop (exclMassAt_le_ball_mul_cutMomentAt_two M β hrb h2b)
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast] at h
  simpa [exclScalarAt] using h

lemma abs_rhsScalarAt_le_of_window (M : SourceModelData) (β : ℝ≥0)
    {a b C : ℝ} (_ha : 0 ≤ a) (hC : ∀ r ∈ Set.Icc a b, |deriv M.K r| ≤ C)
    (hCnn : 0 ≤ C) (h2b : M.cutMomentAt β 2 b ≠ ⊤) (_hN : 0 ≤ ((M.ball b).ncard : ℝ)) :
    ∀ r ∈ Set.Icc a b, |rhsScalarAt M β r| ≤
      (β : ℝ) * C * (((M.ball b).ncard : ℝ) * (M.cutMomentAt β 2 b).toReal ^ 2) := by
  intro r hr
  have hex := exclScalarAt_le_of_le M β hr.2 h2b
  have hexnn : 0 ≤ exclScalarAt M β r := ENNReal.toReal_nonneg
  have hβ : (0 : ℝ) ≤ (β : ℝ) := β.coe_nonneg
  have hK' : |deriv M.K r| ≤ C := hC r hr
  have hcoeff : |(β : ℝ) * (-(deriv M.K r))| ≤ (β : ℝ) * C := by
    rw [abs_mul, abs_neg, abs_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left hK' hβ
  calc |rhsScalarAt M β r| = |(β : ℝ) * (-(deriv M.K r))| * exclScalarAt M β r := by
        rw [rhsScalarAt, abs_mul, abs_of_nonneg hexnn]
    _ ≤ ((β : ℝ) * C) * (((M.ball b).ncard : ℝ) * (M.cutMomentAt β 2 b).toReal ^ 2) :=
      mul_le_mul hcoeff hex hexnn (by positivity)
    _ = (β : ℝ) * C * (((M.ball b).ncard : ℝ) * (M.cutMomentAt β 2 b).toReal ^ 2) := by ring

lemma intervalIntegral_rhsScalarAt_eq_sub_of_offCornerWindow (M : SourceModelData) (β : ℝ≥0)
    {a b C : ℝ} (hwin : M.IsOffCornerWindow a b)
    (hC : ∀ r ∈ Set.Icc a b, -(deriv M.K r) ≤ C) (hC0 : 0 ≤ C)
    (h2b : M.cutMomentAt β 2 b ≠ ⊤) :
    ∀ x ∈ Set.Icc a b, ∫ t in a..x, rhsScalarAt M β t =
      cutMassRealAt M β x - cutMassRealAt M β a := by
  obtain ⟨ha, hab, hoff⟩ := hwin
  have h1b : M.cutMomentAt β 1 b ≠ ⊤ := cutMomentAt_one_ne_top_of_two M β h2b
  have hoff' : ∀ r ∈ Set.uIcc a b, r ∉ M.cornerRadii := by
    intro r hr
    rw [Set.uIcc_of_le hab] at hr
    exact hoff r hr
  have hKd : ∀ r ∈ Set.uIcc a b, DifferentiableAt ℝ M.K r := by
    intro r hr
    rw [Set.uIcc_of_le hab] at hr
    exact M.K_diff.differentiableAt (isOpen_Ioi.mem_nhds (ha.trans_le hr.1))
  have hdom : ∀ r ∈ Set.uIcc a b, Summable fun e : Sym2 M.V =>
      |cutEdgeDerivAt M β r e| * (2 * (M.cutLawAt β r).real
        {ω : Config M.V | e ∈ touchSet ω (0 : M.V)}) := by
    intro r hr
    rw [Set.uIcc_of_le hab] at hr
    exact summable_hdomAt_of_cutMoment M β (ha.trans_le hr.1)
      (cutMomentAt_ne_top_of_le M β hr.2 1 h1b)
  have hboundint : ∀ y : M.V, IntervalIntegrable
      (sMomentWeight 0 {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β))
        volume a b := fun y => intervalIntegrable_sMomentWeightAt_of_window M β ha hab hC hC0 h1b y
  have hfin : ∀ r ∈ Set.uIcc a b, M.cutMassAtBeta β r 0 ≠ ⊤ := by
    intro r hr
    rw [Set.uIcc_of_le hab] at hr
    rw [cutMassAtBeta_eq_cutMomentAt]
    exact cutMomentAt_ne_top_of_le M β hr.2 1 h1b
  have hfluxint : ∀ y : M.V, IntervalIntegrable (fun r =>
      sMomentInfFlux 0 {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r)
      volume a b := fun y => intervalIntegrable_sMomentInfFluxAt_of_window M β ha hab hC hC0 h1b y
  have hfluxnn : ∀ y : M.V, ∀ r ∈ Set.Ioc a b, 0 ≤
      sMomentInfFlux 0 {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r :=
    fun y r hr => nonneg_sMomentInfFluxAt M β (ha.trans hr.1) y
  have hsummable : ∀ r ∈ Set.Ioc a b, Summable fun y : M.V =>
      sMomentInfFlux 0 {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r := by
    intro r hr
    have hoffr : r ∉ M.attainedRadii := by
      rw [M.attainedRadii_eq_cornerRadii]
      exact hoff r (Set.Ioc_subset_Icc_self hr)
    exact summable_sMomentInfFluxAt_of_cutMomentAt_two M β (ha.trans hr.1) hoffr
      (cutMomentAt_ne_top_of_le M β hr.2 2 h2b)
  intro x hx
  have hax : a ≤ x := hx.1
  have hxb : x ≤ b := hx.2
  have hI : Set.uIcc a x ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le hax, Set.uIcc_of_le hab]
    exact Set.Icc_subset_Icc le_rfl hxb
  have hmain := intervalIntegral_tsum_sMomentInfFluxAt_eq_sub_of_kdiff M β
    M.vertexExhaustion M.monotone_vertexExhaustion M.exists_mem_vertexExhaustion
    M.edgeExhaustion M.monotone_edgeExhaustion M.exists_mem_edgeExhaustion
    (I := Set.uIcc a x) hax Set.Subset.rfl ha
    (fun r hr => hoff' r (hI hr)) (fun r hr => hKd r (hI hr))
    (fun r hr => hdom r (hI hr))
    (fun y => (hboundint y).mono_set hI)
    (fun y k => (measurable_windowFluxOf_singletonAt M β y M.edgeExhaustion k).aestronglyMeasurable)
    (fun r hr => hfin r (hI hr)) (fun y => (hfluxint y).mono_set hI)
    (fun y r hr => hfluxnn y r (Set.Ioc_subset_Ioc le_rfl hxb hr))
    (fun r hr => hsummable r (Set.Ioc_subset_Ioc le_rfl hxb hr))
  have hcongr : ∀ t ∈ Set.uIcc a x, (∑' y : M.V,
      sMomentInfFlux 0 {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) t) =
      rhsScalarAt M β t := by
    intro t ht
    have htI : t ∈ Set.uIcc a b := hI ht
    have htIcc : t ∈ Set.Icc a b := by rwa [Set.uIcc_of_le hab] at htI
    have htatt : t ∉ M.attainedRadii := by
      rw [M.attainedRadii_eq_cornerRadii]
      exact hoff' t htI
    exact tsum_sMomentInfFluxAt_eq_rhsScalarAt M β (ha.trans_le htIcc.1) htatt
      (cutMomentAt_ne_top_of_le M β htIcc.2 2 h2b)
  rw [intervalIntegral.integral_congr hcongr] at hmain
  exact hmain

lemma exclScalarAt_eq_zero_of_nonpos (M : SourceModelData) (β : ℝ≥0)
    {r : ℝ} (hr : r ≤ 0) : exclScalarAt M β r = 0 := by
  have hsum : ∀ ω : Config M.V, ∑ y ∈ E1Sign.ballF M r,
      ((cluster ω (0 : M.V))ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) y * clusterVol ω y = 0 := by
    intro ω
    apply Finset.sum_eq_zero
    intro y hy
    have hy0 : y = 0 := by
      by_contra hy0
      have hvec : toVec y ≠ 0 := by
        intro hv
        apply hy0
        funext i
        have hi := congrFun hv i
        change y i = (0 : ℤ)
        have hi' : (y i : ℝ) = 0 := by simpa [toVec] using hi
        exact_mod_cast hi'
      have hp := M.S.ρ_pos (toVec y) hvec
      have hle : M.S.ρ (toVec y) ≤ r := (E1Sign.mem_ballF M).mp hy
      have hnn : 0 ≤ M.S.ρ (toVec y) := PercLib.CriticalLRP.BallAverage.rho_nonneg M.S y
      linarith
    subst y
    simp [PercLib.Percolation.Bond.mem_cluster_self]
  simp [exclScalarAt, exclMassAt, hsum]

lemma measurable_exclScalarAt_of_moments (M : SourceModelData) (β : ℝ≥0)
    (h2 : ∀ r : ℝ, 0 < r → M.cutMomentAt β 2 r ≠ ⊤) : Measurable (exclScalarAt M β) := by
  have hpos : Measurable fun r => (E1Sign.pairMassAt M β r).toReal -
      (E1Sign.connMassAt M β r).toReal :=
    (measurable_pairMassAtReal M β).sub (measurable_connMassAtReal M β)
  have hfun : exclScalarAt M β = fun r => if 0 < r then
      (E1Sign.pairMassAt M β r).toReal - (E1Sign.connMassAt M β r).toReal else 0 := by
    funext r
    by_cases hr : 0 < r
    · rw [ite_eq_left hr]
      exact exclScalarAt_eq_pair_sub_conn M β
        (connMassAt_ne_top_of_secondMoment M β (h2 r hr))
        (exclMassAt_ne_top_of_secondMoment M β (h2 r hr))
    · rw [ite_eq_right hr]
      exact exclScalarAt_eq_zero_of_nonpos M β (le_of_not_gt hr)
  rw [hfun]
  exact hpos.ite measurableSet_Ioi measurable_const

lemma measurable_rhsScalarAt_of_moments (M : SourceModelData) (β : ℝ≥0)
    (h2 : ∀ r : ℝ, 0 < r → M.cutMomentAt β 2 r ≠ ⊤) : Measurable (rhsScalarAt M β) := by
  exact (measurable_const.mul (measurable_deriv M.K).neg).mul
    (measurable_exclScalarAt_of_moments M β h2)

lemma intervalIntegrable_rhsScalarAt_of_window (M : SourceModelData) (β : ℝ≥0)
    {a b C : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hC : ∀ r ∈ Set.Icc a b, |deriv M.K r| ≤ C) (hC0 : 0 ≤ C)
    (h2 : ∀ r : ℝ, 0 < r → M.cutMomentAt β 2 r ≠ ⊤) :
    IntervalIntegrable (rhsScalarAt M β) volume a b := by
  have h2b := h2 b (ha.trans_le hab)
  refine (intervalIntegrable_const (c := (β : ℝ) * C *
    (((M.ball b).ncard : ℝ) * (M.cutMomentAt β 2 b).toReal ^ 2))).mono_fun'
    (measurable_rhsScalarAt_of_moments M β h2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
  rw [Set.uIoc_of_le hab] at hr
  exact abs_rhsScalarAt_le_of_window M β ha.le hC hC0 h2b (Nat.cast_nonneg _)
    r ⟨hr.1.le, hr.2⟩

end PercLib.CriticalLRP.I49AllSubcritical

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I49AllSubcritical

open Orchestration

attribute [local instance] Classical.propDecidable

lemma continuousAt_cutProbAt (M : SourceModelData) (β : ℝ≥0) (r0 : ℝ) (hr0 : 0 < r0)
    (e : Sym2 M.V) : ContinuousAt (fun r => ((M.cutProbI41 β r e : unitInterval) : ℝ)) r0 := by
  classical
  induction e using Sym2.ind with
  | h x y =>
    by_cases hxy : x = y
    · subst hxy
      have hfun : (fun r => ((M.cutProbI41 β r s(x, x) : unitInterval) : ℝ)) = fun _ => 0 := by
        funext r
        rw [cutProbAt_coe_eq, M.cutKernel_mk, ite_eq_left rfl]
        simp
      rw [hfun]
      exact continuousAt_const
    · have key : ContinuousAt
          (fun r => FiniteVolume.cutoffProfile M.K r (M.S.dist x y)) r0 :=
        M.tendsto_cutoffProfile (l := 𝓝 r0) (r := id) hr0 tendsto_id
      have hinner : ContinuousAt (fun r => -((β : ℝ) *
          FiniteVolume.cutoffProfile M.K r (M.S.dist x y))) r0 :=
        (continuousAt_const.mul key).neg
      have h2 : ContinuousAt (fun r => 1 - Real.exp (-((β : ℝ) *
          FiniteVolume.cutoffProfile M.K r (M.S.dist x y)))) r0 :=
        continuousAt_const.sub (Real.continuous_exp.continuousAt.comp hinner)
      exact h2.congr (Eventually.of_forall fun r => by
        change 1 - Real.exp (-((β : ℝ) *
          FiniteVolume.cutoffProfile M.K r (M.S.dist x y))) =
            ((M.cutProbI41 β r s(x, y) : unitInterval) : ℝ)
        rw [cutProbAt_coe_eq, M.cutKernel_offdiag r hxy])

lemma iSup_cutMassAtBeta_nat (M : SourceModelData) (β : ℝ≥0)
    {r : ℕ → ℝ} {r0 : ℝ} (_hr : ∀ n, 0 < r n) (hr0 : 0 < r0)
    (hmono : ∀ n, r n ≤ r (n + 1)) (hlim : Tendsto r atTop (𝓝 r0)) :
    (⨆ n, M.cutMassAtBeta β (r n) 0) = M.cutMassAtBeta β r0 0 := by
  have h := PercLib.CriticalLRP.iSup_lintegral_clusterVol
    (p := fun n => M.cutProbI41 β (r n)) (q := M.cutProbI41 β r0)
    (fun n e => cutProbAt_mono M β (hmono n) e)
    (fun e => (continuousAt_cutProbAt M β r0 hr0 e).tendsto.comp hlim) (0 : M.V)
  simpa only [SourceModelData.cutMassAtBeta, SourceModelData.cutLawAt,
    longRangeMeasure, SourceModelData.cutProbI41] using h

lemma tendsto_cutMassAtBeta_nat (M : SourceModelData) (β : ℝ≥0)
    {r : ℕ → ℝ} {r0 : ℝ} (hr : ∀ n, 0 < r n) (hr0 : 0 < r0)
    (hmono : ∀ n, r n ≤ r (n + 1)) (hlim : Tendsto r atTop (𝓝 r0)) :
    Tendsto (fun n => M.cutMassAtBeta β (r n) 0) atTop (𝓝 (M.cutMassAtBeta β r0 0)) := by
  rw [← iSup_cutMassAtBeta_nat M β hr hr0 hmono hlim]
  exact tendsto_atTop_iSup (monotone_nat_of_le_succ fun n => M.cutMassAtBeta_mono_radius β (hmono n))

lemma tendsto_cutMassRealAt_nat (M : SourceModelData) (β : ℝ≥0)
    {r : ℕ → ℝ} {r0 : ℝ} (hr : ∀ n, 0 < r n) (hr0 : 0 < r0)
    (hmono : ∀ n, r n ≤ r (n + 1)) (hlim : Tendsto r atTop (𝓝 r0))
    (hfin : M.cutMassAtBeta β r0 0 ≠ ⊤) :
    Tendsto (fun n => cutMassRealAt M β (r n)) atTop (𝓝 (cutMassRealAt M β r0)) :=
  (ENNReal.tendsto_toReal hfin).comp (tendsto_cutMassAtBeta_nat M β hr hr0 hmono hlim)

lemma tendsto_cutMassRealAt_nhdsLT (M : SourceModelData) (β : ℝ≥0) (r0 : ℝ) (hr0 : 0 < r0)
    (hfin : M.cutMassAtBeta β r0 0 ≠ ⊤) :
    Tendsto (cutMassRealAt M β) (𝓝[<] r0) (𝓝 (cutMassRealAt M β r0)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set r : ℕ → ℝ := fun n => r0 - r0 / ((n : ℝ) + 2) with hrdef
  have hden : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 2 := fun n => by positivity
  have hr : ∀ n : ℕ, 0 < r n := by
    intro n
    have h1 : (0 : ℝ) < (n : ℝ) + 2 := hden n
    have h2 : r0 / ((n : ℝ) + 2) < r0 := by rw [div_lt_iff₀ h1]; nlinarith
    simp only [hrdef]
    linarith
  have hmono : ∀ n : ℕ, r n ≤ r (n + 1) := by
    intro n
    have h1 : (0 : ℝ) < (n : ℝ) + 2 := hden n
    have h3 : r0 / (((n : ℝ) + 1) + 2) ≤ r0 / ((n : ℝ) + 2) := by
      apply div_le_div_of_nonneg_left hr0.le h1
      linarith
    have hcast : (((n + 1 : ℕ)) : ℝ) + 2 = ((n : ℝ) + 1) + 2 := by push_cast; ring
    simp only [hrdef]
    rw [hcast]
    linarith
  have hlim : Tendsto r atTop (𝓝 r0) := by
    have h0 : Tendsto (fun n : ℕ => r0 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa using tendsto_const_nhds.div_atTop h1
    simp only [hrdef]
    simpa using tendsto_const_nhds.sub h0
  have hseq := tendsto_cutMassRealAt_nat M β hr hr0 hmono hlim hfin
  have hev : ∀ᶠ n : ℕ in atTop, cutMassRealAt M β r0 - ε < cutMassRealAt M β (r n) :=
    (tendsto_order.1 hseq).1 (cutMassRealAt M β r0 - ε) (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hrN : r N < r0 := by
    have h1 : (0 : ℝ) < (N : ℝ) + 2 := hden N
    have h2 : 0 < r0 / ((N : ℝ) + 2) := div_pos hr0 h1
    simp only [hrdef]
    linarith
  refine ⟨r0 - r N, by linarith, ?_⟩
  intro x hxIio hxdist
  have hx1 : r N < x := by
    rw [Real.dist_eq, abs_lt] at hxdist
    linarith [hxdist.1]
  have hx2 : x < r0 := hxIio
  rw [Real.dist_eq]
  have hN' : cutMassRealAt M β r0 - ε < cutMassRealAt M β (r N) := hN N le_rfl
  have hfinx : M.cutMassAtBeta β x 0 ≠ ⊤ := ne_top_of_le_ne_top hfin
    (M.cutMassAtBeta_mono_radius β hx2.le)
  have h1 : cutMassRealAt M β (r N) ≤ cutMassRealAt M β x := by
    exact ENNReal.toReal_mono hfinx (M.cutMassAtBeta_mono_radius β hx1.le)
  have h2 : cutMassRealAt M β x ≤ cutMassRealAt M β r0 := by
    exact ENNReal.toReal_mono hfin (M.cutMassAtBeta_mono_radius β hx2.le)
  have h3 : cutMassRealAt M β r0 - ε < cutMassRealAt M β x := lt_of_lt_of_le hN' h1
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

/-- Box coordinates changed between two arbitrary-intensity cutoff profiles. -/
def markBoxChangeI49 (M : SourceModelData) (β : ℝ≥0) (r0 r R : ℝ) : Set (Sym2 M.V → ℝ) :=
  {u | ∃ e ∈ M.boxEdges R, ((M.cutProbI41 β r0 e : unitInterval) : ℝ) ≤ u e ∧
    u e < ((M.cutProbI41 β r e : unitInterval) : ℝ)}

/-- Marks on which the origin's arbitrary-intensity cutoff cluster leaves the ball `B_R`. -/
def markEscapeI49 (M : SourceModelData) (β : ℝ≥0) (r R : ℝ) : Set (Sym2 M.V → ℝ) :=
  {u | ∃ x : M.V, x ∉ M.ball R ∧ Connects (atParameter (M.cutProbI41 β r) u) (0 : M.V) x}

/-- Threshold ties in a finite box; this set has zero mark measure. -/
def boxNullI49 (M : SourceModelData) (β : ℝ≥0) (r0 R : ℝ) : Set (Sym2 M.V → ℝ) :=
  {u | ∃ e ∈ M.boxEdges R, u e = ((M.cutProbI41 β r0 e : unitInterval) : ℝ)}

end PercLib.CriticalLRP.I49AllSubcritical

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I49AllSubcritical

open Orchestration

attribute [local instance] Classical.propDecidable

lemma cutMassAtBeta_eq_mark (M : SourceModelData) (β : ℝ≥0) (r : ℝ) :
    M.cutMassAtBeta β r 0 = ∫⁻ u : Sym2 M.V → ℝ,
      clusterVol (atParameter (M.cutProbI41 β r) u) (0 : M.V) ∂(markMeasure M.V) := by
  have hlaw : M.cutMassAtBeta β r 0 =
      ∫⁻ ω, clusterVol ω (0 : M.V) ∂(edgeMeasure (M.cutProbI41 β r)) := rfl
  rw [hlaw, ← markMeasure_map_atParameter]
  rw [lintegral_map (measurable_clusterVol (0 : M.V)) (measurable_atParameter _)]

lemma measurableSet_markEscapeI49 (M : SourceModelData) (β : ℝ≥0) (r R : ℝ) :
    MeasurableSet (markEscapeI49 M β r R) := by
  have h : markEscapeI49 M β r R = ⋃ x : M.V, {u : Sym2 M.V → ℝ |
      x ∉ M.ball R ∧ Connects (atParameter (M.cutProbI41 β r) u) (0 : M.V) x} := by
    ext u
    simp only [markEscapeI49, Set.mem_iUnion]
    exact exists_congr fun x => by simp
  rw [h]
  refine MeasurableSet.iUnion fun x => ?_
  by_cases hx : x ∈ M.ball R
  · have h0 : {u : Sym2 M.V → ℝ | x ∉ M.ball R ∧
        Connects (atParameter (M.cutProbI41 β r) u) (0 : M.V) x} = ∅ := by
      ext u
      simp [hx]
    rw [h0]
    exact MeasurableSet.empty
  · have h1 : {u : Sym2 M.V → ℝ | x ∉ M.ball R ∧
        Connects (atParameter (M.cutProbI41 β r) u) (0 : M.V) x} =
        (atParameter (M.cutProbI41 β r)) ⁻¹'
          {ω : Config M.V | Connects ω (0 : M.V) x} := by
      ext u
      simp [hx]
    rw [h1]
    exact (measurableSet_connects (0 : M.V) x).preimage (measurable_atParameter _)

lemma markEscapeI49_antitone (M : SourceModelData) (β : ℝ≥0) {r R R' : ℝ} (h : R ≤ R') :
    markEscapeI49 M β r R' ⊆ markEscapeI49 M β r R := by
  intro u hu
  obtain ⟨x, hx, hconn⟩ := hu
  exact ⟨x, fun hmem => hx (PercLib.CriticalLRP.BallAverage.ball_mono M h hmem), hconn⟩

lemma clusterVol_eq_top_of_forall_mem_markEscapeI49 (M : SourceModelData) (β : ℝ≥0)
    {r : ℝ} {u : Sym2 M.V → ℝ} (h : ∀ n : ℕ, u ∈ markEscapeI49 M β r (n : ℝ)) :
    clusterVol (atParameter (M.cutProbI41 β r) u) (0 : M.V) = ⊤ := by
  have hinf : (cluster (atParameter (M.cutProbI41 β r) u) (0 : M.V)).Infinite := by
    intro hfin
    obtain ⟨N, hN⟩ := M.exists_ball_subset_of_finite hfin
    obtain ⟨x, hx, hconn⟩ := h N
    exact hx (hN (mem_cluster_iff.mpr hconn))
  have htop := (inInfiniteCluster_iff (atParameter (M.cutProbI41 β r) u) (0 : M.V)).mpr hinf
  simpa only [InInfiniteCluster] using htop

lemma measure_iInter_markEscapeI49_eq_zero (M : SourceModelData) (β : ℝ≥0) (r : ℝ)
    (hfin : M.cutMassAtBeta β r 0 ≠ ⊤) :
    markMeasure M.V (⋂ n : ℕ, markEscapeI49 M β r (n : ℝ)) = 0 := by
  have hmeas : Measurable fun u : Sym2 M.V → ℝ =>
      clusterVol (atParameter (M.cutProbI41 β r) u) (0 : M.V) :=
    (measurable_clusterVol (0 : M.V)).comp (measurable_atParameter _)
  have h1 : ∫⁻ u : Sym2 M.V → ℝ, clusterVol (atParameter (M.cutProbI41 β r) u) (0 : M.V)
      ∂(markMeasure M.V) ≠ ⊤ := by
    rwa [← cutMassAtBeta_eq_mark]
  have h2 : ∀ᵐ u ∂(markMeasure M.V),
      clusterVol (atParameter (M.cutProbI41 β r) u) (0 : M.V) ≠ ⊤ := by
    filter_upwards [ae_lt_top hmeas h1] with u hu
    exact ne_of_lt hu
  have h3 : ∀ᵐ u ∂(markMeasure M.V), u ∉ ⋂ n : ℕ, markEscapeI49 M β r (n : ℝ) := by
    filter_upwards [h2] with u hu hmem
    exact hu (clusterVol_eq_top_of_forall_mem_markEscapeI49 M β fun n => Set.mem_iInter.mp hmem n)
  exact measure_eq_zero_iff_ae_notMem.mpr h3

lemma measurableSet_markBoxChangeI49 (M : SourceModelData) (β : ℝ≥0) (r0 r R : ℝ) :
    MeasurableSet (markBoxChangeI49 M β r0 r R) := by
  have h : markBoxChangeI49 M β r0 r R = ⋃ e ∈ M.boxEdges R,
      {u : Sym2 M.V → ℝ | ((M.cutProbI41 β r0 e : unitInterval) : ℝ) ≤ u e ∧
        u e < ((M.cutProbI41 β r e : unitInterval) : ℝ)} := by
    ext u
    simp only [markBoxChangeI49, Set.mem_iUnion, exists_prop]
    exact exists_congr fun e => by simp
  rw [h]
  refine MeasurableSet.biUnion (M.boxEdges R).countable_toSet fun e _ => ?_
  exact (measurableSet_le measurable_const (measurable_pi_apply e)).inter
    (measurableSet_lt (measurable_pi_apply e) measurable_const)

lemma lt_cutProbAt_r0_of_notMem_markBoxChangeI49 (M : SourceModelData) (β : ℝ≥0)
    {r0 r R : ℝ} {u : Sym2 M.V → ℝ} (hu : u ∉ markBoxChangeI49 M β r0 r R)
    {e : Sym2 M.V} (he : e ∈ M.boxEdges R)
    (hlt : u e < ((M.cutProbI41 β r e : unitInterval) : ℝ)) :
    u e < ((M.cutProbI41 β r0 e : unitInterval) : ℝ) := by
  by_contra hcon
  exact hu ⟨e, he, not_lt.mp hcon, hlt⟩

lemma clusterVol_le_of_notMemI49 (M : SourceModelData) (β : ℝ≥0) {r0 r R : ℝ}
    {u : Sym2 M.V → ℝ} (hbox : u ∉ markBoxChangeI49 M β r0 r R)
    (hesc : u ∉ markEscapeI49 M β r R) :
    clusterVol (atParameter (M.cutProbI41 β r) u) (0 : M.V) ≤
      clusterVol (atParameter (M.cutProbI41 β r0) u) (0 : M.V) := by
  refine M.clusterVol_le_of_cluster_subset ?_
  refine M.cluster_subset_of_eq_on_box (R := R) ?_ ?_
  · intro e he hmem
    exact lt_cutProbAt_r0_of_notMem_markBoxChangeI49 M β hbox he hmem
  · intro y hy
    by_contra hcon
    exact hesc ⟨y, hcon, mem_cluster_iff.mpr hy⟩

lemma markBoxChangeI49_mono (M : SourceModelData) (β : ℝ≥0) {r0 r r' R : ℝ}
    (h : r ≤ r') : markBoxChangeI49 M β r0 r R ⊆ markBoxChangeI49 M β r0 r' R := by
  rintro u ⟨e, he, h1, h2⟩
  exact ⟨e, he, h1, lt_of_lt_of_le h2 (Subtype.coe_le_coe.mpr (cutProbAt_mono M β h e))⟩

lemma markEscapeI49_mono (M : SourceModelData) (β : ℝ≥0) {r r' R : ℝ}
    (h : r ≤ r') : markEscapeI49 M β r R ⊆ markEscapeI49 M β r' R := by
  rintro u ⟨x, hx, hconn⟩
  refine ⟨x, hx, connects_mono (fun e he => ?_) hconn⟩
  exact lt_of_lt_of_le he (Subtype.coe_le_coe.mpr (cutProbAt_mono M β h e))

lemma measure_boxNullI49 (M : SourceModelData) (β : ℝ≥0) (r0 R : ℝ) :
    markMeasure M.V (boxNullI49 M β r0 R) = 0 := by
  have h : boxNullI49 M β r0 R = ⋃ e : Sym2 M.V, ⋃ (_ : e ∈ M.boxEdges R),
      {u : Sym2 M.V → ℝ | u e = ((M.cutProbI41 β r0 e : unitInterval) : ℝ)} := by
    ext u
    simp only [boxNullI49, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨e, he, hc⟩
      exact ⟨e, he, hc⟩
    · rintro ⟨e, he, hc⟩
      exact ⟨e, he, hc⟩
  rw [h]
  refine measure_iUnion_null fun e => ?_
  by_cases he : e ∈ M.boxEdges R
  · simp only [he, Set.iUnion_true]
    exact M.markMeasure_coord_singleton e _
  · simp only [he, Set.iUnion_false]
    exact measure_empty

lemma iInter_markBoxChangeI49_subset (M : SourceModelData) (β : ℝ≥0)
    {r : ℕ → ℝ} {r0 R : ℝ} (hr0 : 0 < r0) (hlim : Tendsto r atTop (𝓝 r0)) :
    (⋂ n : ℕ, markBoxChangeI49 M β r0 (r n) R) ⊆ boxNullI49 M β r0 R := by
  classical
  intro u hu
  by_contra hcon
  have hwit : ∀ e ∈ M.boxEdges R, ∃ N : ℕ, ∀ n ≥ N,
      ¬(((M.cutProbI41 β r0 e : unitInterval) : ℝ) ≤ u e ∧
        u e < ((M.cutProbI41 β (r n) e : unitInterval) : ℝ)) := by
    intro e he
    by_cases hlt : u e < ((M.cutProbI41 β r0 e : unitInterval) : ℝ)
    · refine ⟨0, fun n _ h => ?_⟩
      exact absurd h.1 (not_le.mpr hlt)
    · have hne : u e ≠ ((M.cutProbI41 β r0 e : unitInterval) : ℝ) :=
        fun h => hcon ⟨e, he, h⟩
      have hgt : ((M.cutProbI41 β r0 e : unitInterval) : ℝ) < u e :=
        lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne)
      have htend : Tendsto (fun n => ((M.cutProbI41 β (r n) e : unitInterval) : ℝ)) atTop
          (𝓝 ((M.cutProbI41 β r0 e : unitInterval) : ℝ)) :=
        (continuousAt_cutProbAt M β r0 hr0 e).tendsto.comp hlim
      have hev : ∀ᶠ n in atTop, ((M.cutProbI41 β (r n) e : unitInterval) : ℝ) < u e :=
        (tendsto_order.1 htend).2 _ hgt
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      exact ⟨N, fun n hn h => absurd h.2 (not_lt.mpr (le_of_lt (hN n hn)))⟩
  set N : ℕ := (M.boxEdges R).attach.sup
    (fun e => Classical.choose (hwit e.1 e.2)) with hN
  have hNspec : ∀ e ∈ M.boxEdges R,
      ¬(((M.cutProbI41 β r0 e : unitInterval) : ℝ) ≤ u e ∧
        u e < ((M.cutProbI41 β (r N) e : unitInterval) : ℝ)) := by
    intro e he
    have h1 : Classical.choose (hwit e he) ≤ N := by
      rw [hN]
      exact Finset.le_sup (f := fun e : {x // x ∈ M.boxEdges R} =>
        Classical.choose (hwit e.1 e.2)) (Finset.mem_attach _ ⟨e, he⟩)
    exact Classical.choose_spec (hwit e he) N h1
  obtain ⟨e, he, h1, h2⟩ := Set.mem_iInter.mp hu N
  exact hNspec e he ⟨h1, h2⟩

end PercLib.CriticalLRP.I49AllSubcritical

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I49AllSubcritical

open Orchestration

attribute [local instance] Classical.propDecidable

lemma clusterVol_le_add_indicatorsI49 (M : SourceModelData) (β : ℝ≥0)
    {r0 r r1 R : ℝ} (h11 : r ≤ r1) (u : Sym2 M.V → ℝ) :
    clusterVol (atParameter (M.cutProbI41 β r) u) (0 : M.V) ≤
      clusterVol (atParameter (M.cutProbI41 β r0) u) (0 : M.V) +
      (markBoxChangeI49 M β r0 r R).indicator
        (fun u => clusterVol (atParameter (M.cutProbI41 β r1) u) (0 : M.V)) u +
      (markEscapeI49 M β r1 R).indicator
        (fun u => clusterVol (atParameter (M.cutProbI41 β r1) u) (0 : M.V)) u := by
  have h1 : clusterVol (atParameter (M.cutProbI41 β r) u) (0 : M.V) ≤
      clusterVol (atParameter (M.cutProbI41 β r1) u) (0 : M.V) :=
    clusterVol_atParameter_monoAt M β h11 u 0
  by_cases hbox : u ∈ markBoxChangeI49 M β r0 r R
  · rw [Set.indicator_of_mem hbox]
    have h2 : clusterVol (atParameter (M.cutProbI41 β r1) u) (0 : M.V) ≤
        clusterVol (atParameter (M.cutProbI41 β r0) u) (0 : M.V) +
          clusterVol (atParameter (M.cutProbI41 β r1) u) (0 : M.V) := le_add_self
    have h3 : clusterVol (atParameter (M.cutProbI41 β r0) u) (0 : M.V) +
        clusterVol (atParameter (M.cutProbI41 β r1) u) (0 : M.V) ≤
        clusterVol (atParameter (M.cutProbI41 β r0) u) (0 : M.V) +
        clusterVol (atParameter (M.cutProbI41 β r1) u) (0 : M.V) +
          (markEscapeI49 M β r1 R).indicator
            (fun u => clusterVol (atParameter (M.cutProbI41 β r1) u) (0 : M.V)) u := le_self_add
    exact h1.trans (h2.trans h3)
  · rw [Set.indicator_of_notMem hbox]
    simp only [add_zero]
    by_cases hesc : u ∈ markEscapeI49 M β r1 R
    · rw [Set.indicator_of_mem hesc]
      have h2 : clusterVol (atParameter (M.cutProbI41 β r1) u) (0 : M.V) ≤
          clusterVol (atParameter (M.cutProbI41 β r0) u) (0 : M.V) +
            clusterVol (atParameter (M.cutProbI41 β r1) u) (0 : M.V) := le_add_self
      exact h1.trans h2
    · rw [Set.indicator_of_notMem hesc]
      have hesc' : u ∉ markEscapeI49 M β r R :=
        fun h => hesc (markEscapeI49_mono M β h11 h)
      simpa using clusterVol_le_of_notMemI49 M β hbox hesc'

lemma cutMassAtBeta_le_addI49 (M : SourceModelData) (β : ℝ≥0)
    {r0 r r1 R : ℝ} (h11 : r ≤ r1) :
    M.cutMassAtBeta β r 0 ≤ M.cutMassAtBeta β r0 0 +
      (∫⁻ u in markBoxChangeI49 M β r0 r R,
        clusterVol (atParameter (M.cutProbI41 β r1) u) (0 : M.V) ∂(markMeasure M.V)) +
      (∫⁻ u in markEscapeI49 M β r1 R,
        clusterVol (atParameter (M.cutProbI41 β r1) u) (0 : M.V) ∂(markMeasure M.V)) := by
  have hmono : (∫⁻ u, clusterVol (atParameter (M.cutProbI41 β r) u) (0 : M.V)
      ∂(markMeasure M.V)) ≤
      ∫⁻ u, (clusterVol (atParameter (M.cutProbI41 β r0) u) (0 : M.V) +
        (markBoxChangeI49 M β r0 r R).indicator
          (fun u => clusterVol (atParameter (M.cutProbI41 β r1) u) (0 : M.V)) u +
        (markEscapeI49 M β r1 R).indicator
          (fun u => clusterVol (atParameter (M.cutProbI41 β r1) u) (0 : M.V)) u)
        ∂(markMeasure M.V) :=
    lintegral_mono fun u => clusterVol_le_add_indicatorsI49 M β h11 u
  have hm0 : Measurable fun u : Sym2 M.V → ℝ =>
      clusterVol (atParameter (M.cutProbI41 β r0) u) (0 : M.V) :=
    (measurable_clusterVol (0 : M.V)).comp (measurable_atParameter _)
  have hm : Measurable fun u : Sym2 M.V → ℝ =>
      clusterVol (atParameter (M.cutProbI41 β r0) u) (0 : M.V) +
        (markBoxChangeI49 M β r0 r R).indicator
          (fun u => clusterVol (atParameter (M.cutProbI41 β r1) u) (0 : M.V)) u :=
    (hm0.add
      (((measurable_clusterVol (0 : M.V)).comp (measurable_atParameter _)).indicator
        (measurableSet_markBoxChangeI49 M β r0 r R)))
  rw [lintegral_add_left hm,
    lintegral_add_left hm0,
    lintegral_indicator (measurableSet_markBoxChangeI49 M β r0 r R),
    lintegral_indicator (measurableSet_markEscapeI49 M β r1 R)] at hmono
  rw [cutMassAtBeta_eq_mark M β r, cutMassAtBeta_eq_mark M β r0]
  exact hmono

lemma tendsto_zero_of_le_seq_I49 {g : ℝ → ℝ} {r : ℕ → ℝ} {r0 : ℝ}
    (hmono : ∀ x y, r0 < x → x ≤ y → g x ≤ g y) (hnn : ∀ x, 0 ≤ g x)
    (hr : ∀ n, r0 < r n) (hseq : Tendsto (fun n => g (r n)) atTop (𝓝 0)) :
    Tendsto g (𝓝[>] r0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hseq) ε hε
  have hN' : g (r N) < ε := by
    have h := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hnn (r N))] at h
  refine ⟨r N - r0, by linarith [hr N], ?_⟩
  intro x hx hdist
  rw [Real.dist_eq] at hdist
  have hxN : x ≤ r N := by
    rw [abs_lt] at hdist
    linarith [hdist.2]
  have hle : g x ≤ g (r N) := hmono x (r N) hx hxN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn x)]
  exact lt_of_le_of_lt hle hN'

lemma tendsto_boxIntegralAt (M : SourceModelData) (β : ℝ≥0) (r0 : ℝ) (hr0 : 0 < r0)
    {r1 : ℝ} (hfin : M.cutMassAtBeta β r1 0 ≠ ⊤) (R : ℝ) :
    Tendsto (fun r => (∫⁻ u in markBoxChangeI49 M β r0 r R,
      clusterVol (atParameter (M.cutProbI41 β r1) u) (0 : M.V)
      ∂(markMeasure M.V)).toReal) (𝓝[>] r0) (𝓝 0) := by
  set rseq : ℕ → ℝ := fun n => r0 + r0 / ((n : ℝ) + 2) with hrseq
  have hden : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 2 := fun n => by positivity
  have hrpos : ∀ n : ℕ, r0 < rseq n := by
    intro n
    have h1 : (0 : ℝ) < (n : ℝ) + 2 := hden n
    have h2 : 0 < r0 / ((n : ℝ) + 2) := div_pos hr0 h1
    simp only [hrseq]
    linarith
  have hseq : Tendsto rseq atTop (𝓝 r0) := by
    have h0 : Tendsto (fun n : ℕ => r0 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa using tendsto_const_nhds.div_atTop h1
    simp only [hrseq]
    simpa using tendsto_const_nhds.add h0
  have hanti : Antitone fun n : ℕ => markBoxChangeI49 M β r0 (rseq n) R := by
    intro n m hnm
    apply markBoxChangeI49_mono
    have hd1 : (0 : ℝ) < (n : ℝ) + 2 := hden n
    have hcast : ((n : ℝ) + 2) ≤ ((m : ℝ) + 2) := by
      have h : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
      linarith
    simp only [hrseq]
    have hle : r0 / ((m : ℝ) + 2) ≤ r0 / ((n : ℝ) + 2) :=
      div_le_div_of_nonneg_left hr0.le hd1 hcast
    linarith
  have hnull : markMeasure M.V (⋂ n : ℕ, markBoxChangeI49 M β r0 (rseq n) R) = 0 := by
    exact measure_mono_null (iInter_markBoxChangeI49_subset M β hr0 hseq)
      (measure_boxNullI49 M β r0 R)
  have hInt : (∫⁻ a, clusterVol (atParameter (M.cutProbI41 β r1) a) (0 : M.V)
      ∂(markMeasure M.V)) = M.cutMassAtBeta β r1 0 := by
    rw [cutMassAtBeta_eq_mark]
  have hconv : Tendsto (fun n : ℕ => (∫⁻ u in markBoxChangeI49 M β r0 (rseq n) R,
      clusterVol (atParameter (M.cutProbI41 β r1) u) (0 : M.V)
      ∂(markMeasure M.V)).toReal) atTop (𝓝 0) :=
    PercLib.CriticalLRP.tendsto_setLIntegral_toReal_of_antitone
      (μ := markMeasure M.V) (f := fun u => clusterVol (atParameter (M.cutProbI41 β r1) u) 0)
      ((measurable_clusterVol (0 : M.V)).comp (measurable_atParameter _))
      (by rw [hInt]; exact hfin)
      (fun n => measurableSet_markBoxChangeI49 M β r0 (rseq n) R) hanti hnull
  refine tendsto_zero_of_le_seq_I49 (r := rseq) ?_ ?_ hrpos hconv
  · intro x y hx hxy
    have hsub : markBoxChangeI49 M β r0 x R ⊆ markBoxChangeI49 M β r0 y R :=
      markBoxChangeI49_mono M β hxy
    have hfin' : (∫⁻ u in markBoxChangeI49 M β r0 y R,
        clusterVol (atParameter (M.cutProbI41 β r1) u) (0 : M.V)
        ∂(markMeasure M.V)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (lintegral_mono_set (Set.subset_univ _))
      simpa using hInt.symm ▸ hfin
    have hle : (∫⁻ u in markBoxChangeI49 M β r0 x R,
        clusterVol (atParameter (M.cutProbI41 β r1) u) (0 : M.V) ∂(markMeasure M.V)) ≤
        ∫⁻ u in markBoxChangeI49 M β r0 y R,
          clusterVol (atParameter (M.cutProbI41 β r1) u) (0 : M.V) ∂(markMeasure M.V) :=
      lintegral_mono_set hsub
    exact ENNReal.toReal_mono hfin' hle
  · intro x
    exact ENNReal.toReal_nonneg

lemma tendsto_cutMassRealAt_nhdsGT (M : SourceModelData) (β : ℝ≥0) (r0 : ℝ) (hr0 : 0 < r0)
    {r1 : ℝ} (hr1 : r0 < r1) (hfin : M.cutMassAtBeta β r1 0 ≠ ⊤) :
    Tendsto (cutMassRealAt M β) (𝓝[>] r0) (𝓝 (cutMassRealAt M β r0)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hInt : (∫⁻ a, clusterVol (atParameter (M.cutProbI41 β r1) a) (0 : M.V)
      ∂(markMeasure M.V)) = M.cutMassAtBeta β r1 0 := by
    rw [cutMassAtBeta_eq_mark]
  have hesc_tend : Tendsto (fun n : ℕ => (∫⁻ u in markEscapeI49 M β r1 (n : ℝ),
      clusterVol (atParameter (M.cutProbI41 β r1) u) (0 : M.V)
      ∂(markMeasure M.V)).toReal) atTop (𝓝 0) :=
    PercLib.CriticalLRP.tendsto_setLIntegral_toReal_of_antitone
      (μ := markMeasure M.V) (f := fun u => clusterVol (atParameter (M.cutProbI41 β r1) u) 0)
      ((measurable_clusterVol (0 : M.V)).comp (measurable_atParameter _))
      (by rw [hInt]; exact hfin)
      (fun n => measurableSet_markEscapeI49 M β r1 (n : ℝ))
      (fun n m hnm => markEscapeI49_antitone M β (by exact_mod_cast hnm))
      (measure_iInter_markEscapeI49_eq_zero M β r1 hfin)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hesc_tend) (ε / 2) (by linarith)
  have hN' : (∫⁻ u in markEscapeI49 M β r1 (N : ℝ),
      clusterVol (atParameter (M.cutProbI41 β r1) u) (0 : M.V)
      ∂(markMeasure M.V)).toReal < ε / 2 := by
    have h := hN N le_rfl
    simpa [Real.dist_eq, abs_of_nonneg ENNReal.toReal_nonneg] using h
  have hbox := tendsto_boxIntegralAt M β r0 hr0 hfin (N : ℝ)
  obtain ⟨δ, hδ, hspec⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hbox) (ε / 2) (by linarith)
  refine ⟨min δ (r1 - r0), lt_min hδ (by linarith), ?_⟩
  intro r hr hdist
  rw [Real.dist_eq] at hdist
  have hr1' : r ≤ r1 := by
    rw [abs_lt] at hdist
    linarith [hdist.2, min_le_right δ (r1 - r0)]
  have hrpos : 0 < r := hr0.trans hr
  have hboxsmall : (∫⁻ u in markBoxChangeI49 M β r0 r (N : ℝ),
      clusterVol (atParameter (M.cutProbI41 β r1) u) (0 : M.V)
      ∂(markMeasure M.V)).toReal < ε / 2 := by
    have h2 : dist (∫⁻ u in markBoxChangeI49 M β r0 r (N : ℝ),
        clusterVol (atParameter (M.cutProbI41 β r1) u) (0 : M.V)
        ∂(markMeasure M.V)).toReal 0 < ε / 2 := by
      refine hspec hr ?_
      rw [Real.dist_eq]
      exact lt_of_lt_of_le hdist (min_le_left δ (r1 - r0))
    simpa [Real.dist_eq, abs_of_nonneg ENNReal.toReal_nonneg] using h2
  have hfr : M.cutMassAtBeta β r 0 ≠ ⊤ := ne_top_of_le_ne_top hfin
    (M.cutMassAtBeta_mono_radius β hr1')
  have hfr0 : M.cutMassAtBeta β r0 0 ≠ ⊤ := ne_top_of_le_ne_top hfin
    (M.cutMassAtBeta_mono_radius β hr1.le)
  have hUniv : (∫⁻ u in (Set.univ : Set (Sym2 M.V → ℝ)),
      clusterVol (atParameter (M.cutProbI41 β r1) u) (0 : M.V)
      ∂(markMeasure M.V)) ≠ ⊤ := by
    rw [Measure.restrict_univ, hInt]
    exact hfin
  have hboxfin : (∫⁻ u in markBoxChangeI49 M β r0 r (N : ℝ),
      clusterVol (atParameter (M.cutProbI41 β r1) u) (0 : M.V)
      ∂(markMeasure M.V)) ≠ ⊤ :=
    ne_top_of_le_ne_top hUniv (lintegral_mono_set (Set.subset_univ _))
  have hescfin : (∫⁻ u in markEscapeI49 M β r1 (N : ℝ),
      clusterVol (atParameter (M.cutProbI41 β r1) u) (0 : M.V)
      ∂(markMeasure M.V)) ≠ ⊤ :=
    ne_top_of_le_ne_top hUniv (lintegral_mono_set (Set.subset_univ _))
  have hincr := cutMassAtBeta_le_addI49 M β (r0 := r0) (r := r) (r1 := r1)
    (R := (N : ℝ)) hr1'
  have hsum : M.cutMassAtBeta β r0 0 +
      (∫⁻ u in markBoxChangeI49 M β r0 r (N : ℝ),
        clusterVol (atParameter (M.cutProbI41 β r1) u) (0 : M.V) ∂(markMeasure M.V)) +
      (∫⁻ u in markEscapeI49 M β r1 (N : ℝ),
        clusterVol (atParameter (M.cutProbI41 β r1) u) (0 : M.V) ∂(markMeasure M.V)) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfr0, hboxfin⟩, hescfin⟩
  have hreal : cutMassRealAt M β r ≤ cutMassRealAt M β r0 +
      (∫⁻ u in markBoxChangeI49 M β r0 r (N : ℝ),
        clusterVol (atParameter (M.cutProbI41 β r1) u) (0 : M.V) ∂(markMeasure M.V)).toReal +
      (∫⁻ u in markEscapeI49 M β r1 (N : ℝ),
        clusterVol (atParameter (M.cutProbI41 β r1) u) (0 : M.V) ∂(markMeasure M.V)).toReal := by
    have h := ENNReal.toReal_mono hsum hincr
    rwa [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfr0, hboxfin⟩) hescfin,
      ENNReal.toReal_add hfr0 hboxfin] at h
  have hmono : cutMassRealAt M β r0 ≤ cutMassRealAt M β r :=
    ENNReal.toReal_mono hfr (M.cutMassAtBeta_mono_radius β hr.le)
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

lemma continuousAt_cutMassRealAt (M : SourceModelData) (β : ℝ≥0) (r0 : ℝ) (hr0 : 0 < r0)
    {r1 : ℝ} (hr1 : r0 < r1) (hfin : M.cutMassAtBeta β r1 0 ≠ ⊤) :
    ContinuousAt (cutMassRealAt M β) r0 := by
  have hfin0 : M.cutMassAtBeta β r0 0 ≠ ⊤ := ne_top_of_le_ne_top hfin
    (M.cutMassAtBeta_mono_radius β hr1.le)
  have hleft := tendsto_cutMassRealAt_nhdsLT M β r0 hr0 hfin0
  have hright := tendsto_cutMassRealAt_nhdsGT M β r0 hr0 hr1 hfin
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ1, hδ1, hspec1⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hleft) ε hε
  obtain ⟨δ2, hδ2, hspec2⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hright) ε hε
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun x hx => ?_⟩
  rw [Real.dist_eq] at hx ⊢
  rcases lt_trichotomy x r0 with h | h | h
  · refine hspec1 (show x ∈ Set.Iio r0 from h) ?_
    rw [Real.dist_eq]
    exact lt_of_lt_of_le hx (min_le_left _ _)
  · subst h
    simpa using hε
  · refine hspec2 (show x ∈ Set.Ioi r0 from h) ?_
    rw [Real.dist_eq]
    exact lt_of_lt_of_le hx (min_le_right _ _)

lemma continuousOn_cutMassRealAt (M : SourceModelData) (β : ℝ≥0) {a b b' : ℝ}
    (ha : 0 < a) (hbb' : b < b') (hfin : M.cutMassAtBeta β b' 0 ≠ ⊤) :
    ContinuousOn (cutMassRealAt M β) (Set.Icc a b) := by
  intro x hx
  exact (continuousAt_cutMassRealAt M β x (ha.trans_le hx.1)
    (hx.2.trans_lt hbb') hfin).continuousWithinAt

end PercLib.CriticalLRP.I49AllSubcritical

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I49AllSubcritical

open Orchestration

attribute [local instance] Classical.propDecidable

lemma integrableOn_abs_deriv_K_Ioi (M : SourceModelData) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ => |deriv M.K s|) (Set.Ioi a) := by
  rw [IntegrableOn]
  by_contra hnot
  have hzero : (∫ s in Set.Ioi a, |deriv M.K s|) = 0 := integral_undef hnot
  have hpos : 0 < M.K a := M.K_pos ha
  rw [M.K_eq_integral a ha, hzero] at hpos
  exact lt_irrefl 0 hpos

lemma intervalIntegrable_abs_deriv_K (M : SourceModelData) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable (fun s => |deriv M.K s|) volume a b := by
  rw [intervalIntegrable_iff, Set.uIoc_of_le hab]
  exact (integrableOn_abs_deriv_K_Ioi M ha).mono_set (fun x hx => hx.1)

section
attribute [local instance 2000] Classical.decEq

lemma sMomentWeightAt_le_of_absDeriv (M : SourceModelData) (β : ℝ≥0)
    {a b : ℝ} {r : ℝ} (hr : r ∈ Set.Icc a b) (ha : 0 < a)
    (hvol : M.cutMomentAt β 1 b ≠ ⊤) (y : M.V) :
    sMomentWeight 0 {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r ≤
      2 * ((β : ℝ) * |deriv M.K r| * ((M.ball b).ncard : ℝ)) *
        (M.cutMomentAt β 1 b).toReal := by
  let D : ℝ := (β : ℝ) * |deriv M.K r| * ((M.ball b).ncard : ℝ)
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg β.coe_nonneg (abs_nonneg _)) (Nat.cast_nonneg _)
  have hdeg : ∀ x : M.V, ∀ u : Finset (Sym2 M.V),
      ∑ e ∈ u, |cutEdgeDerivAt M β r e| * (if x ∈ e then (1 : ℝ) else 0) ≤ D := by
    intro x u
    have hbase := weight_incidentAt_le M β (ha.trans_le hr.1) x u
    have hk : -(deriv M.K r) ≤ |deriv M.K r| := neg_le_abs _
    have hcard : ((M.ball r).ncard : ℝ) ≤ ((M.ball b).ncard : ℝ) := by
      have hle : (M.ball r).ncard ≤ (M.ball b).ncard :=
        Set.ncard_le_ncard (fun y hy => hy.trans hr.2) (M.finite_ball b)
      exact_mod_cast hle
    dsimp [D]
    calc _ ≤ ((β : ℝ) * (-(deriv M.K r))) * ((M.ball r).ncard : ℝ) := hbase
      _ ≤ ((β : ℝ) * |deriv M.K r|) * ((M.ball b).ncard : ℝ) := by
        have hβ : 0 ≤ (β : ℝ) := β.coe_nonneg
        have hb : 0 ≤ ((M.ball b).ncard : ℝ) := Nat.cast_nonneg _
        have hleft : (β : ℝ) * (-(deriv M.K r)) ≤ (β : ℝ) * |deriv M.K r| :=
          mul_le_mul_of_nonneg_left hk hβ
        have hmul : 0 ≤ (β : ℝ) * |deriv M.K r| := mul_nonneg hβ (abs_nonneg _)
        have hleft0 : 0 ≤ (β : ℝ) * (-(deriv M.K r)) :=
          mul_nonneg hβ (M.neg_deriv_K_nonneg (ha.trans_le hr.1))
        exact mul_le_mul hleft hcard (Nat.cast_nonneg _) hmul
  have hvolr : M.cutMomentAt β 1 r ≠ ⊤ := cutMomentAt_ne_top_of_le M β hr.2 1 hvol
  have hvol' : ∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.cutLawAt β r) ≠ ⊤ := by
    simpa only [M.cutMomentAt_eq_lintegral_cutLawAt, pow_one] using hvolr
  have h := sMomentWeight_le_of_sharpness (o := (0 : M.V)) ({y} : Finset M.V)
    (fun _ => (1 : ℝ)) (M.cutLawAt β r) (c := cutEdgeDerivAt M β r) hD hdeg hvol'
  have hmono : (M.cutMomentAt β 1 r).toReal ≤ (M.cutMomentAt β 1 b).toReal :=
    ENNReal.toReal_mono hvol (M.cutMomentAt_monotone β 1 hr.2)
  calc (sMomentWeight 0 {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r) =
      ∑' e : Sym2 M.V, |cutEdgeDerivAt M β r e| *
        (2 * max (∑ x ∈ ({y} : Finset M.V), |(1 : ℝ)|) 0 *
          (M.cutLawAt β r).real {ω : Config M.V | e ∈ touchSet ω (0 : M.V)}) := rfl
    _ ≤ 2 * (∑ x ∈ ({y} : Finset M.V), |(1 : ℝ)|) * D *
        (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.cutLawAt β r)).toReal := h
    _ = 2 * D * (M.cutMomentAt β 1 r).toReal := by simp [D, M.cutMomentAt_eq_lintegral_cutLawAt]
    _ ≤ 2 * D * (M.cutMomentAt β 1 b).toReal := by
      have h2D : 0 ≤ 2 * D := mul_nonneg (by norm_num) hD
      exact mul_le_mul_of_nonneg_left hmono h2D
    _ = 2 * ((β : ℝ) * |deriv M.K r| * ((M.ball b).ncard : ℝ)) *
        (M.cutMomentAt β 1 b).toReal := rfl

end

lemma intervalIntegrable_sMomentWeightAt_of_absDeriv (M : SourceModelData) (β : ℝ≥0)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hKint : IntervalIntegrable (fun s => |deriv M.K s|) volume a b)
    (hvol : M.cutMomentAt β 1 b ≠ ⊤) (y : M.V) :
    IntervalIntegrable (fun r => sMomentWeight 0 {y} (fun _ => (1 : ℝ))
      (M.cutProbI41 β) (cutEdgeDerivAt M β) r) volume a b := by
  let D : ℝ := 2 * ((β : ℝ) * ((M.ball b).ncard : ℝ)) * (M.cutMomentAt β 1 b).toReal
  have hDint : IntervalIntegrable (fun r => D * |deriv M.K r|) volume a b := by
    exact hKint.const_mul D
  refine hDint.mono_fun' (measurable_sMomentWeightAt M β y).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
  rw [Set.uIoc_of_le hab] at hr
  have hw := sMomentWeightAt_le_of_absDeriv M β (Set.Ioc_subset_Icc_self hr) ha hvol y
  rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun e => by positivity)]
  dsimp [D]
  convert hw using 1
  ring

lemma intervalIntegrable_sMomentInfFluxAt_of_absDeriv (M : SourceModelData) (β : ℝ≥0)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hKint : IntervalIntegrable (fun s => |deriv M.K s|) volume a b)
    (hvol : M.cutMomentAt β 1 b ≠ ⊤) (y : M.V) :
    IntervalIntegrable (fun r => sMomentInfFlux 0 {y} (fun _ => (1 : ℝ))
      (M.cutProbI41 β) (cutEdgeDerivAt M β) r) volume a b := by
  let D : ℝ := 2 * ((β : ℝ) * ((M.ball b).ncard : ℝ)) * (M.cutMomentAt β 1 b).toReal
  have hDint : IntervalIntegrable (fun r => D * |deriv M.K r|) volume a b := hKint.const_mul D
  refine hDint.mono_fun' (measurable_sMomentInfFluxAt M β y).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
  rw [Set.uIoc_of_le hab] at hr
  rw [Real.norm_eq_abs]
  have hrIcc : r ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hr
  have hdom : Summable fun e : Sym2 M.V => |cutEdgeDerivAt M β r e| *
      (2 * max (∑ x ∈ ({y} : Finset M.V), |(1 : ℝ)|) 0 *
        (M.cutLawAt β r).real {ω : Config M.V | e ∈ touchSet ω (0 : M.V)}) := by
    simpa only [Finset.sum_singleton, abs_one, max_eq_left zero_le_one, mul_one] using
      summable_hdomAt_of_cutMoment M β (ha.trans_le hrIcc.1)
        (cutMomentAt_ne_top_of_le M β hrIcc.2 1 hvol)
  have hle := (abs_sMomentInfFluxAt_le M β ({y} : Finset M.V) (fun _ => (1 : ℝ)) hdom).trans
    (sMomentWeightAt_le_of_absDeriv M β hrIcc ha hvol y)
  dsimp [D]
  convert hle using 1
  ring

lemma intervalIntegral_rhsScalarAt_eq_sub_of_offCornerWindow_of_absDeriv
    (M : SourceModelData) (β : ℝ≥0) {a b : ℝ} (hwin : M.IsOffCornerWindow a b)
    (hKint : IntervalIntegrable (fun s => |deriv M.K s|) volume a b)
    (h2b : M.cutMomentAt β 2 b ≠ ⊤) :
    ∀ x ∈ Set.Icc a b, ∫ t in a..x, rhsScalarAt M β t =
      cutMassRealAt M β x - cutMassRealAt M β a := by
  obtain ⟨ha, hab, hoff⟩ := hwin
  have h1b : M.cutMomentAt β 1 b ≠ ⊤ := cutMomentAt_one_ne_top_of_two M β h2b
  have hoff' : ∀ r ∈ Set.uIcc a b, r ∉ M.cornerRadii := by
    intro r hr
    rw [Set.uIcc_of_le hab] at hr
    exact hoff r hr
  have hKd : ∀ r ∈ Set.uIcc a b, DifferentiableAt ℝ M.K r := by
    intro r hr
    rw [Set.uIcc_of_le hab] at hr
    exact M.K_diff.differentiableAt (isOpen_Ioi.mem_nhds (ha.trans_le hr.1))
  have hdom : ∀ r ∈ Set.uIcc a b, Summable fun e : Sym2 M.V =>
      |cutEdgeDerivAt M β r e| * (2 * (M.cutLawAt β r).real
        {ω : Config M.V | e ∈ touchSet ω (0 : M.V)}) := by
    intro r hr
    rw [Set.uIcc_of_le hab] at hr
    exact summable_hdomAt_of_cutMoment M β (ha.trans_le hr.1)
      (cutMomentAt_ne_top_of_le M β hr.2 1 h1b)
  have hboundint : ∀ y : M.V, IntervalIntegrable
      (sMomentWeight 0 {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β))
        volume a b := fun y => intervalIntegrable_sMomentWeightAt_of_absDeriv M β ha hab hKint h1b y
  have hfin : ∀ r ∈ Set.uIcc a b, M.cutMassAtBeta β r 0 ≠ ⊤ := by
    intro r hr
    rw [Set.uIcc_of_le hab] at hr
    rw [cutMassAtBeta_eq_cutMomentAt]
    exact cutMomentAt_ne_top_of_le M β hr.2 1 h1b
  have hfluxint : ∀ y : M.V, IntervalIntegrable (fun r =>
      sMomentInfFlux 0 {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r)
      volume a b := fun y => intervalIntegrable_sMomentInfFluxAt_of_absDeriv M β ha hab hKint h1b y
  have hfluxnn : ∀ y : M.V, ∀ r ∈ Set.Ioc a b, 0 ≤
      sMomentInfFlux 0 {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r :=
    fun y r hr => nonneg_sMomentInfFluxAt M β (ha.trans hr.1) y
  have hsummable : ∀ r ∈ Set.Ioc a b, Summable fun y : M.V =>
      sMomentInfFlux 0 {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) r := by
    intro r hr
    have hoffr : r ∉ M.attainedRadii := by
      rw [M.attainedRadii_eq_cornerRadii]
      exact hoff r (Set.Ioc_subset_Icc_self hr)
    exact summable_sMomentInfFluxAt_of_cutMomentAt_two M β (ha.trans hr.1) hoffr
      (cutMomentAt_ne_top_of_le M β hr.2 2 h2b)
  intro x hx
  have hax : a ≤ x := hx.1
  have hxb : x ≤ b := hx.2
  have hI : Set.uIcc a x ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le hax, Set.uIcc_of_le hab]
    exact Set.Icc_subset_Icc le_rfl hxb
  have hKint' : IntervalIntegrable (fun s => |deriv M.K s|) volume a x := hKint.mono_set hI
  have hmain := intervalIntegral_tsum_sMomentInfFluxAt_eq_sub_of_kdiff M β
    M.vertexExhaustion M.monotone_vertexExhaustion M.exists_mem_vertexExhaustion
    M.edgeExhaustion M.monotone_edgeExhaustion M.exists_mem_edgeExhaustion
    (I := Set.uIcc a x) hax Set.Subset.rfl ha
    (fun r hr => hoff' r (hI hr)) (fun r hr => hKd r (hI hr))
    (fun r hr => hdom r (hI hr))
    (fun y => (hboundint y).mono_set hI)
    (fun y k => (measurable_windowFluxOf_singletonAt M β y M.edgeExhaustion k).aestronglyMeasurable)
    (fun r hr => hfin r (hI hr)) (fun y => (hfluxint y).mono_set hI)
    (fun y r hr => hfluxnn y r (Set.Ioc_subset_Ioc le_rfl hxb hr))
    (fun r hr => hsummable r (Set.Ioc_subset_Ioc le_rfl hxb hr))
  have hcongr : ∀ t ∈ Set.uIcc a x, (∑' y : M.V,
      sMomentInfFlux 0 {y} (fun _ => (1 : ℝ)) (M.cutProbI41 β) (cutEdgeDerivAt M β) t) =
      rhsScalarAt M β t := by
    intro t ht
    have htI : t ∈ Set.uIcc a b := hI ht
    have htIcc : t ∈ Set.Icc a b := by rwa [Set.uIcc_of_le hab] at htI
    have htatt : t ∉ M.attainedRadii := by
      rw [M.attainedRadii_eq_cornerRadii]
      exact hoff' t htI
    exact tsum_sMomentInfFluxAt_eq_rhsScalarAt M β (ha.trans_le htIcc.1) htatt
      (cutMomentAt_ne_top_of_le M β htIcc.2 2 h2b)
  rw [intervalIntegral.integral_congr hcongr] at hmain
  exact hmain

lemma intervalIntegrable_rhsScalarAt_of_absDeriv (M : SourceModelData) (β : ℝ≥0)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hKint : IntervalIntegrable (fun s => |deriv M.K s|) volume a b)
    (h2 : ∀ r : ℝ, 0 < r → M.cutMomentAt β 2 r ≠ ⊤) :
    IntervalIntegrable (rhsScalarAt M β) volume a b := by
  have h2b := h2 b (ha.trans_le hab)
  let D : ℝ := (β : ℝ) * (((M.ball b).ncard : ℝ) * (M.cutMomentAt β 2 b).toReal ^ 2)
  have hDint : IntervalIntegrable (fun r => D * |deriv M.K r|) volume a b := hKint.const_mul D
  refine hDint.mono_fun' (measurable_rhsScalarAt_of_moments M β h2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
  rw [Set.uIoc_of_le hab] at hr
  have hrIcc : r ∈ Set.Icc a b := ⟨hr.1.le, hr.2⟩
  have hex := exclScalarAt_le_of_le M β hrIcc.2 h2b
  have hexnn : 0 ≤ exclScalarAt M β r := ENNReal.toReal_nonneg
  have hβ : (0 : ℝ) ≤ (β : ℝ) := β.coe_nonneg
  have hcoeff : |(β : ℝ) * (-(deriv M.K r))| ≤ (β : ℝ) * |deriv M.K r| := by
    rw [abs_mul, abs_neg, abs_of_nonneg hβ]
  calc |rhsScalarAt M β r| = |(β : ℝ) * (-(deriv M.K r))| * exclScalarAt M β r := by
        rw [rhsScalarAt, abs_mul, abs_of_nonneg hexnn]
    _ ≤ ((β : ℝ) * |deriv M.K r|) *
        (((M.ball b).ncard : ℝ) * (M.cutMomentAt β 2 b).toReal ^ 2) :=
      mul_le_mul hcoeff hex hexnn (by positivity)
    _ = D * |deriv M.K r| := by dsimp [D]; ring

end PercLib.CriticalLRP.I49AllSubcritical

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I49AllSubcritical

open Orchestration

attribute [local instance] Classical.propDecidable

lemma finite_cornerRadii_inter_Icc_i49 (M : SourceModelData) (a b : ℝ) :
    (M.cornerRadii ∩ Set.Icc a b).Finite := by
  have hsub : M.cornerRadii ∩ Set.Icc a b ⊆
      (M.cornerRadii ∩ Set.Ioo a b) ∪ ({a, b} : Set ℝ) := by
    rintro x ⟨hxc, hxI⟩
    rcases lt_or_eq_of_le hxI.1 with h | h
    · rcases lt_or_eq_of_le hxI.2 with h' | h'
      · exact Or.inl ⟨hxc, h, h'⟩
      · exact Or.inr (by simp [h'])
    · exact Or.inr (by simp [h])
  exact ((M.finite_cornerRadii_inter_Ioo a b).union (by simp)).subset hsub

lemma integral_rhsScalarAt_eq_sub_of_cornerRadii_of_absDeriv (M : SourceModelData) (β : ℝ≥0)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hKint : IntervalIntegrable (fun s => |deriv M.K s|) volume a b)
    (h2 : ∀ r : ℝ, 0 < r → M.cutMomentAt β 2 r ≠ ⊤) :
    ∀ x ∈ Set.Icc a b, ∫ t in a..x, rhsScalarAt M β t =
      cutMassRealAt M β x - cutMassRealAt M β a := by
  have h2out : M.cutMomentAt β 2 (b + 1) ≠ ⊤ := h2 (b + 1) (by linarith)
  have h1out : M.cutMomentAt β 1 (b + 1) ≠ ⊤ := cutMomentAt_one_ne_top_of_two M β h2out
  have hfin : M.cutMassAtBeta β (b + 1) 0 ≠ ⊤ := by
    rw [cutMassAtBeta_eq_cutMomentAt]
    exact h1out
  have hcont : ContinuousOn (cutMassRealAt M β) (Set.Icc a b) :=
    continuousOn_cutMassRealAt M β ha (lt_add_one b) hfin
  refine Orchestration.SmwywszgoM5.integral_eq_sub_of_offCorner
    (C := M.cornerRadii ∩ Set.Icc a b) hab (finite_cornerRadii_inter_Icc_i49 M a b)
    (intervalIntegrable_rhsScalarAt_of_absDeriv M β ha hab hKint h2) hcont ?_
  intro u v hau huv hvb hdisj x hx
  have hoff : M.IsOffCornerWindow u v :=
    ⟨ha.trans_le hau, huv.le, fun r hr hrc => by
      have hmem : r ∈ Set.Icc u v ∩ (M.cornerRadii ∩ Set.Icc a b) :=
        ⟨hr, hrc, hau.trans hr.1, hr.2.trans hvb⟩
      rw [hdisj] at hmem
      exact hmem⟩
  have hsub : Set.uIcc u v ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le huv.le, Set.uIcc_of_le hab]
    exact Set.Icc_subset_Icc hau hvb
  have hKuv : IntervalIntegrable (fun s => |deriv M.K s|) volume u v := hKint.mono_set hsub
  exact intervalIntegral_rhsScalarAt_eq_sub_of_offCornerWindow_of_absDeriv M β hoff hKuv
    (h2 v (ha.trans_le (hau.trans huv.le))) x hx

lemma ac_ae_cutMassRealAt_ode_of_moments (M : SourceModelData) (β : ℝ≥0)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (h2 : ∀ r : ℝ, 0 < r → M.cutMomentAt β 2 r ≠ ⊤) :
    (∀ R : ℝ, r₀ ≤ R → AbsolutelyContinuousOnInterval (cutMassRealAt M β) r₀ R) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ici r₀)),
        HasDerivAt (cutMassRealAt M β)
          ((1 - PivotFlux.cutErrorAt M β t) * (β : ℝ) * t ^ (-M.α - 1) *
            (M.cutMassAtBeta β t 0).toReal ^ 2) t) := by
  have hint : ∀ R : ℝ, r₀ ≤ R → IntervalIntegrable (rhsScalarAt M β) volume r₀ R := by
    intro R hR
    exact intervalIntegrable_rhsScalarAt_of_absDeriv M β hr₀ hR
      (intervalIntegrable_abs_deriv_K M hr₀ hR) h2
  have hid : ∀ R : ℝ, r₀ ≤ R → ∀ x ∈ Set.Icc r₀ R,
      ∫ t in r₀..x, rhsScalarAt M β t = cutMassRealAt M β x - cutMassRealAt M β r₀ := by
    intro R hR
    exact integral_rhsScalarAt_eq_sub_of_cornerRadii_of_absDeriv M β hr₀ hR
      (intervalIntegrable_abs_deriv_K M hr₀ hR) h2
  have hac : ∀ R : ℝ, r₀ ≤ R → AbsolutelyContinuousOnInterval (cutMassRealAt M β) r₀ R := by
    intro R hR
    apply Orchestration.Smwyvlg99M1.absolutelyContinuousOnInterval_of_eq_add_integral
      (hint R hR)
    intro x hx
    rw [Set.uIcc_of_le hR] at hx
    have h := hid R hR x hx
    linarith
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Ici r₀)),
      HasDerivAt (cutMassRealAt M β) (rhsScalarAt M β t) t := by
    have hall : ∀ n : ℕ, ∀ᵐ t ∂volume,
        t ∈ Set.Ioo r₀ (r₀ + n) → HasDerivAt (cutMassRealAt M β) (rhsScalarAt M β t) t := by
      intro n
      have hn : r₀ ≤ r₀ + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
      apply Orchestration.Smwyvlg99M1.ae_hasDerivAt_of_eq_add_integral (hint _ hn)
      intro x hx
      rw [Set.uIcc_of_le hn] at hx
      have h := hid _ hn x hx
      linarith
    have hu : ∀ᵐ t ∂volume, ∀ n : ℕ,
        t ∈ Set.Ioo r₀ (r₀ + n) → HasDerivAt (cutMassRealAt M β) (rhsScalarAt M β t) t :=
      MeasureTheory.ae_all_iff.mpr hall
    rw [ae_restrict_iff' measurableSet_Ici]
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ r₀ := by
      rw [ae_iff]
      simp
    filter_upwards [hu, hne] with t ht htr hmem
    have hlt : r₀ < t := lt_of_le_of_ne hmem (Ne.symm htr)
    obtain ⟨n, hn⟩ := exists_nat_gt (t - r₀)
    exact ht n ⟨hlt, by linarith⟩
  refine ⟨hac, ?_⟩
  filter_upwards [hae, ae_restrict_mem measurableSet_Ici] with t ht hmem
  have htpos : 0 < t := hr₀.trans_le hmem
  rw [rhsScalarAt_eq_ode M β htpos (h2 t htpos)] at ht
  exact ht

lemma ac_ae_cutMassRealAt_ode_one_of_subcritical (M : SourceModelData)
    (hβ : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean)
    {β : ℝ≥0} (hβlt : β < M.betaCrit) :
    (∀ R : ℝ, 1 ≤ R → AbsolutelyContinuousOnInterval (cutMassRealAt M β) 1 R) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ici 1)),
        HasDerivAt (cutMassRealAt M β)
          ((1 - PivotFlux.cutErrorAt M β t) * (β : ℝ) * t ^ (-M.α - 1) *
            (M.cutMassAtBeta β t 0).toReal ^ 2) t) := by
  have h2 : ∀ r : ℝ, 0 < r → M.cutMomentAt β 2 r ≠ ⊤ := by
    intro r hr
    exact M.cutMomentAt_ne_top_of_le_betaCrit_of_subcritical hβ hsub hβlt.le 2 hr
  exact ac_ae_cutMassRealAt_ode_of_moments M β zero_lt_one h2

end PercLib.CriticalLRP.I49AllSubcritical


/-! ## Accepted arbitrary-intensity covariance identities used by I.4.10 -/

attribute [local instance] Classical.propDecidable

namespace PercLib.CriticalLRP.E1Sign

open MeasureTheory Orchestration
open scoped ENNReal NNReal BigOperators

/-- The arbitrary-intensity joint mass is literally the abstract I.4.7 statistic. -/
theorem pairMassAt_eq_cardFun (M : SourceModelData) (β : ℝ≥0) (r : ℝ) :
    pairMassAt M β r = ∫⁻ ω, Percolation.cardFun (cluster ω (0 : M.V)) *
      ∑ y ∈ ballF M r, Percolation.cardFun (cluster ω y)
        ∂(edgeMeasure (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) β)) := by
  unfold pairMassAt
  simp only [longRangeMeasure]
  refine lintegral_congr fun ω => ?_
  simp only [clusterVol, Percolation.cardFun_eq_encard]

/-- The arbitrary-intensity connected mass is literally the abstract I.4.7 remainder. -/
theorem connMassAt_eq_cardFun (M : SourceModelData) (β : ℝ≥0) (r : ℝ) :
    connMassAt M β r = ∫⁻ ω,
      (((ballF M r).filter fun y => y ∈ cluster ω (0 : M.V)).card : ℝ≥0∞) *
        (Percolation.cardFun (cluster ω (0 : M.V)) *
          Percolation.cardFun (cluster ω (0 : M.V)))
        ∂(edgeMeasure (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) β)) := by
  classical
  unfold connMassAt
  simp only [longRangeMeasure]
  refine lintegral_congr fun ω => ?_
  have hsum : ∑ y ∈ ballF M r,
        (cluster ω (0 : M.V)).indicator (fun _ => (1 : ℝ≥0∞)) y
      = (((ballF M r).filter fun y => y ∈ cluster ω (0 : M.V)).card : ℝ≥0∞) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Set.indicator_apply]
  rw [hsum]
  simp only [clusterVol, Percolation.cardFun_eq_encard, pow_two]
  exact mul_comm _ _

end PercLib.CriticalLRP.E1Sign

/-! ## Marginal I.4.10 average-moment data -/

namespace PercLib.CriticalLRP.LemmaI410Model

open MeasureTheory Orchestration
open scoped ENNReal NNReal

/-- Fourth rooted cluster moment at an arbitrary cutoff intensity. -/
noncomputable def cutFourthAt (M : SourceModelData) (β : ℝ≥0) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, clusterVol ω (0 : M.V) ^ 4
    ∂(longRangeMeasure (M.cutKernel r) (M.cutKernel_nonneg r) β)

/-- Second intersection moment at an arbitrary cutoff intensity. -/
noncomputable def interSecondAt (M : SourceModelData) (β : ℝ≥0) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, clusterVolIn ω (0 : M.V) (M.ball r) ^ 2
    ∂(longRangeMeasure (M.cutKernel r) (M.cutKernel_nonneg r) β)

@[simp] theorem cutFourthAt_betaCrit (M : SourceModelData) (r : ℝ) :
    cutFourthAt M M.betaCrit r = M.cutMoment 4 r := rfl

@[simp] theorem interSecondAt_betaCrit (M : SourceModelData) (r : ℝ) :
    interSecondAt M M.betaCrit r = Analysis.I420Case2.interSecond M r := rfl

end PercLib.CriticalLRP.LemmaI410Model

namespace PercLib.CriticalLRP.LemmaI410Model

open Filter MeasureTheory Orchestration Topology
open scoped ENNReal NNReal Topology

/-- The radial driver supplied by Hydro and lattice-ball equivalence. -/
noncomputable def marginalDriver (M : SourceModelData) (r : ℝ) : ℝ :=
  Real.sqrt (M.Mr r : ℝ) / r ^ M.α *
    (r ^ (M.d : ℝ) / ((M.ball r).ncard : ℝ))

/-- The intensity-uniform coefficient of the squared normalized first moment. -/
noncomputable def normalizedMarginalCoeff (M : SourceModelData) (r : ℝ) : ℝ :=
  Real.sqrt (15 * Tightness.momentConst 1 1) *
    (2 * M.α / (M.betaCrit : ℝ)) ^ 2 * |1 - PivotFlux.cutE0 M r| * marginalDriver M r

end PercLib.CriticalLRP.LemmaI410Model
