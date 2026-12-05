/-
Source: Hutchcroft, arXiv:2508.18807v1, Lemma I.4.10, p. 38.

Scalar analytic components of the critical-dimensional bootstrap.  The model
sharpness and differential-equation hypotheses are deliberately retained.
-/
module

public import PercLib.CriticalLRP.VolumeMoments.Bootstrap

/-!
# Hutchcroft Lemma I.4.10: supporting analysis in Scalar.
-/

@[expose] public section

open Filter Set Topology
open scoped Topology

namespace PercLib.CriticalLRP.VolumeMoments.LemmaI410

/-- At `r = √r₀`, the scale factor occurring in `bootstrap_general` simplifies
using `r₀ / r² = 1`.  This is the scale choice used to obtain a
beta-independent threshold in the marginal bootstrap. -/
theorem marginal_smallness_of_sq_sqrt {α q η r₀ : ℝ} (hr₀ : 1 ≤ r₀) :
    (2 : ℝ) ^ q * (η * (√r₀) ^ (-(α * q))) *
        ((max (√r₀) r₀ / √r₀) ^ (α * q)) = (2 : ℝ) ^ q * η := by
  have hr₀0 : 0 < r₀ := lt_of_lt_of_le zero_lt_one hr₀
  have hs0 : 0 < √r₀ := Real.sqrt_pos.2 hr₀0
  have hs1 : 1 ≤ √r₀ := Real.one_le_sqrt.2 hr₀
  have hsle : √r₀ ≤ r₀ := by
    have hsquare : √r₀ * √r₀ = r₀ := by
      nlinarith [Real.sq_sqrt hr₀0.le]
    nlinarith [Real.sq_sqrt hr₀0.le]
  have hmax : max (√r₀) r₀ = r₀ := max_eq_right hsle
  rw [hmax, Real.div_rpow hr₀0.le hs0.le, div_eq_mul_inv]
  have hpow : ((√r₀) ^ (α * q))⁻¹ = (√r₀) ^ (-(α * q)) := by
    rw [← Real.rpow_neg hs0.le]
  rw [hpow]
  have hsum : (√r₀) ^ (α * q) * (√r₀) ^ (-(α * q)) = 1 := by
    rw [← Real.rpow_add hs0]
    simp
  have hsqrt_sq : √r₀ ^ 2 = r₀ := Real.sq_sqrt hr₀0.le
  have hr₀pow : r₀ ^ (α * q) = (√r₀) ^ (2 * (α * q)) := by
    calc
      r₀ ^ (α * q) = (√r₀ ^ 2) ^ (α * q) :=
        congrArg (fun x : ℝ => x ^ (α * q)) hsqrt_sq.symm
      _ = ((√r₀) ^ (2 : ℝ)) ^ (α * q) :=
        congrArg (fun x : ℝ => x ^ (α * q)) (Real.rpow_two (√r₀)).symm
      _ = (√r₀) ^ (2 * (α * q)) := by rw [← Real.rpow_mul hs0.le]
  have hratio : r₀ ^ (α * q) * (√r₀) ^ (-(α * q)) * (√r₀) ^ (-(α * q)) =
      (√r₀) ^ (α * q) * (√r₀) ^ (-(α * q)) := by
    rw [hr₀pow, hsum]
    calc
      (√r₀) ^ (2 * (α * q)) * (√r₀) ^ (-(α * q)) * (√r₀) ^ (-(α * q)) =
          (√r₀) ^ (2 * (α * q) + (-(α * q)) + (-(α * q))) := by
            rw [Real.rpow_add hs0, Real.rpow_add hs0]
      _ = 1 := by
            rw [show 2 * (α * q) + (-(α * q)) + (-(α * q)) = 0 by ring]
            exact Real.rpow_zero _
  calc
    (2 : ℝ) ^ q * (η * (√r₀) ^ (-(α * q))) *
        (r₀ ^ (α * q) * (√r₀) ^ (-(α * q))) =
        (2 : ℝ) ^ q * η *
          (r₀ ^ (α * q) * (√r₀) ^ (-(α * q)) *
            (√r₀) ^ (-(α * q))) := by ring
    _ = (2 : ℝ) ^ q * η *
          ((√r₀) ^ (α * q) * (√r₀) ^ (-(α * q))) := by rw [hratio]
    _ = (2 : ℝ) ^ q * η := by rw [hsum, mul_one]

/-- A positive, nonincreasing infinitesimal `η` gives a beta-independent bound
on every minimal subcritical sharpness threshold.  Unlike the printed inverse
function argument, this proof tests the bootstrap at `r = √r₀`; this proves
the same threshold uniformity without constructing `ψ⁻¹`. -/
theorem exists_uniform_threshold_of_eta
    {α βc q : ℝ} (hα : 0 < α) (_hβc : 0 < βc) (hq : 0 < q)
    {η : ℝ → ℝ} {F F' e : ℝ → ℝ → ℝ} {r₀ : ℝ → ℝ}
    (hηpos : ∀ r, 1 ≤ r → 0 < η r)
    (hηanti : ∀ r s, 1 ≤ r → r ≤ s → η s ≤ η r)
    (hη0 : Tendsto η atTop (𝓝 0))
    (hderiv : ∀ β r, βc / 2 ≤ β → β ≤ βc → 1 ≤ r →
      HasDerivAt (F β) (F' β r) r)
    (hODE : ∀ β r, βc / 2 ≤ β → β ≤ βc → 1 ≤ r →
      F' β r = (1 - e β r) * β * r ^ (-α - 1) * (F β r) ^ 2)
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
  have hboot := bootstrap_general (F := F β) (F' := F' β) (e := e β)
    (ε := fun r => η r * r ^ (-(α * q))) (r₀ := r₀ β) (r := √(r₀ β))
    hα hβ0 hq
    (fun r hr => hderiv β r hβlo hβhi.le hr)
    (fun r hr => hODE β r hβlo hβhi.le hr)
    (fun r hr => hpos β r hβlo hβhi.le hr)
    (fun r s hr hrs => hmono β r s hβlo hβhi.le hr hrs) hεpos hεanti
    (fun r hr => herr β r hβlo hβhi.le hr) (hr₀1 β hβlo hβhi)
    (fun r hr => hbdd β r hβlo hβhi hr)
    (fun b hb h => hmin β b hβlo hβhi hb h) hs1 hsmall
  exact (not_le.2 hslt) hboot

/-- The critical left limit of the uniform marginal bootstrap.  The hypotheses
are those of `exists_uniform_threshold_of_eta`, together with pointwise left
continuity of `F` at `βc`. -/
theorem critical_bound_of_eta
    {α βc q : ℝ} (hα : 0 < α) (hβc : 0 < βc) (hq : 0 < q)
    {η : ℝ → ℝ} {F F' e : ℝ → ℝ → ℝ} {r₀ : ℝ → ℝ}
    (hηpos : ∀ r, 1 ≤ r → 0 < η r)
    (hηanti : ∀ r s, 1 ≤ r → r ≤ s → η s ≤ η r)
    (hη0 : Tendsto η atTop (𝓝 0))
    (hderiv : ∀ β r, βc / 2 ≤ β → β ≤ βc → 1 ≤ r →
      HasDerivAt (F β) (F' β r) r)
    (hODE : ∀ β r, βc / 2 ≤ β → β ≤ βc → 1 ≤ r →
      F' β r = (1 - e β r) * β * r ^ (-α - 1) * (F β r) ^ 2)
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
  obtain ⟨R, hR1, hR⟩ := exists_uniform_threshold_of_eta hα hβc hq hηpos hηanti
    hη0 hderiv hODE hpos hmono herr hr₀1 hbdd hmin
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

/-- Once the critical moment is bounded by `2(α/βc)r^α`, the normalized
marginal error is squeezed by `(2^q)η`, and therefore tends to zero. -/
theorem tendsto_error_at_critical_of_bound
    {α βc q : ℝ} (hα : 0 < α) (hβc : 0 < βc) (hq : 0 < q)
    {η F e : ℝ → ℝ} {R : ℝ} (hR : 1 ≤ R)
    (hηpos : ∀ r, 1 ≤ r → 0 < η r) (hη0 : Tendsto η atTop (𝓝 0))
    (hpos : ∀ r, 1 ≤ r → 0 < F r)
    (herr : ∀ r, 1 ≤ r → |e r| ≤ (η r * r ^ (-(α * q))) *
      (F r / (α / βc * r ^ α)) ^ q)
    (hbdd : ∀ r, R ≤ r → F r ≤ 2 * α / βc * r ^ α) :
    Tendsto e atTop (𝓝 0) := by
  have hmain : ∀ᶠ r : ℝ in atTop, |e r| ≤ (2 : ℝ) ^ q * η r := by
    filter_upwards [eventually_ge_atTop R, eventually_ge_atTop (1 : ℝ)] with r hr hr1
    have hr0 : 0 < r := by linarith
    have hbase : 0 < α / βc * r ^ α := by positivity
    have hratio : F r / (α / βc * r ^ α) ≤ 2 := by
      rw [div_le_iff₀ hbase]
      calc
        F r ≤ 2 * α / βc * r ^ α := hbdd r hr
        _ = 2 * (α / βc * r ^ α) := by ring
    have hnonneg : 0 ≤ F r / (α / βc * r ^ α) := (div_pos (hpos r hr1) hbase).le
    have hpow : (F r / (α / βc * r ^ α)) ^ q ≤ (2 : ℝ) ^ q :=
      Real.rpow_le_rpow hnonneg hratio hq.le
    have hpow0 : 0 ≤ (F r / (α / βc * r ^ α)) ^ q := Real.rpow_nonneg hnonneg _
    have hneg : r ^ (-(α * q)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hr1
        (neg_nonpos.mpr (mul_nonneg hα.le hq.le))
    have hleft : η r * r ^ (-(α * q)) ≤ η r * 1 :=
      mul_le_mul_of_nonneg_left hneg (hηpos r hr1).le
    calc
      |e r| ≤ (η r * r ^ (-(α * q))) * (F r / (α / βc * r ^ α)) ^ q := herr r hr1
      _ ≤ (η r * 1) * (2 : ℝ) ^ q :=
        mul_le_mul hleft hpow hpow0 (mul_nonneg (hηpos r hr1).le zero_le_one)
      _ = (2 : ℝ) ^ q * η r := by ring
  have hlim : Tendsto (fun r : ℝ => (2 : ℝ) ^ q * η r) atTop (𝓝 0) := by
    simpa using hη0.const_mul ((2 : ℝ) ^ q)
  apply (tendsto_zero_iff_abs_tendsto_zero e).2
  exact squeeze_zero' (Eventually.of_forall fun r => abs_nonneg (e r)) hmain hlim

/-- The source error `Ē = 1-(1-𝓔₀)(1-𝓔₁)` determines 𝓔₁ away from the
zero set of `1-𝓔₀`.  Consequently, `Ē → 0` and `𝓔₀ → 0` imply `𝓔₁ → 0`. -/
theorem tendsto_E1_of_Ebar_E0 {E0 E1 e : ℝ → ℝ}
    (heq : ∀ r, e r = 1 - (1 - E0 r) * (1 - E1 r))
    (he : Tendsto e atTop (𝓝 0)) (hE0 : Tendsto E0 atTop (𝓝 0)) :
    Tendsto E1 atTop (𝓝 0) := by
  have hden : Tendsto (fun r => 1 - E0 r) atTop (𝓝 1) := by
    simpa using Tendsto.const_sub (1 : ℝ) hE0
  have hnum : Tendsto (fun r => e r - E0 r) atTop (𝓝 0) := by
    simpa using he.sub hE0
  have hquot : Tendsto ((fun r => e r - E0 r) / (fun r => 1 - E0 r)) atTop (𝓝 0) := by
    simpa only [zero_div] using hnum.div hden (by norm_num : (1 : ℝ) ≠ 0)
  have hsmall : ∀ᶠ r : ℝ in atTop, dist (E0 r) 0 < 1 / 2 :=
    Metric.tendsto_nhds.1 hE0 (1 / 2) (by norm_num)
  have hevent : (fun r => E1 r) =ᶠ[atTop]
      ((fun r => e r - E0 r) / (fun r => 1 - E0 r)) := by
    filter_upwards [hsmall] with r hr
    change E1 r = (e r - E0 r) / (1 - E0 r)
    rw [Real.dist_eq, sub_zero, abs_lt] at hr
    have hne : 1 - E0 r ≠ 0 := by linarith [hr.1, hr.2]
    rw [heq r]
    field_simp
    ring
  exact hquot.congr' hevent.symm

/-- Conditional scalar form of Lemma I.4.10.  It includes the entire uniform
bootstrap, critical left limit, and conversion from `Ē₁` to `𝓔₁`.  The
probabilistic sharpness/ODE/error hypotheses are not asserted as model facts. -/
theorem tendsto_E1_of_eta
    {α βc q : ℝ} (hα : 0 < α) (hβc : 0 < βc) (hq : 0 < q)
    {η : ℝ → ℝ} {F F' e : ℝ → ℝ → ℝ} {r₀ : ℝ → ℝ} {E0 E1 : ℝ → ℝ}
    (hηpos : ∀ r, 1 ≤ r → 0 < η r)
    (hηanti : ∀ r s, 1 ≤ r → r ≤ s → η s ≤ η r)
    (hη0 : Tendsto η atTop (𝓝 0))
    (hderiv : ∀ β r, βc / 2 ≤ β → β ≤ βc → 1 ≤ r →
      HasDerivAt (F β) (F' β r) r)
    (hODE : ∀ β r, βc / 2 ≤ β → β ≤ βc → 1 ≤ r →
      F' β r = (1 - e β r) * β * r ^ (-α - 1) * (F β r) ^ 2)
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
    (hmeet : ∀ r, 1 ≤ r → Tendsto (fun β => F β r) (𝓝[<] βc) (𝓝 (F βc r)))
    (heq : ∀ r, e βc r = 1 - (1 - E0 r) * (1 - E1 r))
    (hE0 : Tendsto E0 atTop (𝓝 0)) :
    Tendsto E1 atTop (𝓝 0) := by
  obtain ⟨R, hR, hbound⟩ := critical_bound_of_eta hα hβc hq hηpos hηanti hη0
    hderiv hODE hpos hmono herr hr₀1 hbdd hmin hmeet
  have herror : Tendsto (e βc) atTop (𝓝 0) :=
    tendsto_error_at_critical_of_bound hα hβc hq hR hηpos hη0
      (fun r hr => hpos βc r (by linarith) le_rfl hr)
      (fun r hr => herr βc r (by linarith) le_rfl hr) hbound
  exact tendsto_E1_of_Ebar_E0 heq herror hE0

end PercLib.CriticalLRP.VolumeMoments.LemmaI410
