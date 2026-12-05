/-
Integrated from `.ultramath/smx9el7t1/m4/I115Defs.lean` after
independent strict coordinator compilation at base
02feb43807cc159ad3ae2fb37bae8b8dfab7a480; these are reviewed I.1.15 components.
-/
/-
Theorem I.1.15: the varying-prefactor assembly layer.

This file does not construct the slowly varying functions and does not prove
restoration. It generalizes the constant-prefactor I.1.6 moment method to the
actual function `r ↦ A r`, and records the scalar identities used to identify
the I.3.2 inverse-scale tail with (I.1.17).
-/
module

public import PercLib.CriticalLRP.Analysis.ClusterVolumeTail.I16Assembly.Capstone
public import PercLib.CriticalLRP.Analysis.Cutoff.PowerLawI42

/-!
# Variable-prefactor assembly for Theorem I.1.15

The conditional tail assembly keeps the bounded exact inverse-pair
construction separate from the established moment and restoration steps.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.I115Assembly

open PercLib.CriticalLRP Orchestration
open PercLib.CriticalLRP.Analysis
open PercLib.CriticalLRP.Analysis.I32
open PercLib.CriticalLRP.MomentProblem (oddFact)
open PercLib.CriticalLRP.I17

/-- (I.1.16) for volume laws, re-indexed by `k = p - 1`. Unlike `SwarmM1.I16`,
this schema has the genuinely varying prefactor `A r`. -/
def I116 (mu : ℝ → Measure ℝ) (A : ℝ → ℝ) (c α : ℝ) : Prop :=
  ∀ k : ℕ, Tendsto (fun r : ℝ => (∫ x, x ^ (k + 1) ∂(mu r)) /
      ((oddFact k : ℝ) * (A r) ^ k * c * r ^ (((2 * k + 1 : ℕ) : ℝ) * α)))
    atTop (𝓝 1)

/-- The real cutoff-moment form of (I.1.16), using the production normalizer. -/
def I116Model (M : SourceModelData) (A : ℝ → ℝ) : Prop :=
  ∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ => (M.cutMoment p r).toReal /
    I116rhs M A p r) atTop (𝓝 1)

/-- The first-moment specialization of the varying schema. -/
theorem tendsto_mean_of_I116 {mu : ℝ → Measure ℝ} {A : ℝ → ℝ} {c α : ℝ}
    (h : I116 mu A c α) :
    Tendsto (fun r : ℝ => mean (mu r) / (c * r ^ α)) atTop (𝓝 1) := by
  simpa [mean] using h 0

/-- The second-moment specialization of the varying schema. -/
theorem tendsto_secMoment_of_I116 {mu : ℝ → Measure ℝ} {A : ℝ → ℝ} {c α : ℝ}
    (h : I116 mu A c α) :
    Tendsto (fun r : ℝ => secMoment (mu r) / (A r * c * r ^ (3 * α))) atTop (𝓝 1) := by
  have h1 := h 1
  have ho1 : oddFact 1 = 1 := by simp [oddFact]
  simp only [ho1, Nat.cast_one, one_mul, pow_one] at h1
  exact h1

/-- The size-biased mean has exactly the scale `scaleMap α A`; its auxiliary
constant in Proposition I.3.2 is therefore one, not a new sharp second-moment
constant. -/
theorem tendsto_sbMean_of_I116 {mu : ℝ → Measure ℝ} {A : ℝ → ℝ} {c α : ℝ}
    (h : I116 mu A c α) (hA : ∀ r, 0 < A r) (hc : 0 < c)
    (hMpos : ∀ r, 0 < mean (mu r)) :
    Tendsto (fun r : ℝ => sbMean (mu r) / scaleMap α A r) atTop (𝓝 1) := by
  have hM := tendsto_mean_of_I116 h
  have hsec := tendsto_secMoment_of_I116 h
  have hratio : Tendsto (fun r : ℝ =>
      (secMoment (mu r) / (A r * c * r ^ (3 * α))) /
        (mean (mu r) / (c * r ^ α))) atTop (𝓝 (1 / 1)) := hsec.div hM one_ne_zero
  rw [div_one] at hratio
  refine hratio.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hrα : r ^ α ≠ 0 := (Real.rpow_pos_of_pos hr α).ne'
  have hr3α : r ^ (3 * α) ≠ 0 := (Real.rpow_pos_of_pos hr (3 * α)).ne'
  have hr2α : r ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos hr (2 * α)).ne'
  have hM0 : mean (mu r) ≠ 0 := (hMpos r).ne'
  have hA0 : A r ≠ 0 := (hA r).ne'
  have hc0 : c ≠ 0 := hc.ne'
  have hrpow : r ^ α * r ^ (α * 2) = r ^ (3 * α) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  simp only [sbMean, scaleMap]
  field_simp
  calc
    secMoment (mu r) * r ^ α * r ^ (α * 2)
        = secMoment (mu r) * (r ^ α * r ^ (α * 2)) := by ring
    _ = secMoment (mu r) * r ^ (3 * α) := by rw [hrpow]

/-- The varying-factor identity behind normalized size-biased moments. -/
theorem sbMoment_eq_I116 (k : ℕ) {A c α N M S r : ℝ}
    (hA : A ≠ 0) (hc : c ≠ 0) (hr : 0 < r) (hM : M ≠ 0) (hS : S ≠ 0) :
    N / (M * S ^ k) =
      (N / ((oddFact k : ℝ) * A ^ k * c * r ^ (((2 * k + 1 : ℕ) : ℝ) * α))) *
        (c * r ^ α / M) * (A * r ^ (2 * α) / S) ^ k * (oddFact k : ℝ) := by
  have hof : (oddFact k : ℝ) ≠ 0 := SwarmM1.oddFact_cast_ne_zero k
  have hrα : r ^ α ≠ 0 := (Real.rpow_pos_of_pos hr α).ne'
  have hr2α : r ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos hr (2 * α)).ne'
  rw [SwarmM1.rpow_two_mul_add_one_mul hr k, div_pow, mul_pow]
  field_simp

/-- All normalized size-biased moments converge to the odd double factorials. -/
theorem tendsto_integral_pow_sizeBiasedLaw_of_I116 {mu : ℝ → Measure ℝ}
    {A : ℝ → ℝ} {c α : ℝ} (h : I116 mu A c α) (hA : ∀ r, 0 < A r) (hc : 0 < c)
    (hmu : ∀ r, (mu r) (Iio 0) = 0) (hMpos : ∀ r, 0 < mean (mu r))
    (hSpos : ∀ r, 0 < sbMean (mu r)) (k : ℕ) :
    Tendsto (fun r : ℝ => ∫ y, y ^ k ∂(sizeBiasedLaw (mu r))) atTop
      (𝓝 ((oddFact k : ℝ))) := by
  have hu := h k
  have hv : Tendsto (fun r : ℝ => c * r ^ α / mean (mu r)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun r : ℝ => (mean (mu r) / (c * r ^ α))⁻¹)
        atTop (𝓝 (1 : ℝ)) := by
      have h' := (tendsto_mean_of_I116 h).inv₀ one_ne_zero
      simpa using h'
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hrα : r ^ α ≠ 0 := (Real.rpow_pos_of_pos hr α).ne'
    have hM0 : mean (mu r) ≠ 0 := (hMpos r).ne'
    have hc0 : c ≠ 0 := hc.ne'
    field_simp
  have hw : Tendsto (fun r : ℝ => scaleMap α A r / sbMean (mu r)) atTop (𝓝 1) := by
    have h' := (tendsto_sbMean_of_I116 h hA hc hMpos).inv₀ one_ne_zero
    simpa only [inv_div, inv_one] using h'
  have hprod : Tendsto (fun r : ℝ =>
      ((∫ x, x ^ (k + 1) ∂(mu r)) /
          ((oddFact k : ℝ) * (A r) ^ k * c * r ^ (((2 * k + 1 : ℕ) : ℝ) * α))) *
        (c * r ^ α / mean (mu r)) * (scaleMap α A r / sbMean (mu r)) ^ k *
          (oddFact k : ℝ)) atTop (𝓝 ((oddFact k : ℝ))) := by
    have h1 : Tendsto (fun r : ℝ =>
        ((∫ x, x ^ (k + 1) ∂(mu r)) /
            ((oddFact k : ℝ) * (A r) ^ k * c * r ^ (((2 * k + 1 : ℕ) : ℝ) * α))) *
          (c * r ^ α / mean (mu r)) * (scaleMap α A r / sbMean (mu r)) ^ k *
            (oddFact k : ℝ)) atTop (𝓝 (1 * 1 * 1 ^ k * (oddFact k : ℝ))) :=
      ((hu.mul hv).mul (hw.pow k)).mul tendsto_const_nhds
    simpa using h1
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [SwarmM1.integral_pow_sizeBiasedLaw k (hmu r) (hMpos r) (hSpos r)]
  exact (sbMoment_eq_I116 k (hA r).ne' hc.ne' hr (hMpos r).ne' (hSpos r).ne').symm

/-- The varying-prefactor moment asymptotics imply the chi-squared weak limit. -/
theorem tendsto_sizeBiasedLaw_Qinf_of_I116 {mu : ℝ → Measure ℝ}
    [inst : ∀ r, IsProbabilityMeasure (mu r)] {A : ℝ → ℝ} {c α : ℝ}
    (h : I116 mu A c α) (hA : ∀ r, 0 < A r) (hc : 0 < c)
    (hmu : ∀ r, (mu r) (Iio 0) = 0)
    (hint : ∀ (r : ℝ) (k : ℕ), Integrable (fun x : ℝ => x ^ k) (mu r))
    (hMpos : ∀ r, 0 < mean (mu r)) (hSpos : ∀ r, 0 < sbMean (mu r)) :
    Tendsto (fun r : ℝ => SwarmM1.sbProb (mu r) (hmu r)
        (by simpa only [pow_one] using hint r 1) (hMpos r)) atTop
      (𝓝 (Measure.toProbabilityMeasure PercLib.CriticalLRP.Anchor.Qinf)) := by
  exact @SwarmM4.tendsto_toProbabilityMeasure_Qinf (fun r : ℝ => sizeBiasedLaw (mu r))
    (fun r => (SwarmM1.sbProb (mu r) (hmu r)
      (by simpa only [pow_one] using hint r 1) (hMpos r)).2)
    (fun r => sizeBiasedLaw_Iio_zero (hmu r) (hSpos r))
    (fun r k => SwarmM1.integrable_pow_sizeBiasedLaw k (hmu r) (hMpos r) (hSpos r)
      (hint r (k + 1)))
    (fun k => tendsto_integral_pow_sizeBiasedLaw_of_I116 h hA hc hmu hMpos hSpos k)

/-- Convert production real cutoff moments into the volume-law schema. -/
theorem I116_of_model (M : SourceModelData) {A : ℝ → ℝ}
    (hnePow : SwarmM1.MomentFinite M) (h : I116Model M A) :
    I116 (fun r : ℝ => volumeLaw (M.cutProb r) (0 : M.V)) A
      (M.α / (M.betaCrit : ℝ)) M.α := by
  intro k
  have hk := h (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  refine hk.congr' ?_
  filter_upwards with r
  rw [SmxM7.integral_pow_volumeLaw_eq (M.cutProb r) (0 : M.V) (k + 1)
    (hnePow r (k + 1))]
  have hexp : (2 * ((k + 1 : ℕ) : ℝ) - 1) * M.α =
      (((2 * k + 1 : ℕ)) : ℝ) * M.α := by
    push_cast
    ring
  have hMk2 : VolumeMoments.M k = oddFact k := rfl
  simp only [I116rhs, hMk2, hexp, Nat.add_sub_cancel, SourceModelData.cutMoment,
    M.cutLaw_eq_edgeMeasure]

/-- Model-level weak convergence from the literal real cutoff-moment schema. -/
theorem model_tendsto_Qinf_of_I116 (M : SourceModelData) {A : ℝ → ℝ}
    (hA : ∀ r, 0 < A r) (hβ : 0 < (M.betaCrit : ℝ))
    (hnePow : SwarmM1.MomentFinite M) (h : I116Model M A) :
    Tendsto (SwarmM1.modelSB M hnePow) atTop
      (𝓝 (Measure.toProbabilityMeasure PercLib.CriticalLRP.Anchor.Qinf)) := by
  have hc : 0 < M.α / (M.betaCrit : ℝ) := div_pos M.hα hβ
  have h116 := I116_of_model M hnePow h
  have hnePow' : ∀ (r : ℝ) (p : ℕ),
      (∫⁻ ω, (clusterVol ω (0 : M.V)) ^ p ∂edgeMeasure (M.cutProb r)) ≠ ⊤ := by
    intro r p
    have hcut : cutProb M r = M.cutProb r := rfl
    simpa only [hcut] using hnePow r p
  have hEpos : ∀ r : ℝ, 0 < mean (volumeLaw (M.cutProb r) (0 : M.V)) := fun r => by
    have h1 := SwarmM1.one_le_mean_volumeLaw (M.cutProb r) (0 : M.V) (by
      simpa only [pow_one] using hnePow' r 1)
    linarith
  have hSpos : ∀ r : ℝ, 0 < sbMean (volumeLaw (M.cutProb r) (0 : M.V)) := fun r =>
    SwarmM1.sbMean_pos_volumeLaw (M.cutProb r) (0 : M.V)
      (by simpa only [pow_one] using
        SwarmM1.integrable_pow_volumeLaw (M.cutProb r) (0 : M.V) 1 (hnePow' r 1))
      (SwarmM1.integrable_pow_volumeLaw (M.cutProb r) (0 : M.V) 2 (hnePow' r 2))
      (SwarmM1.one_le_mean_volumeLaw (M.cutProb r) (0 : M.V) (by
        simpa only [pow_one] using hnePow' r 1))
  have hint : ∀ (r : ℝ) (k : ℕ),
      Integrable (fun x : ℝ => x ^ k) (volumeLaw (M.cutProb r) (0 : M.V)) := fun r k =>
    SwarmM1.integrable_pow_volumeLaw (M.cutProb r) (0 : M.V) k (hnePow' r k)
  exact tendsto_sizeBiasedLaw_Qinf_of_I116
    (inst := fun r => isProbabilityMeasure_volumeLaw (M.cutProb r) (0 : M.V))
    h116 hA hc (fun r => volumeLaw_Iio_zero _ _) hint hEpos hSpos

/-- The chosen inverse scale is positive whenever its arguments are positive. -/
theorem invScaleMap_pos {α A x : ℝ} (hA : 0 < A) (hx : 0 < x) :
    0 < invScaleMap α (fun _ => A) x := by
  unfold invScaleMap
  positivity

/-- Function-valued form of `invScaleMap_pos`. -/
theorem invScaleMap_pos_apply {α : ℝ} {Astar : ℝ → ℝ} {x : ℝ}
    (hA : 0 < Astar x) (hx : 0 < x) : 0 < invScaleMap α Astar x := by
  unfold invScaleMap
  positivity

/-- The exact power convention in (I.1.17): raising the chosen inverse scale
to `α` and dividing by `x` produces `Astar^(-1/2) / √x`. -/
theorem invScaleMap_tail_factor {α : ℝ} {Astar : ℝ → ℝ} {x : ℝ}
    (hα : 0 < α) (hA : 0 < Astar x) (hx : 0 < x) :
    (invScaleMap α Astar x) ^ α / x =
      (Astar x) ^ (-(1 / 2 : ℝ)) * (1 / Real.sqrt x) := by
  have he1 : (-1 / (2 * α)) * α = -(1 / 2 : ℝ) := by
    field_simp [hα.ne']
  have he2 : (1 / (2 * α)) * α = (1 / 2 : ℝ) := by
    field_simp [hα.ne']
  have hfactor : x ^ ((1 : ℝ) / 2) / x = 1 / Real.sqrt x := by
    have hsub : x ^ ((1 : ℝ) / 2 - 1) = x ^ ((1 : ℝ) / 2) / x := by
      rw [Real.rpow_sub hx, Real.rpow_one]
    rw [← hsub, show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, one_div]
  unfold invScaleMap
  rw [Real.mul_rpow (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hx.le _),
    ← Real.rpow_mul hA.le, ← Real.rpow_mul hx.le, he1, he2, mul_div_assoc, hfactor]

/-- Positivity of the varying printed tail constant. -/
theorem I17const_pos {A1 A2 : ℝ} (hA1 : 0 < A1) (hA2 : 0 < A2) :
    0 < I17const A1 A2 := by
  rw [I17const_eq_A4chi A1 A2 hA2, Anchor.A4chi_eq A1 A2 hA2]
  positivity

/-- The usual constant at one. -/
theorem I17const_one (A1 : ℝ) : I17const A1 1 = Real.sqrt 2 * A1 / Real.sqrt Real.pi := by
  rw [I17const_eq_A4chi A1 1 one_pos, Anchor.A4chi_eq A1 1 one_pos]
  simp

/-- Multiplicativity of the printed chi-squared tail constant in its second
argument.  This is the square-root normalization, with no `α/β_c` rescaling. -/
theorem I17const_mul_rpow_neg_half {A1 A : ℝ} (hA : 0 < A) :
    I17const A1 A = I17const A1 1 * A ^ (-(1 / 2 : ℝ)) := by
  have hsqrt : A ^ ((1 : ℝ) / 2) = Real.sqrt A := by
    rw [← Real.sqrt_eq_rpow]
  rw [I17const_eq_A4chi A1 A hA, Anchor.A4chi_eq A1 A hA, I17const_one,
    ← hsqrt, Real.rpow_neg hA.le]
  field_simp

/-- If the generalized inverse and the chosen exact inverse are asymptotic,
then their associated `(inverse)^α / x` tail factors are asymptotic. -/
theorem tendsto_tail_factor_of_genInv_compare {f : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (D : RVPosData f (2 * α)) {Astar : ℝ → ℝ}
    (hstar : ∀ᶠ x in atTop, 0 < Astar x)
    (hcmp : Tendsto (fun x => D.genInv x / invScaleMap α Astar x) atTop (𝓝 1)) :
    Tendsto (fun x => (D.genInv x ^ α / x) /
      ((Astar x) ^ (-(1 / 2 : ℝ)) * (1 / Real.sqrt x))) atTop (𝓝 1) := by
  have hpow : Tendsto (fun x => (D.genInv x / invScaleMap α Astar x) ^ α)
      atTop (𝓝 ((1 : ℝ) ^ α)) :=
    (Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)).tendsto.comp hcmp
  rw [Real.one_rpow] at hpow
  refine hpow.congr' ?_
  filter_upwards [hstar, eventually_gt_atTop (0 : ℝ)] with x hA hx
  have hinv : 0 < invScaleMap α Astar x := invScaleMap_pos_apply hA hx
  rw [← invScaleMap_tail_factor hα hA hx, Real.div_rpow (D.genInv_pos x).le hinv.le]
  field_simp [hx.ne']

/-- Postprocess the real-variable tail produced by Proposition I.3.2.  The only
inverse input is the ratio-one comparison of generalized and exact inverses;
no uncut-tail asymptotic is assumed. -/
theorem tendsto_tail_of_genInv_compare {f : ℝ → ℝ} {T Astar : ℝ → ℝ}
    {α A1 : ℝ} (hα : 0 < α) (hA1 : 0 < A1)
    (D : RVPosData f (2 * α)) (hstar : ∀ᶠ x in atTop, 0 < Astar x)
    (hcmp : Tendsto (fun x => D.genInv x / invScaleMap α Astar x) atTop (𝓝 1))
    (htail : Tendsto (fun x : ℝ => T x /
      ((Anchor.A3chi A1 1 / Real.Gamma (1 / 2)) * (D.genInv x ^ α / x)))
      atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => T x /
      (I17const A1 (Astar x) * (1 / Real.sqrt x))) atTop (𝓝 1) := by
  have hconst : Anchor.A3chi A1 1 / Real.Gamma (1 / 2) = I17const A1 1 := by
    rw [I17const_eq_A4chi A1 1 one_pos]
    rfl
  rw [hconst] at htail
  have hscale := tendsto_tail_factor_of_genInv_compare hα D hstar hcmp
  have hnorm : Tendsto (fun x : ℝ =>
      (I17const A1 1 * (D.genInv x ^ α / x)) /
        (I17const A1 (Astar x) * (1 / Real.sqrt x))) atTop (𝓝 1) := by
    refine hscale.congr' ?_
    filter_upwards [hstar, eventually_gt_atTop (0 : ℝ)] with x hA hx
    rw [I17const_mul_rpow_neg_half hA]
    have hC : I17const A1 1 ≠ 0 := (I17const_pos hA1 one_pos).ne'
    field_simp
  have hprod := htail.mul hnorm
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [hstar, eventually_gt_atTop (0 : ℝ)] with x hA hx
  have hC : 0 < I17const A1 1 := I17const_pos hA1 one_pos
  have hCstar : 0 < I17const A1 (Astar x) := I17const_pos hA1 hA
  have hg : 0 < D.genInv x ^ α / x :=
    div_pos (Real.rpow_pos_of_pos (D.genInv_pos x) α) hx
  have hs : 0 < (1 / Real.sqrt x) := one_div_pos.mpr (Real.sqrt_pos.mpr hx)
  have hgp : D.genInv x ^ α ≠ 0 := (Real.rpow_pos_of_pos (D.genInv_pos x) α).ne'
  field_simp [hgp]

/-- Positivity of the literal varying I.1.16 normalizer. -/
theorem I116rhs_pos (M : SourceModelData) {A : ℝ → ℝ} {r : ℝ}
    (hA : 0 < A r) (hβ : 0 < (M.betaCrit : ℝ)) (p : ℕ) (hr : 0 < r) :
    0 < I116rhs M A p r := by
  have hM : (0 : ℝ) < (VolumeMoments.M (p - 1) : ℝ) := by
    exact_mod_cast VolumeMoments.M_pos (p - 1)
  have hc : (0 : ℝ) < M.α / (M.betaCrit : ℝ) := div_pos M.hα hβ
  unfold I116rhs
  exact mul_pos (mul_pos (mul_pos hM (pow_pos hA _)) hc) (Real.rpow_pos_of_pos hr _)

/-- The frozen `ENNReal` cutoff-moment asymptotic follows from its real shadow,
finiteness of the moments, and positivity of the printed normalizer. -/
theorem ennreal_moments_of_I116Model (M : SourceModelData) {A : ℝ → ℝ}
    (hA : ∀ r, 0 < A r) (hβ : 0 < (M.betaCrit : ℝ))
    (hnePow : SwarmM1.MomentFinite M) (h : I116Model M A) :
    ∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ => M.cutMoment p r /
      ENNReal.ofReal (I116rhs M A p r)) atTop (𝓝 1) := by
  intro p hp
  have hbr : ∀ᶠ r in atTop, M.cutMoment p r / ENNReal.ofReal (I116rhs M A p r) =
      ENNReal.ofReal ((M.cutMoment p r).toReal / I116rhs M A p r) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hR : 0 < I116rhs M A p r := I116rhs_pos M (hA r) hβ p hr
    have hEq : M.cutMoment p r = ENNReal.ofReal ((M.cutMoment p r).toReal) :=
      (ENNReal.ofReal_toReal (hnePow r p)).symm
    conv_lhs => rw [hEq]
    rw [← ENNReal.ofReal_div_of_pos hR]
  have hlim : Tendsto (fun r : ℝ =>
      ENNReal.ofReal ((M.cutMoment p r).toReal / I116rhs M A p r)) atTop (𝓝 1) := by
    have hcont := (ENNReal.continuous_ofReal.tendsto (1 : ℝ)).comp (h p hp)
    simpa only [Function.comp_def, ENNReal.ofReal_one] using hcont
  exact hlim.congr' (hbr.mono fun r hr => hr.symm)

/-- The actual uncut model tail (I.1.17) from the real cutoff-moment package and
scale/inverse analysis.  Restoration and the chi-squared weak limit are proved
here.  `hsub`, `htop`, and genuine critical extinction `hfin` remain separate
inputs; no critical-volume-tail envelope or target tail asymptotic is assumed.

The quantified inverse comparison is threshold-independent: it concerns every
Potter datum for the fixed scale, and is exactly the output of the generic
right-inverse comparison lemma. -/
theorem model_tail_of_I116 (M : SourceModelData) {A Astar : ℝ → ℝ}
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hfin : ∀ᵐ ω ∂M.criticalLaw, clusterVol ω (0 : M.V) ≠ ⊤)
    (hA : ∀ r, 0 < A r) (h : I116Model M A)
    (hmeas : Measurable (scaleMap M.α A))
    (hrv : RegularlyVaryingAtTop (scaleMap M.α A) (2 * M.α))
    (hstar : ∀ᶠ x in atTop, 0 < Astar x)
    (hcmp : ∀ D : RVPosData (scaleMap M.α A) (2 * M.α),
      Tendsto (fun x => D.genInv x / invScaleMap M.α Astar x) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => M.tailProb n /
      (M.α / (M.betaCrit : ℝ) * Real.sqrt (2 / (Real.pi * Astar n)) *
        (1 / Real.sqrt (n : ℝ)))) atTop (𝓝 1) := by
  have hβ : 0 < (M.betaCrit : ℝ) := PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hβnn : 0 < M.betaCrit := by exact_mod_cast hβ
  have hκ : 0 < M.α / (M.betaCrit : ℝ) := div_pos M.hα hβ
  have hnePow : SwarmM1.MomentFinite M := SmxM7.momentFinite_of_subcritical M hβnn hsub
  have h116 := I116_of_model M hnePow h
  have hEpos : ∀ r : ℝ, 0 < mean (volumeLaw (M.cutProb r) (0 : M.V)) := fun r => by
    have h1 := SwarmM1.one_le_mean_volumeLaw (M.cutProb r) (0 : M.V) (by
      have hc : cutProb M r = M.cutProb r := rfl
      simpa only [pow_one, hc] using hnePow r 1)
    linarith
  have hSpos : ∀ r : ℝ, 0 < sbMean (volumeLaw (M.cutProb r) (0 : M.V)) := fun r =>
    SwarmM1.sbMean_pos_volumeLaw (M.cutProb r) (0 : M.V)
      (by simpa only [pow_one] using
        SwarmM1.integrable_pow_volumeLaw (M.cutProb r) (0 : M.V) 1 (by
          have hc : cutProb M r = M.cutProb r := rfl
          simpa only [pow_one, hc] using hnePow r 1))
      (SwarmM1.integrable_pow_volumeLaw (M.cutProb r) (0 : M.V) 2 (by
        have hc : cutProb M r = M.cutProb r := rfl
        simpa only [hc] using hnePow r 2))
      (SwarmM1.one_le_mean_volumeLaw (M.cutProb r) (0 : M.V) (by
        have hc : cutProb M r = M.cutProb r := rfl
        simpa only [pow_one, hc] using hnePow r 1))
  have hint1 : ∀ r : ℝ, Integrable (fun x : ℝ => x) (volumeLaw (M.cutProb r) (0 : M.V)) :=
    fun r => by
      simpa only [pow_one] using
        SwarmM1.integrable_pow_volumeLaw (M.cutProb r) (0 : M.V) 1 (by
          have hc : cutProb M r = M.cutProb r := rfl
          simpa only [pow_one, hc] using hnePow r 1)
  have hint2 : ∀ r : ℝ, Integrable (fun x : ℝ => x ^ 2)
      (volumeLaw (M.cutProb r) (0 : M.V)) := fun r =>
    SwarmM1.integrable_pow_volumeLaw (M.cutProb r) (0 : M.V) 2 (by
      have hc : cutProb M r = M.cutProb r := rfl
      simpa only [hc] using hnePow r 2)
  have hprob : ∀ r : ℝ, IsProbabilityMeasure
      (sizeBiasedLaw (volumeLaw (M.cutProb r) (0 : M.V))) := fun r =>
    isProbabilityMeasure_sizeBiasedLaw _ (volumeLaw_Iio_zero _ _) (hint1 r) (hEpos r)
  have hconv : Tendsto (fun r : ℝ => Measure.toProbabilityMeasure
      (sizeBiasedLaw (volumeLaw (M.cutProb r) (0 : M.V)))) atTop
      (𝓝 (Measure.toProbabilityMeasure Anchor.Qinf)) :=
    model_tendsto_Qinf_of_I116 M hA hβ hnePow h
  have hE1 := tendsto_mean_of_I116 h116
  have hψ := tendsto_sbMean_of_I116 h116 hA hκ hEpos
  obtain ⟨C, hC, hI35⟩ := SmxM7.exists_restoration_I35 M hβnn hsub hfin
  obtain ⟨A3, hA3, hA3cand, -, htail⟩ :=
    prop_I_3_2_of_restoration
      (mu := fun r => volumeLaw (M.cutProb r) (0 : M.V))
      (muinf := volumeLaw (critProb M) (0 : M.V)) (Qinf := Anchor.Qinf)
      (f := scaleMap M.α A) (a := 2) (α := M.α)
      (A1 := M.α / (M.betaCrit : ℝ)) (A2 := 1) (C := C)
      (by norm_num) M.hα hκ one_pos hC hmeas hrv
      (fun r => isProbabilityMeasure_volumeLaw (M.cutProb r) (0 : M.V))
      (fun r => volumeLaw_Iio_zero _ _) (volumeLaw_Iio_zero _ _)
      hint1 hint2 hEpos hSpos hprob Qinf_Iio_zero Anchor.Qinf_singleton_zero hconv
      hE1 (by simpa only [one_mul] using hψ) hI35
  have hA3eq : A3 = Anchor.A3chi (M.α / (M.betaCrit : ℝ)) 1 :=
    tendsto_nhds_unique hA3cand
      (tendsto_A3cand_two_Qinf (M.α / (M.betaCrit : ℝ)) 1 one_pos)
  subst A3
  obtain ⟨D, htail⟩ : ∃ D : RVPosData (scaleMap M.α A) (2 * M.α),
      Tendsto (fun x : ℝ => (volumeLaw (critProb M) (0 : M.V) (Ici x)).toReal /
        ((Anchor.A3chi (M.α / (M.betaCrit : ℝ)) 1 / Real.Gamma (1 / 2)) *
          (D.genInv x ^ M.α / x))) atTop (𝓝 1) := ⟨_, htail⟩
  have hreal := tendsto_tail_of_genInv_compare M.hα hκ D hstar (hcmp D) htail
  have hnat := hreal.comp tendsto_natCast_atTop_atTop
  refine hnat.congr' ?_
  filter_upwards with n
  simp only [Function.comp_def]
  rw [← tailProb_eq_volumeLaw M hfin n]
  rfl

end PercLib.CriticalLRP.I115Assembly

#print axioms PercLib.CriticalLRP.I115Assembly.I116rhs_pos
#print axioms PercLib.CriticalLRP.I115Assembly.ennreal_moments_of_I116Model
#print axioms PercLib.CriticalLRP.I115Assembly.model_tail_of_I116
#print axioms PercLib.CriticalLRP.I115Assembly.model_tendsto_Qinf_of_I116
#print axioms PercLib.CriticalLRP.I115Assembly.invScaleMap_pos
#print axioms PercLib.CriticalLRP.I115Assembly.invScaleMap_pos_apply
#print axioms PercLib.CriticalLRP.I115Assembly.invScaleMap_tail_factor
#print axioms PercLib.CriticalLRP.I115Assembly.I17const_pos
#print axioms PercLib.CriticalLRP.I115Assembly.I17const_one
#print axioms PercLib.CriticalLRP.I115Assembly.I17const_mul_rpow_neg_half
#print axioms PercLib.CriticalLRP.I115Assembly.tendsto_tail_factor_of_genInv_compare
#print axioms PercLib.CriticalLRP.I115Assembly.tendsto_tail_of_genInv_compare
#print axioms PercLib.CriticalLRP.I115Assembly.tendsto_mean_of_I116
#print axioms PercLib.CriticalLRP.I115Assembly.tendsto_secMoment_of_I116
#print axioms PercLib.CriticalLRP.I115Assembly.tendsto_sbMean_of_I116
#print axioms PercLib.CriticalLRP.I115Assembly.sbMoment_eq_I116
#print axioms PercLib.CriticalLRP.I115Assembly.tendsto_integral_pow_sizeBiasedLaw_of_I116
#print axioms PercLib.CriticalLRP.I115Assembly.tendsto_sizeBiasedLaw_Qinf_of_I116
#print axioms PercLib.CriticalLRP.I115Assembly.I116_of_model
