/-
Proofs for the private scalar CRT mass-mixture overlay in `Basic.lean`.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.CRTLength.MassBias.Basic

/-!
# Exact scalar mass-bias normalization

The mass integral yields the odd-factorial multiple of a Gamma law; after
normalization this is the actual production total-length probability measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.CRTLength

open MomentProblem

lemma oddFact_real_pos (k : ℕ) : 0 < (oddFact k : ℝ) := by
  have h : 0 < oddFact k := by
    rw [oddFact]
    exact Finset.prod_pos fun i _ => by omega
  exact_mod_cast h

lemma oddFact_real_ne_zero (k : ℕ) : (oddFact k : ℝ) ≠ 0 :=
  (oddFact_real_pos k).ne'

/-- The total mass of the `k`-th-power-biased `χ²₁` law is the source's
odd double factorial `(2k-1)!!`. -/
theorem massBiasedChiSquareMeasure_univ (k : ℕ) :
    massBiasedChiSquareMeasure k univ = ENNReal.ofReal (oddFact k : ℝ) := by
  rw [massBiasedChiSquareMeasure, withDensity_apply _ MeasurableSet.univ]
  simp only [setLIntegral_univ]
  have hnn : 0 ≤ᵐ[gammaMeasure (1 / 2) (1 / 2)] fun x : ℝ => x ^ k := by
    filter_upwards [gammaMeasure_one_half_ae_nonneg] with x hx
    exact pow_nonneg hx k
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_pow_gammaMeasure_one_half k) hnn,
    integral_pow_gammaMeasure_one_half]

end PercLib.CriticalLRP.CRTLength

namespace PercLib.CriticalLRP.CRTLength

lemma gammaPDFReal_chiSquare_one_of_pos {lam : ℝ} (hl : 0 < lam) :
    gammaPDFReal (1 / 2) (1 / 2) lam =
      lam ^ (-(1 : ℝ) / 2) * Real.exp (-lam / 2) / √(2 * Real.pi) := by
  rw [gammaPDFReal, ite_eq_left hl.le, Real.Gamma_one_half_eq]
  have hA : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) / √Real.pi = 1 / √(2 * Real.pi) := by
    rw [← Real.sqrt_eq_rpow]
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : √(2 : ℝ) ≠ 0 := by positivity
    have hp : √Real.pi ≠ 0 := by positivity
    field_simp
  rw [show (1 / 2 : ℝ) - 1 = -(1 : ℝ) / 2 by ring]
  rw [show -((1 / 2 : ℝ) * lam) = -lam / 2 by ring]
  calc
    (1 / 2 : ℝ) ^ (1 / 2 : ℝ) / √Real.pi *
        lam ^ (-(1 : ℝ) / 2) * Real.exp (-lam / 2) =
      ((1 / 2 : ℝ) ^ (1 / 2 : ℝ) / √Real.pi) *
        (lam ^ (-(1 : ℝ) / 2) * Real.exp (-lam / 2)) := by ring
    _ = (1 / √(2 * Real.pi)) *
        (lam ^ (-(1 : ℝ) / 2) * Real.exp (-lam / 2)) := by rw [hA]
    _ = lam ^ (-(1 : ℝ) / 2) * Real.exp (-lam / 2) / √(2 * Real.pi) := by ring

/-- For positive mass and length, the literal biased joint density is a
constant times the inverse-Gaussian kernel already evaluated in
`CRTLength.Basic`. -/
lemma massBiasedJointDensity_of_pos {k : ℕ} {lam x : ℝ}
    (hl : 0 < lam) (hx : 0 < x) :
    massBiasedJointDensity k lam x =
      (2 / (√(2 * Real.pi) * (2 : ℝ) ^ ((k : ℝ) + 1) *
        Real.Gamma ((k : ℝ) + 1)) * x ^ (2 * ((k : ℝ) + 1) - 1)) *
        sourceMixtureIntegrand x lam := by
  rw [massBiasedJointDensity, gammaPDFReal_chiSquare_one_of_pos hl]
  rw [conditionalLengthDensity, ite_eq_left ⟨hl, hx.le⟩]
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hl.le]
  unfold sourceMixtureIntegrand
  have hpow :
      (lam ^ (-(1 : ℝ) / 2) * lam ^ k) / lam ^ ((k : ℝ) + 1) =
        lam ^ (-(3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast lam k]
    rw [← Real.rpow_add hl]
    rw [← Real.rpow_sub hl]
    congr 1
    ring
  calc
    lam ^ (-(1 : ℝ) / 2) * Real.exp (-lam / 2) / √(2 * Real.pi) * lam ^ k *
        (2 / ((2 : ℝ) ^ ((k : ℝ) + 1) * lam ^ ((k : ℝ) + 1) *
          Real.Gamma ((k : ℝ) + 1)) * x ^ (2 * ((k : ℝ) + 1) - 1) *
          Real.exp (-x ^ 2 / (2 * lam))) =
      (2 / (√(2 * Real.pi) * (2 : ℝ) ^ ((k : ℝ) + 1) *
        Real.Gamma ((k : ℝ) + 1)) * x ^ (2 * ((k : ℝ) + 1) - 1)) *
        (((lam ^ (-(1 : ℝ) / 2) * lam ^ k) / lam ^ ((k : ℝ) + 1)) *
          (Real.exp (-lam / 2) * Real.exp (-x ^ 2 / (2 * lam)))) := by
            simp only [div_eq_mul_inv, mul_inv]
            ring
    _ = (2 / (√(2 * Real.pi) * (2 : ℝ) ^ ((k : ℝ) + 1) *
        Real.Gamma ((k : ℝ) + 1)) * x ^ (2 * ((k : ℝ) + 1) - 1)) *
        (lam ^ (-(3 : ℝ) / 2) *
          Real.exp (-lam / 2 - x ^ 2 / (2 * lam))) := by
            rw [hpow, ← Real.exp_add]
            congr 4
            ring

end PercLib.CriticalLRP.CRTLength

namespace PercLib.CriticalLRP.CRTLength

open MomentProblem

/-- The exact coefficient identity behind normalization of the mass-biased
mixture: `2^k * k! * (2k-1)!! = Γ(2k+1)`. -/
theorem oddFact_mul_two_pow_mul_gamma (k : ℕ) :
    (oddFact k : ℝ) * 2 ^ k * Real.Gamma ((k : ℝ) + 1) =
      Real.Gamma (2 * (k : ℝ) + 1) := by
  induction k with
  | zero => norm_num [Real.Gamma_one]
  | succ k ih =>
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      have h1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      have h2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
      rw [oddFact_succ, pow_succ]
      rw [show (((k + 1 : ℕ) : ℝ) + 1) = ((k : ℝ) + 1) + 1 by push_cast; ring]
      rw [Real.Gamma_add_one hk]
      rw [show 2 * (((k + 1 : ℕ) : ℝ)) + 1 = (2 * (k : ℝ) + 2) + 1 by
        push_cast
        ring]
      rw [Real.Gamma_add_one h2]
      rw [show 2 * (k : ℝ) + 2 = (2 * (k : ℝ) + 1) + 1 by ring]
      rw [Real.Gamma_add_one h1]
      push_cast
      linear_combination (2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) * ih

end PercLib.CriticalLRP.CRTLength

namespace PercLib.CriticalLRP.CRTLength

open MomentProblem

/-- Integration over mass gives the exact unnormalised biased length density. -/
theorem massBiasedLengthDensity_eq_unnormalized {k : ℕ} {x : ℝ} (hx : 0 < x) :
    massBiasedLengthDensity k x =
      (2 / ((2 : ℝ) ^ ((k : ℝ) + 1) * Real.Gamma ((k : ℝ) + 1))) *
        x ^ (2 * (k : ℝ)) * Real.exp (-x) := by
  unfold massBiasedLengthDensity
  rw [setIntegral_congr_fun measurableSet_Ioi fun lam hl =>
    massBiasedJointDensity_of_pos hl hx]
  have hi : (∫ lam in Ioi (0 : ℝ), sourceMixtureIntegrand x lam) =
      √(2 * Real.pi) * x⁻¹ * Real.exp (-x) := by
    unfold sourceMixtureIntegrand
    exact integral_sourceMixtureIntegrand hx
  rw [integral_const_mul, hi]
  have hsqrt : √(2 * Real.pi) ≠ 0 := by positivity
  have hconst :
      (2 / (√(2 * Real.pi) * (2 : ℝ) ^ ((k : ℝ) + 1) *
        Real.Gamma ((k : ℝ) + 1))) * √(2 * Real.pi) =
        2 / ((2 : ℝ) ^ ((k : ℝ) + 1) * Real.Gamma ((k : ℝ) + 1)) := by
    field_simp [hsqrt]
  have hxpow : x ^ (2 * ((k : ℝ) + 1) - 1) * x⁻¹ = x ^ (2 * (k : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hx]
    congr 1
    ring
  calc
    (2 / (√(2 * Real.pi) * (2 : ℝ) ^ ((k : ℝ) + 1) *
        Real.Gamma ((k : ℝ) + 1)) * x ^ (2 * ((k : ℝ) + 1) - 1)) *
        (√(2 * Real.pi) * x⁻¹ * Real.exp (-x)) =
      ((2 / (√(2 * Real.pi) * (2 : ℝ) ^ ((k : ℝ) + 1) *
        Real.Gamma ((k : ℝ) + 1))) * √(2 * Real.pi)) *
        (x ^ (2 * ((k : ℝ) + 1) - 1) * x⁻¹) * Real.exp (-x) := by ring
    _ = (2 / ((2 : ℝ) ^ ((k : ℝ) + 1) * Real.Gamma ((k : ℝ) + 1))) *
        (x ^ (2 * ((k : ℝ) + 1) - 1) * x⁻¹) * Real.exp (-x) := by rw [hconst]
    _ = (2 / ((2 : ℝ) ^ ((k : ℝ) + 1) * Real.Gamma ((k : ℝ) + 1))) *
        x ^ (2 * (k : ℝ)) * Real.exp (-x) := by rw [hxpow]

end PercLib.CriticalLRP.CRTLength

namespace PercLib.CriticalLRP.CRTLength

open MomentProblem

/-- On positive lengths, the unnormalised biased marginal density is exactly
`(2k-1)!!` times the density of `Gamma(2k+1, 1)`. -/
theorem massBiasedLengthDensity_of_pos {k : ℕ} {x : ℝ} (hx : 0 < x) :
    massBiasedLengthDensity k x =
      (oddFact k : ℝ) * gammaPDFReal (2 * (k : ℝ) + 1) 1 x := by
  rw [massBiasedLengthDensity_eq_unnormalized hx]
  rw [gammaPDFReal, ite_eq_left hx.le]
  have htwo : (2 : ℝ) ^ ((k : ℝ) + 1) = (2 : ℝ) ^ k * 2 := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, Real.rpow_one]
  have hΓ1 : Real.Gamma ((k : ℝ) + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hΓ2 : Real.Gamma (2 * (k : ℝ) + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h2pow : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hcoef :
      2 / ((2 : ℝ) ^ ((k : ℝ) + 1) * Real.Gamma ((k : ℝ) + 1)) =
        (oddFact k : ℝ) / Real.Gamma (2 * (k : ℝ) + 1) := by
    rw [htwo]
    field_simp [hΓ1, hΓ2, h2pow]
    linear_combination -oddFact_mul_two_pow_mul_gamma k
  rw [show 2 * (k : ℝ) + 1 - 1 = 2 * (k : ℝ) by ring]
  simp only [Real.one_rpow, one_mul]
  calc
    2 / ((2 : ℝ) ^ ((k : ℝ) + 1) * Real.Gamma ((k : ℝ) + 1)) *
        x ^ (2 * (k : ℝ)) * Real.exp (-x) =
      ((oddFact k : ℝ) / Real.Gamma (2 * (k : ℝ) + 1)) *
        x ^ (2 * (k : ℝ)) * Real.exp (-x) := by rw [hcoef]
    _ = (oddFact k : ℝ) *
        (1 / Real.Gamma (2 * (k : ℝ) + 1) *
          x ^ (2 * (k : ℝ)) * Real.exp (-x)) := by ring

end PercLib.CriticalLRP.CRTLength

namespace PercLib.CriticalLRP.CRTLength

open MomentProblem

lemma massBiasedLengthDensity_eq_zero_of_nonpos {k : ℕ} {x : ℝ} (hx : x ≤ 0) :
    massBiasedLengthDensity k x = 0 := by
  unfold massBiasedLengthDensity
  calc
    (∫ lam in Ioi (0 : ℝ), massBiasedJointDensity k lam x) =
        ∫ _lam in Ioi (0 : ℝ), (0 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro lam hl
      have hcond : conditionalLengthDensity k lam x = 0 := by
        rw [conditionalLengthDensity]
        split_ifs with h
        · have hx0 : x = 0 := le_antisymm hx h.2
          subst x
          have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          have he : 2 * ((k : ℝ) + 1) - 1 ≠ 0 := by linarith
          rw [Real.zero_rpow he]
          ring
        · rfl
      simp only [massBiasedJointDensity, hcond, mul_zero]
    _ = 0 := by simp

/-- Almost everywhere, the mass-biased marginal density is the exact odd
factorial multiple of the Gamma density.  The only excluded point is `x = 0`,
where the `k = 0` continuous-density representatives may differ. -/
theorem massBiasedLengthDensity_ae (k : ℕ) :
    (fun x => massBiasedLengthDensity k x) =ᵐ[volume]
      fun x => (oddFact k : ℝ) * gammaPDFReal (2 * (k : ℝ) + 1) 1 x := by
  filter_upwards [volume.ae_ne (0 : ℝ)] with x hx
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · rw [massBiasedLengthDensity_eq_zero_of_nonpos hneg.le]
    rw [gammaPDFReal, ite_eq_right (by linarith : ¬(0 : ℝ) ≤ x)]
    ring
  · exact massBiasedLengthDensity_of_pos hpos

end PercLib.CriticalLRP.CRTLength

namespace PercLib.CriticalLRP.CRTLength

open MomentProblem

/-- The actual unnormalised mass-biased scalar marginal is exactly the odd
factorial scalar multiple of the final Gamma total-length law. -/
theorem unnormalizedMassBiasedLengthMeasure_eq (k : ℕ) :
    unnormalizedMassBiasedLengthMeasure k =
      ENNReal.ofReal (oddFact k : ℝ) • crtTotalLengthMeasure (k + 1) := by
  calc
    unnormalizedMassBiasedLengthMeasure k =
        volume.withDensity (fun x => ENNReal.ofReal (massBiasedLengthDensity k x)) := rfl
    _ = volume.withDensity (fun x => ENNReal.ofReal (oddFact k : ℝ) *
        gammaPDF (2 * (((k + 1 : ℕ) : ℝ)) - 1) 1 x) := by
      apply withDensity_congr_ae
      filter_upwards [massBiasedLengthDensity_ae k] with x hx
      calc
        ENNReal.ofReal (massBiasedLengthDensity k x) =
            ENNReal.ofReal ((oddFact k : ℝ) *
              gammaPDFReal (2 * (k : ℝ) + 1) 1 x) := congrArg ENNReal.ofReal hx
        _ = ENNReal.ofReal (oddFact k : ℝ) *
            gammaPDF (2 * (((k + 1 : ℕ) : ℝ)) - 1) 1 x := by
          rw [show 2 * (((k + 1 : ℕ) : ℝ)) - 1 = 2 * (k : ℝ) + 1 by
            push_cast
            ring]
          rw [gammaPDF, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ oddFact k)]
    _ = ENNReal.ofReal (oddFact k : ℝ) •
        volume.withDensity (gammaPDF (2 * (((k + 1 : ℕ) : ℝ)) - 1) 1) := by
      change volume.withDensity (ENNReal.ofReal (oddFact k : ℝ) •
        gammaPDF (2 * (((k + 1 : ℕ) : ℝ)) - 1) 1) = _
      exact withDensity_smul _ (measurable_gammaPDFReal _ _).ennreal_ofReal
    _ = ENNReal.ofReal (oddFact k : ℝ) • crtTotalLengthMeasure (k + 1) := rfl

end PercLib.CriticalLRP.CRTLength

namespace PercLib.CriticalLRP.CRTLength

open MomentProblem

/-- Normalizing the actual mass-biased scalar marginal gives exactly the
production `Gamma(2k+1, 1)` total-length law. -/
theorem massBiasedLengthMeasure_eq_crtTotalLengthMeasure (k : ℕ) :
    massBiasedLengthMeasure k = crtTotalLengthMeasure (k + 1) := by
  have h0 : ENNReal.ofReal (oddFact k : ℝ) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (oddFact_real_pos k)
  rw [massBiasedLengthMeasure, massBiasInverseNormalizer,
    unnormalizedMassBiasedLengthMeasure_eq, smul_smul,
    ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, one_smul]

/-- The normalized scalar marginal is an actual probability law. -/
theorem isProbabilityMeasure_massBiasedLengthMeasure (k : ℕ) :
    IsProbabilityMeasure (massBiasedLengthMeasure k) := by
  rw [massBiasedLengthMeasure_eq_crtTotalLengthMeasure]
  exact ⟨crtTotalLengthMeasure_univ (Nat.succ_pos k)⟩

/-- For a source sample size `n > 0`, the bias exponent is `k = n - 1` and the
resulting shape is `2n - 1`, exactly as in I.5.24. -/
theorem massBiasedLengthMeasure_eq_crtTotalLengthMeasure_of_pos {n : ℕ}
    (hn : 0 < n) : massBiasedLengthMeasure (n - 1) = crtTotalLengthMeasure n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
  exact massBiasedLengthMeasure_eq_crtTotalLengthMeasure k

/-- The unnormalised scalar marginal has exactly the same total mass as the
explicitly `k`-th-power-biased `χ²₁` measure. -/
theorem unnormalizedLengthMeasure_univ_eq_massBias (k : ℕ) :
    unnormalizedMassBiasedLengthMeasure k univ = massBiasedChiSquareMeasure k univ := by
  have hu := congrArg (fun μ : Measure ℝ => μ univ)
    (unnormalizedMassBiasedLengthMeasure_eq k)
  rw [massBiasedChiSquareMeasure_univ]
  simpa [crtTotalLengthMeasure_univ (Nat.succ_pos k)] using hu

/-- The common total mass is `(2k-1)!!`, also equal to the `k`-th moment of the
original `χ²₁` mass law. -/
theorem unnormalizedLengthMeasure_univ (k : ℕ) :
    unnormalizedMassBiasedLengthMeasure k univ = ENNReal.ofReal (oddFact k : ℝ) := by
  rw [unnormalizedLengthMeasure_univ_eq_massBias, massBiasedChiSquareMeasure_univ]

end PercLib.CriticalLRP.CRTLength

namespace PercLib.CriticalLRP.CRTLength

open MomentProblem

/-- The mass-bias normalizer in the equivalent half-integer Gamma form
`2^k Γ(k+1/2) / √π`. -/
theorem oddFact_eq_two_pow_mul_gamma_div_sqrt_pi (k : ℕ) :
    (oddFact k : ℝ) = 2 ^ k * Real.Gamma ((k : ℝ) + 1 / 2) / √Real.pi := by
  have h := Gamma_add_half_ratio k
  rw [Real.Gamma_one_half_eq] at h
  have hp : √Real.pi ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hp, h2] at h ⊢
  linear_combination -h

end PercLib.CriticalLRP.CRTLength
