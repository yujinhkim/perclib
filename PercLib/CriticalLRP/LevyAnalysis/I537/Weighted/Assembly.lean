/-
Integrated from `.ultramath/smx9k2mqq/m5` after coordinator source review
and strict compilation. The genuine X^n weighted laws are PARTIAL input,
not FULL I.5.37 formalization.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.I537.Weighted.Basic

/-!
# Two-scale raw moment transfer for Lemma I.5.37

The main theorem consumes raw joint-moment limits at both scales, including
order zero, and raw uniform factorial estimates.  It proves both bounded-test
limits for the original unnormalized finite measures.  Thus no separately
postulated normalized laws, moment-ratio limits, denominator limits, or
weighted-law integral identities remain in the reduction.


The actual percolation-side joint moments, factorial estimates, and strictly
positive normalizing moments remain genuine inputs from I.5.36 and I.5.34.
This module is therefore PARTIAL support for I.5.37, not a FULL promotion.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction ENNReal

set_option autoImplicit false
set_option linter.style.longLine false

namespace PercLib.CriticalLRP.LevyAnalysis.I537

/-- Raw moment convergence and raw factorial bounds suffice for the two-scale
bounded-test convergence of the unnormalized weighted measures. -/
theorem finiteMeasure_weighted_doubleLimit
    (W : ℝ → ℝ → FiniteMeasure ℝ) (V : ℝ → FiniteMeasure ℝ) (L : FiniteMeasure ℝ)
    (hW : ∀ s R, W s R ≠ 0) (hV : ∀ s, V s ≠ 0) (hL : L ≠ 0)
    (hsupW : ∀ s R, ∀ᵐ x ∂(W s R : Measure ℝ), 0 ≤ x)
    (hsupV : ∀ s, ∀ᵐ x ∂(V s : Measure ℝ), 0 ≤ x)
    (hsupL : ∀ᵐ x ∂(L : Measure ℝ), 0 ≤ x)
    (hintW : ∀ (s R : ℝ) (k : ℕ),
      Integrable (fun x : ℝ => |x| ^ k) (W s R : Measure ℝ))
    (hintV : ∀ (s : ℝ) (k : ℕ),
      Integrable (fun x : ℝ => |x| ^ k) (V s : Measure ℝ))
    (hintL : ∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k) (L : Measure ℝ))
    (hmomInner : ∀ (s : ℝ) (k : ℕ),
      Tendsto (fun R => ∫ x : ℝ, x ^ k ∂(W s R : Measure ℝ)) atTop
        (𝓝 (∫ x : ℝ, x ^ k ∂(V s : Measure ℝ))))
    (hmomOuter : ∀ k : ℕ,
      Tendsto (fun s => ∫ x : ℝ, x ^ k ∂(V s : Measure ℝ)) atTop
        (𝓝 (∫ x : ℝ, x ^ k ∂(L : Measure ℝ))))
    (Cinner : ℝ → ℝ) (hCinner : ∀ s, 0 < Cinner s)
    (hfacW : ∀ (s R : ℝ) (k : ℕ), ∫ x : ℝ, |x| ^ k ∂(W s R : Measure ℝ) ≤
      (W s R).mass.toReal * (Cinner s ^ k * (k.factorial : ℝ)))
    {Couter : ℝ} (hCouter : 0 < Couter)
    (hfacV : ∀ (s : ℝ) (k : ℕ), ∫ x : ℝ, |x| ^ k ∂(V s : Measure ℝ) ≤
      (V s).mass.toReal * (Couter ^ k * (k.factorial : ℝ)))
    (f : ℝ →ᵇ ℝ) :
    (∀ s, Tendsto (fun R => ∫ x : ℝ, f x ∂(W s R : Measure ℝ)) atTop
      (𝓝 (∫ x : ℝ, f x ∂(V s : Measure ℝ)))) ∧
    Tendsto (fun s => ∫ x : ℝ, f x ∂(V s : Measure ℝ)) atTop
      (𝓝 (∫ x : ℝ, f x ∂(L : Measure ℝ))) := by
  have hDinner : ∀ s, Tendsto (fun R => (W s R).mass.toReal) atTop
      (𝓝 ((V s).mass.toReal)) := by
    intro s
    simpa only [mass_toReal_eq_integral_pow_zero] using hmomInner s 0
  have hDouter : Tendsto (fun s => (V s).mass.toReal) atTop (𝓝 (L.mass.toReal)) := by
    simpa only [mass_toReal_eq_integral_pow_zero] using hmomOuter 0
  have hmomInner' : ∀ (s : ℝ) (k : ℕ),
      Tendsto (fun R => ∫ x : ℝ, x ^ k ∂((W s R).normalize : Measure ℝ)) atTop
        (𝓝 (∫ x : ℝ, x ^ k ∂((V s).normalize : Measure ℝ))) := by
    intro s k
    have hratio := (hmomInner s k).div (hDinner s)
      (mass_toReal_pos_of_nonzero (hV s)).ne'
    have heq : (fun R => ∫ x : ℝ, x ^ k ∂((W s R).normalize : Measure ℝ)) =
        (fun R => (∫ x : ℝ, x ^ k ∂(W s R : Measure ℝ)) / (W s R).mass.toReal) := by
      funext R
      exact integral_pow_normalize_eq_div (hW s R) k
    rw [heq, integral_pow_normalize_eq_div (hV s) k]
    exact hratio
  have hmomOuter' : ∀ k : ℕ,
      Tendsto (fun s => ∫ x : ℝ, x ^ k ∂((V s).normalize : Measure ℝ)) atTop
        (𝓝 (∫ x : ℝ, x ^ k ∂(L.normalize : Measure ℝ))) := by
    intro k
    have hratio := (hmomOuter k).div hDouter (mass_toReal_pos_of_nonzero hL).ne'
    have heq : (fun s => ∫ x : ℝ, x ^ k ∂((V s).normalize : Measure ℝ)) =
        (fun s => (∫ x : ℝ, x ^ k ∂(V s : Measure ℝ)) / (V s).mass.toReal) := by
      funext s
      exact integral_pow_normalize_eq_div (hV s) k
    rw [heq, integral_pow_normalize_eq_div hL k]
    exact hratio
  have hfacW' : ∀ (s R : ℝ) (k : ℕ),
      ∫ x : ℝ, |x| ^ k ∂((W s R).normalize : Measure ℝ) ≤
        Cinner s ^ k * (k.factorial : ℝ) := by
    intro s R k
    have hid := integral_eq_mass_toReal_mul_integral_normalize (W s R) (fun x => |x| ^ k)
    have hb := hfacW s R k
    have hm := mass_toReal_pos_of_nonzero (hW s R)
    nlinarith
  have hfacV' : ∀ (s : ℝ) (k : ℕ),
      ∫ x : ℝ, |x| ^ k ∂((V s).normalize : Measure ℝ) ≤
        Couter ^ k * (k.factorial : ℝ) := by
    intro s k
    have hid := integral_eq_mass_toReal_mul_integral_normalize (V s) (fun x => |x| ^ k)
    have hb := hfacV s k
    have hm := mass_toReal_pos_of_nonzero (hV s)
    nlinarith
  have h := weighted_doubleLimit_of_moment_tendsto_of_factorial
    (fun s R => (W s R).normalize) (fun s => (V s).normalize) L.normalize
    (fun s R => (W s R).mass.toReal) (fun s => (V s).mass.toReal) L.mass.toReal
    (fun s R => ae_nonneg_normalize (hW s R) (hsupW s R))
    (fun s => ae_nonneg_normalize (hV s) (hsupV s))
    (ae_nonneg_normalize hL hsupL)
    (fun s R k => integrable_normalize (hW s R) (hintW s R k))
    (fun s k => integrable_normalize (hV s) (hintV s k))
    (fun k => integrable_normalize hL (hintL k))
    hmomInner' hmomOuter' Cinner hCinner hfacW' hCouter hfacV'
    hDinner hDouter f
  constructor
  · intro s
    have heqW : (fun R => ∫ x : ℝ, f x ∂(W s R : Measure ℝ)) =
        (fun R => (W s R).mass.toReal *
          ∫ x : ℝ, f x ∂((W s R).normalize : Measure ℝ)) := by
      funext R
      exact integral_eq_mass_toReal_mul_integral_normalize (W s R) f
    rw [heqW, integral_eq_mass_toReal_mul_integral_normalize (V s) f]
    exact h.1 s
  · have heqV : (fun s => ∫ x : ℝ, f x ∂(V s : Measure ℝ)) =
        (fun s => (V s).mass.toReal *
          ∫ x : ℝ, f x ∂((V s).normalize : Measure ℝ)) := by
      funext s
      exact integral_eq_mass_toReal_mul_integral_normalize (V s) f
    rw [heqV, integral_eq_mass_toReal_mul_integral_normalize L f]
    exact h.2

end PercLib.CriticalLRP.LevyAnalysis.I537

open MeasureTheory Filter
open scoped ENNReal

namespace PercLib.CriticalLRP.LevyAnalysis.I537

/-- The sharp-level `n = 0` functional is exactly the first-weighted integral of
its bounded continuous quotient test, with no discarded atom at zero. -/
theorem exists_sharpLevel_weightedPushforward_integral {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) (X : Ω → NNReal)
    (hfin : ∫⁻ ω, (X ω : ℝ≥0∞) ^ 1 ∂ρ ≠ ∞) (hX : Measurable X)
    (f : ℝ → ℝ) (hfcont : ContinuousOn f (Set.Ici 0))
    (hzero : ∃ ε > 0, ∀ x ∈ Set.Icc 0 ε, f x = 0)
    (hbdd : ∃ C, ∀ x ∈ Set.Ici 0, |f x| ≤ C) :
    ∃ F : ℝ →ᵇ ℝ,
      ∫ x, F x ∂(weightedPushforward ρ X X 1 hfin : Measure ℝ) =
        ∫ ω, f (X ω : ℝ) ∂ρ := by
  obtain ⟨F, -, hF⟩ := exists_sharpLevel_test f hfcont hzero hbdd
  refine ⟨F, ?_⟩
  rw [integral_weightedPushforward ρ X X 1 hfin hX hX F F.continuous.measurable]
  simp only [pow_one]
  apply integral_congr_ae
  filter_upwards with ω
  rw [mul_comm, hF (X ω : ℝ) (X ω).coe_nonneg]
end PercLib.CriticalLRP.LevyAnalysis.I537

end
