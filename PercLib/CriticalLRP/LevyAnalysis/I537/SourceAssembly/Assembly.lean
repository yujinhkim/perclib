/-
Integrated from
`.ultramath/smx9u3mr3/m8/PercLib/CriticalLRP/LevyAnalysis/I537/SourceAssembly/Assembly.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Imported from the reviewed smx9u3mr3 packet; remaining source inputs stay explicit.
-/

/-
Source-shaped conditional assembly for Hutchcroft, Lemma I.5.37.
-/
module
public import PercLib.CriticalLRP.LevyAnalysis.I537.Weighted.Assembly

/-!
# Raw weighted-pushforward assembly for Lemma I.5.37

The two capstones below consume raw joint-moment convergence and factorial bounds,
not weak convergence.  They prove bounded-test limits for the original unnormalised
integrals.  The second capstone is the source's sharp-level `n = 0` reduction to the
first-weighted law; the quotient test is bounded and continuous including at zero.

No percolation model, fixed-scale internal law, or canonical excursion measure is
constructed here.  The three reference measures and their nonnegative observables
are explicitly supplied, and all normalising weighted measures are required nonzero.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction ENNReal

set_option autoImplicit false
set_option linter.style.longLine false

namespace PercLib.CriticalLRP.LevyAnalysis.I537

/-- **Conditional source assembly of I.5.37 for a positive weight `n`.**

`ρA s R`, `ρB s`, and `ρC` are the approximating, fixed-scale internal, and outer
reference measures.  `X` is the weighting observable `μ[φ]` and `Y` is the tested
observable `μ[ψ]`.  The moment hypotheses concern the actual raw joint moments
`Y^k X^n`; they are not test-function or weak-convergence assumptions.  The two
factorial bounds are exactly the fixed-`s` and outer bounds used by the source.
The conclusion applies to every bounded function continuous on `[0,∞)`, with no
global extension imposed on the source data. -/
theorem weightedPushforward_doubleLimit_of_raw_moments
    {ΩA ΩB ΩC : Type*} [MeasurableSpace ΩA] [MeasurableSpace ΩB] [MeasurableSpace ΩC]
    (ρA : ℝ → ℝ → Measure ΩA) (XA YA : ℝ → ℝ → ΩA → NNReal)
    (ρB : ℝ → Measure ΩB) (XB YB : ΩB → NNReal)
    (ρC : Measure ΩC) (XC YC : ΩC → NNReal) (n : ℕ) (_hn : 1 ≤ n)
    (hfinA : ∀ s R, ∫⁻ ω, (XA s R ω : ℝ≥0∞) ^ n ∂ρA s R ≠ ∞)
    (hfinB : ∀ s, ∫⁻ ω, (XB ω : ℝ≥0∞) ^ n ∂ρB s ≠ ∞)
    (hfinC : ∫⁻ ω, (XC ω : ℝ≥0∞) ^ n ∂ρC ≠ ∞)
    (hXA : ∀ s R, Measurable (XA s R)) (hYA : ∀ s R, Measurable (YA s R))
    (hXB : Measurable XB) (hYB : Measurable YB)
    (hXC : Measurable XC) (hYC : Measurable YC)
    (hWA : ∀ s R, weightedPushforward (ρA s R) (XA s R) (YA s R) n (hfinA s R) ≠ 0)
    (hWB : ∀ s, weightedPushforward (ρB s) XB YB n (hfinB s) ≠ 0)
    (hWC : weightedPushforward ρC XC YC n hfinC ≠ 0)
    (hintA : ∀ (s R : ℝ) (k : ℕ), Integrable (fun x : ℝ => |x| ^ k)
      (weightedPushforward (ρA s R) (XA s R) (YA s R) n (hfinA s R) : Measure ℝ))
    (hintB : ∀ (s : ℝ) (k : ℕ), Integrable (fun x : ℝ => |x| ^ k)
      (weightedPushforward (ρB s) XB YB n (hfinB s) : Measure ℝ))
    (hintC : ∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k)
      (weightedPushforward ρC XC YC n hfinC : Measure ℝ))
    (hmomInner : ∀ (s : ℝ) (k : ℕ),
      Tendsto (fun R => ∫ ω, (YA s R ω : ℝ) ^ k * (XA s R ω : ℝ) ^ n ∂ρA s R) atTop
        (𝓝 (∫ ω, (YB ω : ℝ) ^ k * (XB ω : ℝ) ^ n ∂ρB s)))
    (hmomOuter : ∀ k : ℕ,
      Tendsto (fun s => ∫ ω, (YB ω : ℝ) ^ k * (XB ω : ℝ) ^ n ∂ρB s) atTop
        (𝓝 (∫ ω, (YC ω : ℝ) ^ k * (XC ω : ℝ) ^ n ∂ρC)))
    (Cinner : ℝ → ℝ) (hCinner : ∀ s, 0 < Cinner s)
    (hfacA : ∀ (s R : ℝ) (k : ℕ),
      ∫ x : ℝ, |x| ^ k ∂(weightedPushforward (ρA s R) (XA s R) (YA s R) n (hfinA s R) : Measure ℝ) ≤
        (weightedPushforward (ρA s R) (XA s R) (YA s R) n (hfinA s R)).mass.toReal *
          (Cinner s ^ k * (k.factorial : ℝ)))
    {Couter : ℝ} (hCouter : 0 < Couter)
    (hfacB : ∀ (s : ℝ) (k : ℕ),
      ∫ x : ℝ, |x| ^ k ∂(weightedPushforward (ρB s) XB YB n (hfinB s) : Measure ℝ) ≤
        (weightedPushforward (ρB s) XB YB n (hfinB s)).mass.toReal *
          (Couter ^ k * (k.factorial : ℝ)))
    (f : ℝ → ℝ) (hfcont : ContinuousOn f (Set.Ici 0))
    (hfbdd : ∃ C, ∀ x ∈ Set.Ici 0, |f x| ≤ C) :
    (∀ s, Tendsto (fun R => ∫ ω, f (YA s R ω : ℝ) * (XA s R ω : ℝ) ^ n ∂ρA s R) atTop
      (𝓝 (∫ ω, f (YB ω : ℝ) * (XB ω : ℝ) ^ n ∂ρB s))) ∧
    Tendsto (fun s => ∫ ω, f (YB ω : ℝ) * (XB ω : ℝ) ^ n ∂ρB s) atTop
      (𝓝 (∫ ω, f (YC ω : ℝ) * (XC ω : ℝ) ^ n ∂ρC)) := by
  obtain ⟨F, hF⟩ := exists_boundedContinuousFunction_extension_of_Ici f hfcont hfbdd
  have hmomInner' : ∀ (s : ℝ) (k : ℕ),
      Tendsto (fun R => ∫ x : ℝ, x ^ k
        ∂(weightedPushforward (ρA s R) (XA s R) (YA s R) n (hfinA s R) : Measure ℝ)) atTop
        (𝓝 (∫ x : ℝ, x ^ k
          ∂(weightedPushforward (ρB s) XB YB n (hfinB s) : Measure ℝ))) := by
    intro s k
    have hA (R : ℝ) := integral_weightedPushforward (ρA s R) (XA s R) (YA s R) n (hfinA s R)
      (hXA s R) (hYA s R) (fun x : ℝ => x ^ k) (measurable_id.pow_const k)
    have hB := integral_weightedPushforward (ρB s) XB YB n (hfinB s)
      hXB hYB (fun x : ℝ => x ^ k) (measurable_id.pow_const k)
    simpa only [hA, hB] using hmomInner s k
  have hmomOuter' : ∀ k : ℕ,
      Tendsto (fun s => ∫ x : ℝ, x ^ k
        ∂(weightedPushforward (ρB s) XB YB n (hfinB s) : Measure ℝ)) atTop
        (𝓝 (∫ x : ℝ, x ^ k ∂(weightedPushforward ρC XC YC n hfinC : Measure ℝ))) := by
    intro k
    have hB (s : ℝ) := integral_weightedPushforward (ρB s) XB YB n (hfinB s)
      hXB hYB (fun x : ℝ => x ^ k) (measurable_id.pow_const k)
    have hC := integral_weightedPushforward ρC XC YC n hfinC
      hXC hYC (fun x : ℝ => x ^ k) (measurable_id.pow_const k)
    simpa only [hB, hC] using hmomOuter k
  have h := finiteMeasure_weighted_doubleLimit
    (fun s R => weightedPushforward (ρA s R) (XA s R) (YA s R) n (hfinA s R))
    (fun s => weightedPushforward (ρB s) XB YB n (hfinB s))
    (weightedPushforward ρC XC YC n hfinC) hWA hWB hWC
    (fun s R => ae_nonneg_weightedPushforward (ρA s R) (XA s R) (YA s R) n (hfinA s R) (hYA s R))
    (fun s => ae_nonneg_weightedPushforward (ρB s) XB YB n (hfinB s) hYB)
    (ae_nonneg_weightedPushforward ρC XC YC n hfinC hYC)
    hintA hintB hintC hmomInner' hmomOuter' Cinner hCinner hfacA hCouter hfacB F
  have hFiA (s R : ℝ) := integral_weightedPushforward (ρA s R) (XA s R) (YA s R) n (hfinA s R)
    (hXA s R) (hYA s R) F F.continuous.measurable
  have hFiB (s : ℝ) := integral_weightedPushforward (ρB s) XB YB n (hfinB s)
    hXB hYB F F.continuous.measurable
  have hFiC := integral_weightedPushforward ρC XC YC n hfinC
    hXC hYC F F.continuous.measurable
  simp only [hFiA, hFiB, hFiC] at h
  have hrawA (s R : ℝ) :
      (∫ ω, F (YA s R ω : ℝ) * (XA s R ω : ℝ) ^ n ∂ρA s R) =
        ∫ ω, f (YA s R ω : ℝ) * (XA s R ω : ℝ) ^ n ∂ρA s R := by
    apply integral_congr_ae
    filter_upwards with ω
    rw [hF (YA s R ω : ℝ) (YA s R ω).coe_nonneg]
  have hrawB (s : ℝ) :
      (∫ ω, F (YB ω : ℝ) * (XB ω : ℝ) ^ n ∂ρB s) =
        ∫ ω, f (YB ω : ℝ) * (XB ω : ℝ) ^ n ∂ρB s := by
    apply integral_congr_ae
    filter_upwards with ω
    rw [hF (YB ω : ℝ) (YB ω).coe_nonneg]
  have hrawC :
      (∫ ω, F (YC ω : ℝ) * (XC ω : ℝ) ^ n ∂ρC) =
        ∫ ω, f (YC ω : ℝ) * (XC ω : ℝ) ^ n ∂ρC := by
    apply integral_congr_ae
    filter_upwards with ω
    rw [hF (YC ω : ℝ) (YC ω).coe_nonneg]
  simpa only [hrawA, hrawB, hrawC] using h

/-- If the weighting test is identically zero and `n ≥ 1`, the raw source functional
vanishes.  This is the degenerate case excluded by the nonzero-normalizer hypotheses. -/
theorem integral_test_mul_weight_eq_zero_of_weight_zero
    {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (X Y : Ω → NNReal)
    (f : ℝ → ℝ) {n : ℕ} (hn : n ≠ 0) (hX : ∀ ω, X ω = 0) :
    (∫ ω, f (Y ω : ℝ) * (X ω : ℝ) ^ n ∂ρ) = 0 := by
  simp [hX, hn]

/-- If the tested observable is identically zero, the sharp-level hypothesis gives
`f 0 = 0`, so the raw source functional vanishes for every weight and every `n`.
This handles both the `n ≥ 1` degenerate case and (taking weight one) `n = 0`. -/
theorem integral_test_mul_weight_eq_zero_of_zero_test
    {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (X Y : Ω → NNReal)
    (f : ℝ → ℝ) (n : ℕ) (hY : ∀ ω, Y ω = 0)
    (hzero : ∃ ε > 0, ∀ x ∈ Set.Icc 0 ε, f x = 0) :
    (∫ ω, f (Y ω : ℝ) * (X ω : ℝ) ^ n ∂ρ) = 0 := by
  obtain ⟨ε, hε, hεf⟩ := hzero
  have hf0 : f 0 = 0 := hεf 0 ⟨le_rfl, hε.le⟩
  simp [hY, hf0]

/-- The unweighted `n = 0` specialization of the zero-test argument. -/
theorem integral_sharpLevel_eq_zero_of_zero_test
    {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (X : Ω → NNReal)
    (f : ℝ → ℝ) (hX : ∀ ω, X ω = 0)
    (hzero : ∃ ε > 0, ∀ x ∈ Set.Icc 0 ε, f x = 0) :
    (∫ ω, f (X ω : ℝ) ∂ρ) = 0 := by
  obtain ⟨ε, hε, hεf⟩ := hzero
  have hf0 : f 0 = 0 := hεf 0 ⟨le_rfl, hε.le⟩
  simp [hX, hf0]

/-- **The sharp-level `n = 0` case of I.5.37.**  The first-weighted raw moments are
`X^(k+1)`; in particular every order-zero normalising limit is part of the supplied
I.5.36-style joint-moment input.  No separate denominator theorem or weak limit is
assumed.  The bounded continuous quotient `F(x) = f(x)/x` is constructed away from
zero and satisfies `x * F x = f x` also at `x = 0`. -/
theorem sharpLevel_doubleLimit_of_firstWeighted_raw_moments
    {ΩA ΩB ΩC : Type*} [MeasurableSpace ΩA] [MeasurableSpace ΩB] [MeasurableSpace ΩC]
    (ρA : ℝ → ℝ → Measure ΩA) (XA : ℝ → ℝ → ΩA → NNReal)
    (ρB : ℝ → Measure ΩB) (XB : ΩB → NNReal)
    (ρC : Measure ΩC) (XC : ΩC → NNReal)
    (hfinA : ∀ s R, ∫⁻ ω, (XA s R ω : ℝ≥0∞) ^ 1 ∂ρA s R ≠ ∞)
    (hfinB : ∀ s, ∫⁻ ω, (XB ω : ℝ≥0∞) ^ 1 ∂ρB s ≠ ∞)
    (hfinC : ∫⁻ ω, (XC ω : ℝ≥0∞) ^ 1 ∂ρC ≠ ∞)
    (hXA : ∀ s R, Measurable (XA s R)) (hXB : Measurable XB) (hXC : Measurable XC)
    (hWA : ∀ s R, weightedPushforward (ρA s R) (XA s R) (XA s R) 1 (hfinA s R) ≠ 0)
    (hWB : ∀ s, weightedPushforward (ρB s) XB XB 1 (hfinB s) ≠ 0)
    (hWC : weightedPushforward ρC XC XC 1 hfinC ≠ 0)
    (hintA : ∀ (s R : ℝ) (k : ℕ), Integrable (fun x : ℝ => |x| ^ k)
      (weightedPushforward (ρA s R) (XA s R) (XA s R) 1 (hfinA s R) : Measure ℝ))
    (hintB : ∀ (s : ℝ) (k : ℕ), Integrable (fun x : ℝ => |x| ^ k)
      (weightedPushforward (ρB s) XB XB 1 (hfinB s) : Measure ℝ))
    (hintC : ∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k)
      (weightedPushforward ρC XC XC 1 hfinC : Measure ℝ))
    (hmomInner : ∀ (s : ℝ) (k : ℕ),
      Tendsto (fun R => ∫ ω, (XA s R ω : ℝ) ^ (k + 1) ∂ρA s R) atTop
        (𝓝 (∫ ω, (XB ω : ℝ) ^ (k + 1) ∂ρB s)))
    (hmomOuter : ∀ k : ℕ,
      Tendsto (fun s => ∫ ω, (XB ω : ℝ) ^ (k + 1) ∂ρB s) atTop
        (𝓝 (∫ ω, (XC ω : ℝ) ^ (k + 1) ∂ρC)))
    (Cinner : ℝ → ℝ) (hCinner : ∀ s, 0 < Cinner s)
    (hfacA : ∀ (s R : ℝ) (k : ℕ),
      ∫ x : ℝ, |x| ^ k ∂(weightedPushforward (ρA s R) (XA s R) (XA s R) 1 (hfinA s R) : Measure ℝ) ≤
        (weightedPushforward (ρA s R) (XA s R) (XA s R) 1 (hfinA s R)).mass.toReal *
          (Cinner s ^ k * (k.factorial : ℝ)))
    {Couter : ℝ} (hCouter : 0 < Couter)
    (hfacB : ∀ (s : ℝ) (k : ℕ),
      ∫ x : ℝ, |x| ^ k ∂(weightedPushforward (ρB s) XB XB 1 (hfinB s) : Measure ℝ) ≤
        (weightedPushforward (ρB s) XB XB 1 (hfinB s)).mass.toReal *
          (Couter ^ k * (k.factorial : ℝ)))
    (f : ℝ → ℝ) (hfcont : ContinuousOn f (Set.Ici 0))
    (hzero : ∃ ε > 0, ∀ x ∈ Set.Icc 0 ε, f x = 0)
    (hfbdd : ∃ C, ∀ x ∈ Set.Ici 0, |f x| ≤ C) :
    (∀ s, Tendsto (fun R => ∫ ω, f (XA s R ω : ℝ) ∂ρA s R) atTop
      (𝓝 (∫ ω, f (XB ω : ℝ) ∂ρB s))) ∧
    Tendsto (fun s => ∫ ω, f (XB ω : ℝ) ∂ρB s) atTop
      (𝓝 (∫ ω, f (XC ω : ℝ) ∂ρC)) := by
  obtain ⟨F, -, hF⟩ := exists_sharpLevel_test f hfcont hzero hfbdd
  have hmomInner' : ∀ (s : ℝ) (k : ℕ),
      Tendsto (fun R => ∫ x : ℝ, x ^ k
        ∂(weightedPushforward (ρA s R) (XA s R) (XA s R) 1 (hfinA s R) : Measure ℝ)) atTop
        (𝓝 (∫ x : ℝ, x ^ k
          ∂(weightedPushforward (ρB s) XB XB 1 (hfinB s) : Measure ℝ))) := by
    intro s k
    have hA (R : ℝ) := integral_weightedPushforward (ρA s R) (XA s R) (XA s R) 1 (hfinA s R)
      (hXA s R) (hXA s R) (fun x : ℝ => x ^ k) (measurable_id.pow_const k)
    have hB := integral_weightedPushforward (ρB s) XB XB 1 (hfinB s)
      hXB hXB (fun x : ℝ => x ^ k) (measurable_id.pow_const k)
    simpa only [hA, hB, pow_one, pow_succ, pow_zero, mul_one, one_mul] using hmomInner s k
  have hmomOuter' : ∀ k : ℕ,
      Tendsto (fun s => ∫ x : ℝ, x ^ k
        ∂(weightedPushforward (ρB s) XB XB 1 (hfinB s) : Measure ℝ)) atTop
        (𝓝 (∫ x : ℝ, x ^ k ∂(weightedPushforward ρC XC XC 1 hfinC : Measure ℝ))) := by
    intro k
    have hB (s : ℝ) := integral_weightedPushforward (ρB s) XB XB 1 (hfinB s)
      hXB hXB (fun x : ℝ => x ^ k) (measurable_id.pow_const k)
    have hC := integral_weightedPushforward ρC XC XC 1 hfinC
      hXC hXC (fun x : ℝ => x ^ k) (measurable_id.pow_const k)
    simpa only [hB, hC, pow_one, pow_succ, pow_zero, mul_one, one_mul] using hmomOuter k
  have h := finiteMeasure_weighted_doubleLimit
    (fun s R => weightedPushforward (ρA s R) (XA s R) (XA s R) 1 (hfinA s R))
    (fun s => weightedPushforward (ρB s) XB XB 1 (hfinB s))
    (weightedPushforward ρC XC XC 1 hfinC) hWA hWB hWC
    (fun s R => ae_nonneg_weightedPushforward (ρA s R) (XA s R) (XA s R) 1 (hfinA s R) (hXA s R))
    (fun s => ae_nonneg_weightedPushforward (ρB s) XB XB 1 (hfinB s) hXB)
    (ae_nonneg_weightedPushforward ρC XC XC 1 hfinC hXC)
    hintA hintB hintC hmomInner' hmomOuter' Cinner hCinner hfacA hCouter hfacB F
  have hrawA (s R : ℝ) :
      (∫ x : ℝ, F x ∂(weightedPushforward (ρA s R) (XA s R) (XA s R) 1 (hfinA s R) : Measure ℝ)) =
        ∫ ω, f (XA s R ω : ℝ) ∂ρA s R := by
    rw [integral_weightedPushforward (ρA s R) (XA s R) (XA s R) 1 (hfinA s R) (hXA s R) (hXA s R) F
      F.continuous.measurable]
    simp only [pow_one]
    apply integral_congr_ae
    filter_upwards with ω
    rw [mul_comm, hF (XA s R ω : ℝ) (XA s R ω).coe_nonneg]
  have hrawB (s : ℝ) :
      (∫ x : ℝ, F x ∂(weightedPushforward (ρB s) XB XB 1 (hfinB s) : Measure ℝ)) =
        ∫ ω, f (XB ω : ℝ) ∂ρB s := by
    rw [integral_weightedPushforward (ρB s) XB XB 1 (hfinB s) hXB hXB F
      F.continuous.measurable]
    simp only [pow_one]
    apply integral_congr_ae
    filter_upwards with ω
    rw [mul_comm, hF (XB ω : ℝ) (XB ω).coe_nonneg]
  have hrawC :
      (∫ x : ℝ, F x ∂(weightedPushforward ρC XC XC 1 hfinC : Measure ℝ)) =
        ∫ ω, f (XC ω : ℝ) ∂ρC := by
    rw [integral_weightedPushforward ρC XC XC 1 hfinC hXC hXC F F.continuous.measurable]
    simp only [pow_one]
    apply integral_congr_ae
    filter_upwards with ω
    rw [mul_comm, hF (XC ω : ℝ) (XC ω).coe_nonneg]
  simpa only [hrawA, hrawB, hrawC] using h

end PercLib.CriticalLRP.LevyAnalysis.I537
