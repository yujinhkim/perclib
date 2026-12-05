/-
Integrated from
`.ultramath/smx9u3mr3/m8/PercLib/CriticalLRP/LevyAnalysis/I537/SourceAssembly/RealAssembly.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Imported from the reviewed smx9u3mr3 packet; remaining source inputs stay explicit.
-/

/-
Real-observable adapter for the source-shaped I.5.37 assembly.
-/
module
public import PercLib.CriticalLRP.LevyAnalysis.I537.SourceAssembly.Assembly

/-!
# Real nonnegative observables

The source cluster pairings are real-valued.  This module transports the raw
weighted-pushforward capstone to pointwise-nonnegative real observables by using
`Real.toNNReal` only for the density constructor.  Its coercion back to `ℝ` is
proved equal to the original observable pointwise; no `ENNReal.toReal` truncation
occurs.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction ENNReal

set_option autoImplicit false
set_option linter.style.longLine false

namespace PercLib.CriticalLRP.LevyAnalysis.I537

/-- The extended-nonnegative coercion of a real nonnegative part is `ofReal`. -/
theorem coe_toNNReal_ennreal_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (x.toNNReal : ℝ≥0∞) = ENNReal.ofReal x := by
  rw [Real.toNNReal_of_nonneg hx, ← ENNReal.ofReal_eq_coe_nnreal hx]

/-- Real-observable form of `weightedPushforward_doubleLimit_of_raw_moments`.
Pointwise nonnegativity of `X` and `Y` is explicit, so the real pairings of the
source's nonnegative compactly supported continuous tests can be used directly. -/
theorem weightedPushforward_real_doubleLimit_of_raw_moments
    {ΩA ΩB ΩC : Type*} [MeasurableSpace ΩA] [MeasurableSpace ΩB] [MeasurableSpace ΩC]
    (ρA : ℝ → ℝ → Measure ΩA) (XA YA : ℝ → ℝ → ΩA → ℝ)
    (ρB : ℝ → Measure ΩB) (XB YB : ΩB → ℝ)
    (ρC : Measure ΩC) (XC YC : ΩC → ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hXA0 : ∀ s R ω, 0 ≤ XA s R ω) (hYA0 : ∀ s R ω, 0 ≤ YA s R ω)
    (hXB0 : ∀ ω, 0 ≤ XB ω) (hYB0 : ∀ ω, 0 ≤ YB ω)
    (hXC0 : ∀ ω, 0 ≤ XC ω) (hYC0 : ∀ ω, 0 ≤ YC ω)
    (hfinA : ∀ s R, ∫⁻ ω, ENNReal.ofReal ((XA s R ω) ^ n) ∂ρA s R ≠ ∞)
    (hfinB : ∀ s, ∫⁻ ω, ENNReal.ofReal ((XB ω) ^ n) ∂ρB s ≠ ∞)
    (hfinC : ∫⁻ ω, ENNReal.ofReal ((XC ω) ^ n) ∂ρC ≠ ∞)
    (hXA : ∀ s R, Measurable (XA s R)) (hYA : ∀ s R, Measurable (YA s R))
    (hXB : Measurable XB) (hYB : Measurable YB)
    (hXC : Measurable XC) (hYC : Measurable YC)
    (hWA : ∀ s R, weightedPushforward (ρA s R) (fun ω => (XA s R ω).toNNReal)
      (fun ω => (YA s R ω).toNNReal) n (by
        have h := hfinA s R
        simpa only [coe_toNNReal_ennreal_of_nonneg (hXA0 s R _), ← ENNReal.ofReal_pow (hXA0 s R _) n, ENNReal.ofReal_coe_nnreal] using h) ≠ 0)
    (hWB : ∀ s, weightedPushforward (ρB s) (fun ω => (XB ω).toNNReal)
      (fun ω => (YB ω).toNNReal) n (by
        have h := hfinB s
        simpa only [coe_toNNReal_ennreal_of_nonneg (hXB0 _), ← ENNReal.ofReal_pow (hXB0 _) n, ENNReal.ofReal_coe_nnreal] using h) ≠ 0)
    (hWC : weightedPushforward ρC (fun ω => (XC ω).toNNReal)
      (fun ω => (YC ω).toNNReal) n (by
        simpa only [coe_toNNReal_ennreal_of_nonneg (hXC0 _), ← ENNReal.ofReal_pow (hXC0 _) n, ENNReal.ofReal_coe_nnreal] using hfinC) ≠ 0)
    (hintA : ∀ (s R : ℝ) (k : ℕ), Integrable (fun x : ℝ => |x| ^ k)
      (weightedPushforward (ρA s R) (fun ω => (XA s R ω).toNNReal)
        (fun ω => (YA s R ω).toNNReal) n (by
          have h := hfinA s R
          simpa only [coe_toNNReal_ennreal_of_nonneg (hXA0 s R _), ← ENNReal.ofReal_pow (hXA0 s R _) n, ENNReal.ofReal_coe_nnreal] using h) :
        Measure ℝ))
    (hintB : ∀ (s : ℝ) (k : ℕ), Integrable (fun x : ℝ => |x| ^ k)
      (weightedPushforward (ρB s) (fun ω => (XB ω).toNNReal)
        (fun ω => (YB ω).toNNReal) n (by
          have h := hfinB s
          simpa only [coe_toNNReal_ennreal_of_nonneg (hXB0 _), ← ENNReal.ofReal_pow (hXB0 _) n, ENNReal.ofReal_coe_nnreal] using h) :
        Measure ℝ))
    (hintC : ∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k)
      (weightedPushforward ρC (fun ω => (XC ω).toNNReal)
        (fun ω => (YC ω).toNNReal) n (by
          simpa only [coe_toNNReal_ennreal_of_nonneg (hXC0 _), ← ENNReal.ofReal_pow (hXC0 _) n, ENNReal.ofReal_coe_nnreal] using hfinC) :
        Measure ℝ))
    (hmomInner : ∀ (s : ℝ) (k : ℕ),
      Tendsto (fun R => ∫ ω, (YA s R ω) ^ k * (XA s R ω) ^ n ∂ρA s R) atTop
        (𝓝 (∫ ω, (YB ω) ^ k * (XB ω) ^ n ∂ρB s)))
    (hmomOuter : ∀ k : ℕ,
      Tendsto (fun s => ∫ ω, (YB ω) ^ k * (XB ω) ^ n ∂ρB s) atTop
        (𝓝 (∫ ω, (YC ω) ^ k * (XC ω) ^ n ∂ρC)))
    (Cinner : ℝ → ℝ) (hCinner : ∀ s, 0 < Cinner s)
    (hfacA : ∀ (s R : ℝ) (k : ℕ),
      ∫ x : ℝ, |x| ^ k ∂(weightedPushforward (ρA s R) (fun ω => (XA s R ω).toNNReal)
        (fun ω => (YA s R ω).toNNReal) n (by
          have h := hfinA s R
          simpa only [coe_toNNReal_ennreal_of_nonneg (hXA0 s R _), ← ENNReal.ofReal_pow (hXA0 s R _) n, ENNReal.ofReal_coe_nnreal] using h) :
        Measure ℝ) ≤
        (weightedPushforward (ρA s R) (fun ω => (XA s R ω).toNNReal)
          (fun ω => (YA s R ω).toNNReal) n (by
            have h := hfinA s R
            simpa only [coe_toNNReal_ennreal_of_nonneg (hXA0 s R _), ← ENNReal.ofReal_pow (hXA0 s R _) n, ENNReal.ofReal_coe_nnreal] using h)).mass.toReal *
          (Cinner s ^ k * (k.factorial : ℝ)))
    {Couter : ℝ} (hCouter : 0 < Couter)
    (hfacB : ∀ (s : ℝ) (k : ℕ),
      ∫ x : ℝ, |x| ^ k ∂(weightedPushforward (ρB s) (fun ω => (XB ω).toNNReal)
        (fun ω => (YB ω).toNNReal) n (by
          have h := hfinB s
          simpa only [coe_toNNReal_ennreal_of_nonneg (hXB0 _), ← ENNReal.ofReal_pow (hXB0 _) n, ENNReal.ofReal_coe_nnreal] using h) :
        Measure ℝ) ≤
        (weightedPushforward (ρB s) (fun ω => (XB ω).toNNReal)
          (fun ω => (YB ω).toNNReal) n (by
            have h := hfinB s
            simpa only [coe_toNNReal_ennreal_of_nonneg (hXB0 _), ← ENNReal.ofReal_pow (hXB0 _) n, ENNReal.ofReal_coe_nnreal] using h)).mass.toReal *
          (Couter ^ k * (k.factorial : ℝ)))
    (f : ℝ → ℝ) (hfcont : ContinuousOn f (Set.Ici 0))
    (hfbdd : ∃ C, ∀ x ∈ Set.Ici 0, |f x| ≤ C) :
    (∀ s, Tendsto (fun R => ∫ ω, f (YA s R ω) * (XA s R ω) ^ n ∂ρA s R) atTop
      (𝓝 (∫ ω, f (YB ω) * (XB ω) ^ n ∂ρB s))) ∧
    Tendsto (fun s => ∫ ω, f (YB ω) * (XB ω) ^ n ∂ρB s) atTop
      (𝓝 (∫ ω, f (YC ω) * (XC ω) ^ n ∂ρC)) := by
  let XA' : ℝ → ℝ → ΩA → NNReal := fun s R ω => (XA s R ω).toNNReal
  let YA' : ℝ → ℝ → ΩA → NNReal := fun s R ω => (YA s R ω).toNNReal
  let XB' : ΩB → NNReal := fun ω => (XB ω).toNNReal
  let YB' : ΩB → NNReal := fun ω => (YB ω).toNNReal
  let XC' : ΩC → NNReal := fun ω => (XC ω).toNNReal
  let YC' : ΩC → NNReal := fun ω => (YC ω).toNNReal
  have hcoeXA (s R : ℝ) (ω : ΩA) : (XA' s R ω : ℝ) = XA s R ω := Real.coe_toNNReal _ (hXA0 s R ω)
  have hcoeYA (s R : ℝ) (ω : ΩA) : (YA' s R ω : ℝ) = YA s R ω := Real.coe_toNNReal _ (hYA0 s R ω)
  have hcoeXB (ω : ΩB) : (XB' ω : ℝ) = XB ω := Real.coe_toNNReal _ (hXB0 ω)
  have hcoeYB (ω : ΩB) : (YB' ω : ℝ) = YB ω := Real.coe_toNNReal _ (hYB0 ω)
  have hcoeXC (ω : ΩC) : (XC' ω : ℝ) = XC ω := Real.coe_toNNReal _ (hXC0 ω)
  have hcoeYC (ω : ΩC) : (YC' ω : ℝ) = YC ω := Real.coe_toNNReal _ (hYC0 ω)
  have hfinA' : ∀ s R, ∫⁻ ω, (XA' s R ω : ℝ≥0∞) ^ n ∂ρA s R ≠ ∞ := by
    intro s R
    simpa only [XA', coe_toNNReal_ennreal_of_nonneg (hXA0 s R _), ← ENNReal.ofReal_pow (hXA0 s R _) n, ENNReal.ofReal_coe_nnreal] using hfinA s R
  have hfinB' : ∀ s, ∫⁻ ω, (XB' ω : ℝ≥0∞) ^ n ∂ρB s ≠ ∞ := by
    intro s
    simpa only [XB', coe_toNNReal_ennreal_of_nonneg (hXB0 _), ← ENNReal.ofReal_pow (hXB0 _) n, ENNReal.ofReal_coe_nnreal] using hfinB s
  have hfinC' : ∫⁻ ω, (XC' ω : ℝ≥0∞) ^ n ∂ρC ≠ ∞ := by
    simpa only [XC', coe_toNNReal_ennreal_of_nonneg (hXC0 _), ← ENNReal.ofReal_pow (hXC0 _) n, ENNReal.ofReal_coe_nnreal] using hfinC
  have hmomInner' : ∀ (s : ℝ) (k : ℕ),
      Tendsto (fun R => ∫ ω, (YA' s R ω : ℝ) ^ k * (XA' s R ω : ℝ) ^ n ∂ρA s R) atTop
        (𝓝 (∫ ω, (YB' ω : ℝ) ^ k * (XB' ω : ℝ) ^ n ∂ρB s)) := by
    simpa only [hcoeXA, hcoeYA, hcoeXB, hcoeYB] using hmomInner
  have hmomOuter' : ∀ k : ℕ,
      Tendsto (fun s => ∫ ω, (YB' ω : ℝ) ^ k * (XB' ω : ℝ) ^ n ∂ρB s) atTop
        (𝓝 (∫ ω, (YC' ω : ℝ) ^ k * (XC' ω : ℝ) ^ n ∂ρC)) := by
    simpa only [hcoeXB, hcoeYB, hcoeXC, hcoeYC] using hmomOuter
  have h := weightedPushforward_doubleLimit_of_raw_moments ρA XA' YA' ρB XB' YB' ρC XC' YC'
    n hn hfinA' hfinB' hfinC' (fun s R => (hXA s R).real_toNNReal) (fun s R => (hYA s R).real_toNNReal)
    hXB.real_toNNReal hYB.real_toNNReal hXC.real_toNNReal hYC.real_toNNReal
    (by simpa only [XA', YA'] using hWA) (by simpa only [XB', YB'] using hWB)
    (by simpa only [XC', YC'] using hWC)
    (by simpa only [XA', YA'] using hintA) (by simpa only [XB', YB'] using hintB)
    (by simpa only [XC', YC'] using hintC) hmomInner' hmomOuter'
    Cinner hCinner (by simpa only [XA', YA'] using hfacA) hCouter
    (by simpa only [XB', YB'] using hfacB) f hfcont hfbdd
  simpa only [hcoeXA, hcoeYA, hcoeXB, hcoeYB, hcoeXC, hcoeYC] using h

end PercLib.CriticalLRP.LevyAnalysis.I537
