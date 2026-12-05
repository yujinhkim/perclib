/-
Integrated from member packet `smx9gn1vj/m5` after coordinator source review
and independent strict compilation. The full member-relative source mapping is
retained in this batch's integration documentation. This is PARTIAL support,
not a FULL numbered-row promotion.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.I537.Basic
public import PercLib.CriticalLRP.LevyAnalysis.I536.Assembly

/-!
# Iterated bounded-test limits for Lemma I.5.37

The weighted law in the proof of I.5.37 has density `x^n` with respect to the
cluster law, normalized by the corresponding `n`-th moment.  This module does
not construct that percolation law.  Instead, starting with its probability
measures and their joint-moment ratios, it proves the complete analytic
moment-to-iterated-limit transfer for bounded continuous tests.

The inner and outer factorial constants are allowed to differ: at fixed `s`
the source uses the locally integrable kernel `κ_s`, whereas the outer limit
uses the canonical kernel.  In particular no uniform-in-`s` bound for the fixed
scale laws is silently inferred from their individual bounds.  A separate
uniform bound on the inner limit laws is stated explicitly where it is needed
for the outer limit.

The final theorem packages the sharp-level division `f(x) = x F(x)` used for
`n = 0`.  The percolation construction of the weighted laws and the canonical
excursion-measure identities remain outside this analytic component.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction

namespace PercLib.CriticalLRP.LevyAnalysis.I537

/-- **Moment convergence gives both iterated weighted-test limits.**  Here
`Q s R` is the normalized `x^n`-weighted law, `ν s` is its internal limit and
`νlim` is its outer limit.  The scalar `D s R` is the unnormalized denominator,
with internal and outer limits `E s` and `Dlim`.  Multiplying by these scalars
therefore returns the unnormalized functionals occurring in I.5.37.

No weak-convergence statement is assumed: both are proved from moment
convergence and factorial bounds.  The two conclusions include all internal
limits as well as the outer limit. -/
theorem weighted_doubleLimit_of_moment_tendsto_of_factorial
    (Q : ℝ → ℝ → ProbabilityMeasure ℝ) (ν : ℝ → ProbabilityMeasure ℝ)
    (νlim : ProbabilityMeasure ℝ) (D : ℝ → ℝ → ℝ) (E : ℝ → ℝ) (Dlim : ℝ)
    (hsupQ : ∀ s r, ∀ᵐ x ∂(Q s r : Measure ℝ), 0 ≤ x)
    (hsupν : ∀ s, ∀ᵐ x ∂(ν s : Measure ℝ), 0 ≤ x)
    (hsupνlim : ∀ᵐ x ∂(νlim : Measure ℝ), 0 ≤ x)
    (hintQ : ∀ (s r : ℝ) (k : ℕ),
      Integrable (fun x : ℝ => |x| ^ k) (Q s r : Measure ℝ))
    (hintν : ∀ (s : ℝ) (k : ℕ),
      Integrable (fun x : ℝ => |x| ^ k) (ν s : Measure ℝ))
    (hintνlim : ∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k) (νlim : Measure ℝ))
    (hmomInner : ∀ (s : ℝ) (k : ℕ),
      Tendsto (fun r => ∫ x : ℝ, x ^ k ∂(Q s r : Measure ℝ)) atTop
        (𝓝 (∫ x : ℝ, x ^ k ∂(ν s : Measure ℝ))))
    (hmomOuter : ∀ k : ℕ,
      Tendsto (fun s => ∫ x : ℝ, x ^ k ∂(ν s : Measure ℝ)) atTop
        (𝓝 (∫ x : ℝ, x ^ k ∂(νlim : Measure ℝ))))
    (Cinner : ℝ → ℝ) (hCinner : ∀ s, 0 < Cinner s)
    (hfacQ : ∀ (s r : ℝ) (k : ℕ), ∫ x : ℝ, |x| ^ k ∂(Q s r : Measure ℝ) ≤
      Cinner s ^ k * (k.factorial : ℝ))
    {Couter : ℝ} (hCouter : 0 < Couter)
    (hfacνOuter : ∀ (s : ℝ) (k : ℕ), ∫ x : ℝ, |x| ^ k ∂(ν s : Measure ℝ) ≤
      Couter ^ k * (k.factorial : ℝ))
    (hDinner : ∀ s, Tendsto (fun r => D s r) atTop (𝓝 (E s)))
    (hDouter : Tendsto E atTop (𝓝 Dlim)) (f : ℝ →ᵇ ℝ) :
    (∀ s, Tendsto (fun r => D s r * ∫ x : ℝ, f x ∂(Q s r : Measure ℝ)) atTop
      (𝓝 (E s * ∫ x : ℝ, f x ∂(ν s : Measure ℝ)))) ∧
    Tendsto (fun s => E s * ∫ x : ℝ, f x ∂(ν s : Measure ℝ)) atTop
      (𝓝 (Dlim * ∫ x : ℝ, f x ∂(νlim : Measure ℝ))) := by
  have hweakInner : ∀ s, Tendsto (Q s) atTop (𝓝 (ν s)) := by
    intro s
    exact tendsto_probabilityMeasure_real_of_moment_tendsto_of_factorial
      (Q s) (ν s) (hsupQ s) (hsupν s) (hintQ s) (hintν s) (hmomInner s)
      (hCinner s) (hfacQ s)
  have hweakOuter : Tendsto ν atTop (𝓝 νlim) :=
    tendsto_probabilityMeasure_real_of_moment_tendsto_of_factorial
      ν νlim hsupν hsupνlim hintν hintνlim hmomOuter hCouter hfacνOuter
  constructor
  · intro s
    exact (hDinner s).mul
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hweakInner s) f)
  · exact hDouter.mul
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweakOuter f)

/-- **Sharp-level bounded test for the `n = 0` case.**  If `f` is bounded and
continuous on `[0,∞)` and vanishes on an interval `[0,ε]`, there is a globally
bounded continuous test `F` satisfying `f(x) = x F(x)` for every `x ≥ 0`.
Away from zero this is exactly `F(x) = f(x) / x`.  Thus the `n = 0` functional
is the `x`-weighted functional of a bounded continuous test, with no special
convention or discarded atom at zero. -/
theorem exists_sharpLevel_test (f : ℝ → ℝ)
    (hfcont : ContinuousOn f (Set.Ici 0))
    (hzero : ∃ ε > 0, ∀ x ∈ Set.Icc 0 ε, f x = 0)
    (hbdd : ∃ C, ∀ x ∈ Set.Ici 0, |f x| ≤ C) :
    ∃ F : ℝ →ᵇ ℝ,
      (∀ x ∈ Set.Ici 0, x ≠ 0 → F x = f x / x) ∧
      (∀ x ∈ Set.Ici 0, x * F x = f x) := by
  obtain ⟨g, hgcont, hgdiv, hgbdd⟩ :=
    UltraM6.exists_continuousOn_div_of_support_away f hfcont hzero hbdd
  obtain ⟨F, hF⟩ := exists_boundedContinuousFunction_extension_of_Ici g hgcont hgbdd
  obtain ⟨ε, hε, hεf⟩ := hzero
  have hf0 : f 0 = 0 := hεf 0 ⟨le_rfl, hε.le⟩
  refine ⟨F, ?_, ?_⟩
  · intro x hx hx0
    rw [hF x hx, hgdiv x hx hx0]
  · intro x hx
    by_cases hx0 : x = 0
    · subst x
      simp [hf0]
    · calc
        x * F x = x * (f x / x) := by rw [hF x hx, hgdiv x hx hx0]
        _ = f x := by field_simp

end PercLib.CriticalLRP.LevyAnalysis.I537
