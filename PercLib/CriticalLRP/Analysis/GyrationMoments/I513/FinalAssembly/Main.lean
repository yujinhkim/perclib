module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57Uniform.Tail

/-!
# Conditional corrected final assembly for Lemma I.5.13

The source's displayed second coefficient has a normalization misprint: the raw
calculation gives `r^(α+1)`, not `r`.  This module uses the already corrected
`sourceLeading`.  It retains both coefficient defects as logarithmic errors and
uses the static source display `DirectionalGyrationLower` only to absorb the
proved five-arm remainder.  No squared-logarithm rate is asserted for either
coefficient defect.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public section

noncomputable section

open MeasureTheory Measure Finset Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators Asymptotics

namespace PercLib.CriticalLRP.Orchestration.I513.FinalAssembly

open PercLib.CriticalLRP Orchestration
open PercLib.CriticalLRP.I57Uniform
open PercLib.CriticalLRP.Orchestration.I513.CoefficientAssembly

/-- The zero function is a logarithmic error.  This elementary lemma lets the
zero direction be included without manufacturing a directional lower bound. -/
theorem isLogErrorFunction_zero :
    Analysis.IsLogErrorFunction (fun _ : ℝ => (0 : ℝ)) := by
  simpa using Analysis.isLogErrorFunction_const_mul
    I57Uniform.isLogErrorFunction_log_rpow_neg_two 0

/-- **Corrected I.5.13, nonzero direction, eventual normalized form.**  The
error is logarithmically integrable and tends to zero.  Its second leading
summand is `sourceLeading`'s corrected `(α²/βc) r^(α+1) ∫_B〈y,u〉²` term. -/
theorem exists_i513_multiplicative_logError_of_ne_zero (M : SourceModelData)
    (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    {u : Fin M.d → ℝ} (hu : u ≠ 0) (hLower : DirectionalGyrationLower M u) :
    ∃ K : ℝ, 0 ≤ K ∧
      Analysis.IsLogErrorFunction (fun r =>
        |firstCoefficientError M r| + |secondCoefficientError M u r| +
          K * (Real.log r) ^ (-2 : ℝ)) ∧ ∀ᶠ r : ℝ in atTop,
      |(M.betaCrit : ℝ) * |deriv M.K r| * fourTermBracket M u r -
        sourceLeading M u r| ≤
          (|firstCoefficientError M r| + |secondCoefficientError M u r| +
            K * (Real.log r) ^ (-2 : ℝ)) * sourceLeading M u r := by
  exact I57Uniform.exists_hd_sourceLeading_log_bound M hreg hsub htop hu hLower

/-- Corrected eventual normalized I.5.13 for every direction.  The only static
external comparison is the source's directional-versus-radial second-moment
display for nonzero directions; `u=0` is proved by direct simplification. -/
theorem exists_i513_multiplicative_logError (M : SourceModelData)
    (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hLower : ∀ {u : Fin M.d → ℝ}, u ≠ 0 → DirectionalGyrationLower M u)
    (u : Fin M.d → ℝ) :
    ∃ ε : ℝ → ℝ, Analysis.IsLogErrorFunction ε ∧ ∀ᶠ r : ℝ in atTop,
      |(M.betaCrit : ℝ) * |deriv M.K r| * fourTermBracket M u r -
        sourceLeading M u r| ≤ ε r * sourceLeading M u r := by
  by_cases hu : u = 0
  · subst u
    obtain ⟨C, D, _hC, _hD, hbound⟩ :=
      CoefficientAssembly.SourceModelData.exists_sourceLeading_explicit_error
        M hreg hsub htop (0 : Fin M.d → ℝ)
    refine ⟨fun _ => 0, isLogErrorFunction_zero, ?_⟩
    filter_upwards [hbound] with r hr
    have hF : (M2.displacementMoment M 1 r (0 : Fin M.d → ℝ)).toReal = 0 := by
      rw [M2.displacementMoment_eq_tsum]
      simp [M2.dot]
    simpa [sourceLeading, hF, M2.DirectionalCovariance.sourceBallMoment,
      M2.dot, I58.uNormSq] using hr
  · obtain ⟨K, _hK, hε, hbound⟩ := exists_i513_multiplicative_logError_of_ne_zero
      M hreg hsub htop hu (hLower hu)
    exact ⟨fun r => |firstCoefficientError M r| + |secondCoefficientError M u r| +
      K * (Real.log r) ^ (-2 : ℝ), hε, hbound⟩

/-- **Corrected compact-tail a.e. derivative form of I.5.13**, for a nonzero
fixed direction and arbitrary finite vertex/edge exhaustions.  Differentiability
is genuine almost-everywhere differentiability, not differentiation at every
attained cutoff corner. -/
theorem exists_compact_tail_ae_hasDerivAt_i513_multiplicative_of_ne_zero
    (M : SourceModelData)
    (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (A : ℕ → Finset M.V) (hAmono : Monotone A) (hA : ∀ x : M.V, ∃ n, x ∈ A n)
    (S : ℕ → Finset (Sym2 M.V)) (hSmono : Monotone S)
    (hS : ∀ e : Sym2 M.V, ∃ n, e ∈ S n)
    {u : Fin M.d → ℝ} (hu : u ≠ 0) (hLower : DirectionalGyrationLower M u) :
    ∃ R K : ℝ, 1 ≤ R ∧ 0 ≤ K ∧
      Analysis.IsLogErrorFunction (fun r =>
        |firstCoefficientError M r| + |secondCoefficientError M u r| +
          K * (Real.log r) ^ (-2 : ℝ)) ∧
      ∀ {I : Set ℝ} {a b c : ℝ}, (∀ r ∈ I, R ≤ r) →
      (∀ r ∈ I, r ≤ c) → Set.uIcc a b ⊆ I → a ≤ b → b < c →
      ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo a b →
        HasDerivAt (fun r => (M2.displacementMoment M 1 r u).toReal)
          ((M.betaCrit : ℝ) * |deriv M.K x| * fourTermBracket M u x) x ∧
        |deriv (fun r => (M2.displacementMoment M 1 r u).toReal) x -
          sourceLeading M u x| ≤
            (|firstCoefficientError M x| + |secondCoefficientError M u x| +
              K * (Real.log x) ^ (-2 : ℝ)) * sourceLeading M u x := by
  obtain ⟨K, hK, hε, hbound⟩ :=
    I57Uniform.exists_hd_sourceLeading_log_bound M hreg hsub htop hu hLower
  obtain ⟨N, hN⟩ := eventually_atTop.1 hbound
  obtain ⟨R₀, C, hR₀, _hC, hold⟩ :=
    LogErrorCorrection.SourceModelData.exists_compact_tail_ae_hasDerivAt_multiplicativeLeading
      M hreg hsub htop A hAmono hA S hSmono hS u
  let R : ℝ := max R₀ N
  have hR : 1 ≤ R := hR₀.trans (le_max_left _ _)
  refine ⟨R, K, hR, hK, hε, ?_⟩
  intro I a b c hRI hIc hsubI hab hbc
  have hRI₀ : ∀ r ∈ I, R₀ ≤ r := by
    intro r hr
    exact (le_max_left R₀ N).trans (hRI r hr)
  filter_upwards [hold hRI₀ hIc hsubI hab hbc] with x hx
  intro hxab
  have hxI : x ∈ I := hsubI (Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hxab))
  have hxN : N ≤ x := (le_max_right R₀ N).trans (hRI x hxI)
  have hder := (hx hxab).1
  refine ⟨hder, ?_⟩
  rw [hder.deriv]
  exact hN x hxN

/-- Quantifier-complete corrected derivative assembly for every fixed direction.
The directional lower input is restricted to nonzero directions and is exactly
the static source display, not an ODE or asymptotic target hypothesis. -/
theorem exists_compact_tail_ae_hasDerivAt_i513_multiplicative
    (M : SourceModelData)
    (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hLower : ∀ {u : Fin M.d → ℝ}, u ≠ 0 → DirectionalGyrationLower M u)
    (A : ℕ → Finset M.V) (hAmono : Monotone A) (hA : ∀ x : M.V, ∃ n, x ∈ A n)
    (S : ℕ → Finset (Sym2 M.V)) (hSmono : Monotone S)
    (hS : ∀ e : Sym2 M.V, ∃ n, e ∈ S n) (u : Fin M.d → ℝ) :
    ∃ R : ℝ, ∃ ε : ℝ → ℝ, 1 ≤ R ∧ Analysis.IsLogErrorFunction ε ∧
      ∀ {I : Set ℝ} {a b c : ℝ}, (∀ r ∈ I, R ≤ r) →
      (∀ r ∈ I, r ≤ c) → Set.uIcc a b ⊆ I → a ≤ b → b < c →
      ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo a b →
        HasDerivAt (fun r => (M2.displacementMoment M 1 r u).toReal)
          ((M.betaCrit : ℝ) * |deriv M.K x| * fourTermBracket M u x) x ∧
        |deriv (fun r => (M2.displacementMoment M 1 r u).toReal) x -
          sourceLeading M u x| ≤ ε x * sourceLeading M u x := by
  by_cases hu : u = 0
  · subst u
    obtain ⟨R, C, D, hR, _hC, _hD, hold⟩ :=
      CoefficientAssembly.SourceModelData.exists_compact_tail_ae_hasDerivAt_sourceError
        M hreg hsub htop A hAmono hA S hSmono hS (0 : Fin M.d → ℝ)
    refine ⟨R, fun _ => 0, hR, isLogErrorFunction_zero, ?_⟩
    intro I a b c hRI hIc hsubI hab hbc
    filter_upwards [hold hRI hIc hsubI hab hbc] with x hx
    intro hxab
    have hder := (hx hxab).1
    refine ⟨hder, ?_⟩
    have hF : (M2.displacementMoment M 1 x (0 : Fin M.d → ℝ)).toReal = 0 := by
      rw [M2.displacementMoment_eq_tsum]
      simp [M2.dot]
    simpa [sourceLeading, hF, M2.DirectionalCovariance.sourceBallMoment,
      M2.dot, sourceError, I58.uNormSq] using (hx hxab).2
  · obtain ⟨R, K, hR, _hK, hε, hderiv⟩ :=
      exists_compact_tail_ae_hasDerivAt_i513_multiplicative_of_ne_zero
        M hreg hsub htop A hAmono hA S hSmono hS hu (hLower hu)
    exact ⟨R, fun r => |firstCoefficientError M r| + |secondCoefficientError M u r| +
      K * (Real.log r) ^ (-2 : ℝ), hR, hε, hderiv⟩

end PercLib.CriticalLRP.Orchestration.I513.FinalAssembly

end
