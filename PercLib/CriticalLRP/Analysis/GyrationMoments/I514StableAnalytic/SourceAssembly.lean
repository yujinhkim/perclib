/-
Integration source:
Source overlay: `.ultramath/smx9xhkmx/m2/src/`.
Integrated Lean module: `.ultramath/smx9xhkmx/m2/SourceAssembly.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Remaining source/maths inputs stay explicit at their conditional scope.
-/

module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I514StableAnalytic.Analytic
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I514Conditional.Main

/-! # Actual normalized-source stable I.5.14 analytic assembly -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open Filter Finset MeasureTheory Set PowerSeries
open scoped Topology BigOperators ENNReal NNReal PowerSeries

namespace PercLib.CriticalLRP.EvenMoment

open PercLib.CriticalLRP
open PercLib.CriticalLRP.Analysis
open PercLib.CriticalLRP.I518
open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.Orchestration.M2

noncomputable section

/-- Geometric growth of every even directional source-ball moment.  The
source-norm comparison and unit volume give the explicit bound `Bₚ ≤ Cᵖ`. -/
theorem sourceBallPow_abs_le_geometric (M : SourceModelData) (u : Fin M.d → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, |I518.SourceModelData.sourceBallPow M u p| ≤ C ^ p := by
  obtain ⟨C, hC, hCle⟩ := M.exists_directional_sq_le_srcNorm u
  refine ⟨C, hC, fun p => ?_⟩
  rw [abs_of_nonneg (I518.SourceModelData.sourceBallPow_nonneg M u p)]
  have hf : IntegrableOn (fun y : Fin M.d → ℝ => M2.dot y u ^ (2 * p))
      (DirectionalCovariance.sourceUnitBall M.S) :=
    DirectionalCovariance.integrableOn_sourceUnitBall M.S (by have hd := M.hd; omega)
      (by unfold M2.dot; fun_prop)
  have hg : IntegrableOn (fun _ : Fin M.d → ℝ => C ^ p)
      (DirectionalCovariance.sourceUnitBall M.S) :=
    DirectionalCovariance.integrableOn_sourceUnitBall M.S
      (by have hd := M.hd; omega) continuous_const
  calc
    I518.SourceModelData.sourceBallPow M u p ≤
        ∫ _y in DirectionalCovariance.sourceUnitBall M.S, C ^ p := by
      apply MeasureTheory.setIntegral_mono_on hf hg
        (DirectionalCovariance.sourceUnitBall_isClosed M.S).measurableSet
      intro y hy
      have hρ : 0 ≤ M.S.ρ y := CriticalLRPConv.src_nonneg M.S y
      have hρ1 : M.S.ρ y ≤ 1 := hy
      have hρ2 : M.S.ρ y ^ 2 ≤ 1 := by nlinarith
      have hdot : M2.dot y u ^ 2 ≤ C := by
        calc
          M2.dot y u ^ 2 ≤ C * M.S.ρ y ^ 2 := hCle y
          _ ≤ C * 1 := mul_le_mul_of_nonneg_left hρ2 hC
          _ = C := mul_one C
      rw [pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) hdot p
    _ = C ^ p := by
      change (∫ _y in {y : Fin M.d → ℝ | M.S.ρ y ≤ 1}, C ^ p) = _
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, measureReal_def,
        M.S.unitBall_volume]
      simp

/-- The reduced stable EGF and integrated source are analytic at zero and
satisfy their local inverse identity at the actual normalized source ball. -/
theorem stable_source_reduced_analytic_package (M : SourceModelData)
    (u : Fin M.d → ℝ) (hα2 : M.α < 2) :
    ∃ ρ : ℝ, 0 < ρ ∧
      AnalyticAt ℝ (fun z : ℝ => ∑' n, PowerSeries.coeff n
        (factorialSeries (remainderSeq (stableCoeff M.α
          (I518.SourceModelData.sourceBallPow M u)))) * z ^ n) 0 ∧
      AnalyticAt ℝ (fun z : ℝ => ∑' n, PowerSeries.coeff n
        (factorialSeries (integratedSourceSeq M.α
          (I518.SourceModelData.sourceBallPow M u))) * z ^ n) 0 ∧
      ∀ z : ℝ, |z| < ρ →
        (1 + ∑' n, PowerSeries.coeff n
            (factorialSeries (remainderSeq (stableCoeff M.α
              (I518.SourceModelData.sourceBallPow M u)))) * z ^ n) *
          (1 - ∑' n, PowerSeries.coeff n
            (factorialSeries (integratedSourceSeq M.α
              (I518.SourceModelData.sourceBallPow M u))) * z ^ n) = 1 := by
  obtain ⟨C, hC, hB⟩ := sourceBallPow_abs_le_geometric M u
  exact stable_reduced_analytic_package_of_bound M.hα hα2 hC
    (I514.sourceBallPow_zero M u) hB

/-- **Even-EGF form at the actual source.** Substitution `z = t²` preserves
analyticity and yields the zero-neighbourhood inverse identity.  The initial
`1 +` is the stable order-zero coefficient `A₀ = 1`, kept outside the
zero-constant-term remainder sum. -/
theorem stable_source_even_analytic_package (M : SourceModelData)
    (u : Fin M.d → ℝ) (hα2 : M.α < 2) :
    ∃ ρ : ℝ, 0 < ρ ∧
      AnalyticAt ℝ (fun t : ℝ => ∑' n,
        (remainderSeq (stableCoeff M.α (I518.SourceModelData.sourceBallPow M u)) n /
          ((2 * n).factorial : ℝ)) * (t ^ 2) ^ n) 0 ∧
      AnalyticAt ℝ (fun t : ℝ => ∑' n,
        (integratedSourceSeq M.α (I518.SourceModelData.sourceBallPow M u) n /
          ((2 * n).factorial : ℝ)) * (t ^ 2) ^ n) 0 ∧
      ∀ t : ℝ, |t ^ 2| < ρ →
        (1 + ∑' n,
            (remainderSeq (stableCoeff M.α (I518.SourceModelData.sourceBallPow M u)) n /
              ((2 * n).factorial : ℝ)) * (t ^ 2) ^ n) *
          (1 - ∑' n,
            (integratedSourceSeq M.α (I518.SourceModelData.sourceBallPow M u) n /
              ((2 * n).factorial : ℝ)) * (t ^ 2) ^ n) = 1 := by
  obtain ⟨ρ, hρ, hAa, hCa, hinv⟩ := stable_source_reduced_analytic_package M u hα2
  have hsquare : AnalyticAt ℝ (fun t : ℝ => t ^ 2) 0 := by fun_prop
  have hAe : AnalyticAt ℝ (fun t : ℝ => ∑' n, PowerSeries.coeff n
      (factorialSeries (remainderSeq (stableCoeff M.α
        (I518.SourceModelData.sourceBallPow M u)))) * (t ^ 2) ^ n) 0 := by
    simpa only [Function.comp_def, zero_pow (by omega : 2 ≠ 0)] using
      hAa.comp_of_eq (f := fun t : ℝ => t ^ 2) (x := 0) (y := 0)
        hsquare (by norm_num)
  have hCe : AnalyticAt ℝ (fun t : ℝ => ∑' n, PowerSeries.coeff n
      (factorialSeries (integratedSourceSeq M.α
        (I518.SourceModelData.sourceBallPow M u))) * (t ^ 2) ^ n) 0 := by
    simpa only [Function.comp_def, zero_pow (by omega : 2 ≠ 0)] using
      hCa.comp_of_eq (f := fun t : ℝ => t ^ 2) (x := 0) (y := 0)
        hsquare (by norm_num)
  refine ⟨ρ, hρ, ?_, ?_, ?_⟩
  · simpa only [factorialSeries_coeff] using hAe
  · simpa only [factorialSeries_coeff] using hCe
  · intro t ht
    simpa only [factorialSeries_coeff] using hinv (t ^ 2) ht

end
end PercLib.CriticalLRP.EvenMoment

#print axioms PercLib.CriticalLRP.EvenMoment.sourceBallPow_abs_le_geometric
#print axioms PercLib.CriticalLRP.EvenMoment.stable_source_reduced_analytic_package
#print axioms PercLib.CriticalLRP.EvenMoment.stable_source_even_analytic_package

namespace PercLib.CriticalLRP.EvenMoment

open PercLib.CriticalLRP
open PercLib.CriticalLRP.Analysis
open PercLib.CriticalLRP.I518
open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.Orchestration.M2

noncomputable section

/-- **Stable I.5.14 conditional source capstone for one arbitrary direction.**
For a nonzero direction this supplies positive coefficients and every moment
asymptotic, including `p = 0`.  For the zero direction it gives the exact
order-zero limit one and positive-order limits zero.  Independently, every
direction has the genuine even analytic/inverse package above.  No Gaussian
`hSecond` premise is used in the stable branch. -/
theorem stable_conditional_capstone_ac_of_HDplus (M : SourceModelData)
    (hreg : HDplus M) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) (u : Fin M.d → ℝ)
    (hα2 : M.α < 2) {f' : ℕ → ℝ → ℝ} (hf'meas : ∀ p, Measurable (f' p))
    {R : ℝ} (hR : 1 ≤ R)
    (hODE : ∀ p, 1 ≤ p → ∀ᵐ r ∂(volume.restrict (Ici R)),
      HasDerivAt (fun s => I518.SourceModelData.higherMoment M p s u) (f' p r) r)
    (hratio : ∀ p, 1 ≤ p → Tendsto (fun r => f' p r /
      I518.SourceModelData.higherODERhs M p r u) atTop (𝓝 1)) :
    ((u ≠ 0) → ∃ A : ℕ → ℝ, (∀ p, 0 < A p) ∧ ∀ p,
      Tendsto (fun r => I518.SourceModelData.higherMoment M p r u /
        (A p * r ^ (2 * p) * (M.cutMoment 1 r).toReal)) atTop (𝓝 1)) ∧
    (∃ ρ : ℝ, 0 < ρ ∧
      AnalyticAt ℝ (fun t : ℝ => ∑' n,
        (remainderSeq (stableCoeff M.α (I518.SourceModelData.sourceBallPow M u)) n /
          ((2 * n).factorial : ℝ)) * (t ^ 2) ^ n) 0 ∧
      AnalyticAt ℝ (fun t : ℝ => ∑' n,
        (integratedSourceSeq M.α (I518.SourceModelData.sourceBallPow M u) n /
          ((2 * n).factorial : ℝ)) * (t ^ 2) ^ n) 0 ∧
      ∀ t : ℝ, |t ^ 2| < ρ →
        (1 + ∑' n,
            (remainderSeq (stableCoeff M.α (I518.SourceModelData.sourceBallPow M u)) n /
              ((2 * n).factorial : ℝ)) * (t ^ 2) ^ n) *
          (1 - ∑' n,
            (integratedSourceSeq M.α (I518.SourceModelData.sourceBallPow M u) n /
              ((2 * n).factorial : ℝ)) * (t ^ 2) ^ n) = 1) ∧
    ((u = 0) →
      (Tendsto (fun r => I518.SourceModelData.higherMoment M 0 r u /
        stableScale (stableCoeff M.α (I518.SourceModelData.sourceBallPow M u))
          (fun s => (M.cutMoment 1 s).toReal) 0 r) atTop (𝓝 1)) ∧
      ∀ p, 1 ≤ p → Tendsto (fun r => I518.SourceModelData.higherMoment M p r u /
        stableScale (stableCoeff M.α (I518.SourceModelData.sourceBallPow M u))
          (fun s => (M.cutMoment 1 s).toReal) p r) atTop (𝓝 0)) := by
  refine ⟨?_, stable_source_even_analytic_package M u hα2, ?_⟩
  · intro hu
    exact I514.stable_moment_package_ac_of_HDplus M hreg hsub htop hu hα2
      hf'meas hR hODE hratio
  · intro hu
    subst u
    have hGpos := (I514.firstMoment_inputs_of_HDplus M hreg hsub htop).2.1
    refine ⟨(I514.zero_order_moment_ratios M (0 : Fin M.d → ℝ) hGpos).1, ?_⟩
    intro p hp
    exact (I514.zero_direction_positive_moment_ratios M hp).1

end
end PercLib.CriticalLRP.EvenMoment

#print axioms PercLib.CriticalLRP.EvenMoment.stable_conditional_capstone_ac_of_HDplus

namespace PercLib.CriticalLRP.EvenMoment

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I518
open PercLib.CriticalLRP.Orchestration

noncomputable section

/-- The source's full even sum, including `A₀ = 1`, is literally the reciprocal
of one minus the integrated source sum on a common zero neighbourhood. -/
theorem stable_source_even_full_inverse (M : SourceModelData)
    (u : Fin M.d → ℝ) (hα2 : M.α < 2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t : ℝ, |t ^ 2| < ρ →
      (∑' n, (stableCoeff M.α (I518.SourceModelData.sourceBallPow M u) n /
          ((2 * n).factorial : ℝ)) * (t ^ 2) ^ n) =
        (1 - ∑' n, (integratedSourceSeq M.α
          (I518.SourceModelData.sourceBallPow M u) n /
            ((2 * n).factorial : ℝ)) * (t ^ 2) ^ n)⁻¹ := by
  obtain ⟨C, hC, hB⟩ := sourceBallPow_abs_le_geometric M u
  obtain ⟨r, hr, hsums⟩ := stable_reduced_absSummable_of_bound M.hα hα2 hC
    (I514.sourceBallPow_zero M u) hB
  obtain ⟨s, hs, hinv⟩ := stable_reduced_local_inverse_of_bound M.hα hα2 hC
    (I514.sourceBallPow_zero M u) hB
  let ρ := min r s
  have hρ : 0 < ρ := lt_min hr hs
  refine ⟨ρ, hρ, fun t ht => ?_⟩
  have htr : |t ^ 2| < r := lt_of_lt_of_le ht (min_le_left _ _)
  have hts : |t ^ 2| < s := lt_of_lt_of_le ht (min_le_right _ _)
  let z : ℝ := t ^ 2
  let a : ℕ → ℝ := fun n =>
    (remainderSeq (stableCoeff M.α (I518.SourceModelData.sourceBallPow M u)) n /
      ((2 * n).factorial : ℝ)) * z ^ n
  let q : ℕ → ℝ := fun n => if n = 0 then (1 : ℝ) else 0
  have hA : Summable a := by
    have h := (hsums z htr).1.of_norm
    simpa only [a, factorialSeries_coeff] using h
  have hq : Summable q := (hasSum_ite_eq 0 (1 : ℝ)).summable
  have hdecomp : ∀ n,
      (stableCoeff M.α (I518.SourceModelData.sourceBallPow M u) n /
        ((2 * n).factorial : ℝ)) * z ^ n = a n + q n := by
    intro n
    cases n with
    | zero => simp [a, q, z, remainderSeq, stableCoeff_zero]
    | succ n => simp [a, q, remainderSeq]
  have hfull : (∑' n, (stableCoeff M.α (I518.SourceModelData.sourceBallPow M u) n /
      ((2 * n).factorial : ℝ)) * z ^ n) = 1 + ∑' n, a n := by
    calc
      (∑' n, (stableCoeff M.α (I518.SourceModelData.sourceBallPow M u) n /
        ((2 * n).factorial : ℝ)) * z ^ n) = ∑' n, (a n + q n) :=
        tsum_congr hdecomp
      _ = (∑' n, a n) + ∑' n, q n := Summable.tsum_add hA hq
      _ = 1 + ∑' n, a n := by
        have hqsum : (∑' n, q n) = 1 := by
          simpa only [q] using (tsum_ite_eq 0 (fun _ => (1 : ℝ)))
        rw [hqsum]
        ring
  have hprod := hinv z hts
  simp only [factorialSeries_coeff] at hprod
  rw [hfull]
  exact eq_inv_of_mul_eq_one_left hprod

end
end PercLib.CriticalLRP.EvenMoment

#print axioms PercLib.CriticalLRP.EvenMoment.stable_source_even_full_inverse
