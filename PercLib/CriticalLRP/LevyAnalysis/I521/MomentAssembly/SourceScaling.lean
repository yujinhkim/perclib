module

public import PercLib.CriticalLRP.LevyAnalysis.I521.MomentAssembly.SourceAssembly

/-! # Exact passage from unscaled I.5.44 moments to the scaled I.5.21 statement -/

set_option autoImplicit false
set_option linter.style.longLine false

@[expose] public section

noncomputable section

attribute [local instance] Classical.propDecidable

open MeasureTheory Filter Finset
open scoped BigOperators Topology

namespace PercLib.CriticalLRP.I521

open PercLib.CriticalLRP
open PercLib.CriticalLRP.Orchestration

/-- Homogeneity of a multiset monomial, including degree zero. -/
theorem continuumMonomialEval_smul {d : ℕ} (P : Monomial d) (c : ℝ)
    (x : Fin d → ℝ) :
    continuumMonomialEval P (fun j => c * x j) = c ^ P.card * continuumMonomialEval P x := by
  induction P using Multiset.induction_on with
  | empty => simp [continuumMonomialEval]
  | @cons u P ih =>
      simp only [continuumMonomialEval, Multiset.map_cons, Multiset.prod_cons,
        Multiset.card_cons] at *
      have hu : (∑ j, u j * (c * x j)) = c * ∑ j, u j * x j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hu, ih, pow_succ]
      ring

/-- The exact signed tuple-sum homogeneity, before expectation. -/
theorem scaledClusterMonomial_homogeneous (M : SourceModelData)
    {ι : Type} [Fintype ι] (σ : ℝ) (P : ι → Monomial M.d) (ω : Config M.V) :
    scaledClusterMonomial M σ P ω =
      (1 / σ) ^ (∑ i, (P i).card) * scaledClusterMonomial M 1 P ω := by
  classical
  unfold scaledClusterMonomial
  simp only [div_one]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro x
  have heval (i : ι) : continuumMonomialEval (P i) (fun j => (x i j : ℝ) / σ) =
      (1 / σ) ^ (P i).card * continuumMonomialEval (P i) (fun j => (x i j : ℝ)) := by
    have h := continuumMonomialEval_smul (P i) (1 / σ) (fun j => (x i j : ℝ))
    convert h using 1
    apply congrArg (continuumMonomialEval (P i))
    funext j
    ring
  simp_rw [heval]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

/-- The same homogeneity after integration against the actual cutoff law. No
integrability premise is needed for multiplication by a fixed real constant. -/
theorem sourceMonomialMoment_homogeneous (M : SourceModelData)
    {ι : Type} [Fintype ι] (σ : ℝ) (P : ι → Monomial M.d) (r : ℝ) :
    sourceMonomialMoment M σ P r =
      (1 / σ) ^ (∑ i, (P i).card) * sourceMonomialMoment M 1 P r := by
  unfold sourceMonomialMoment
  calc
    (∫ ω, scaledClusterMonomial M σ P ω ∂(M.cutLaw r)) =
        ∫ ω, (1 / σ) ^ (∑ i, (P i).card) * scaledClusterMonomial M 1 P ω
          ∂(M.cutLaw r) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω => scaledClusterMonomial_homogeneous M σ P ω
    _ = (1 / σ) ^ (∑ i, (P i).card) *
        ∫ ω, scaledClusterMonomial M 1 P ω ∂(M.cutLaw r) := integral_const_mul _ _

/-- Unscaled and scaled normalizers differ by exactly the same factor. -/
theorem sourceUnscaledNormalizer_eq_pow_mul_scaled (M : SourceModelData)
    {ι : Type} [Fintype ι] (P : ι → Monomial M.d) (r : ℝ) :
    sourceUnscaledNormalizer M P r =
      I527.i527Scale M r ^ (∑ i, (P i).card) * sourceScaledMassNormalizer M P r := by
  unfold sourceUnscaledNormalizer sourceScaledMassNormalizer sourceNormalizer sourceScaledPrefactor
  ring

/-- The normalized unscaled ratio is literally the source's scaled
monomial-to-mass ratio whenever `σ(r) ≠ 0`. -/
theorem source_unscaled_ratio_eq_scaled (M : SourceModelData)
    {ι : Type} [Fintype ι] (P : ι → Monomial M.d) (r : ℝ)
    (hσ : I527.i527Scale M r ≠ 0) :
    sourceInductionMoment M P r / sourceUnscaledNormalizer M P r =
      sourceScaledMoment M P r / sourceScaledMassNormalizer M P r := by
  have hpow : I527.i527Scale M r ^ (∑ i, (P i).card) ≠ 0 := pow_ne_zero _ hσ
  have hinv : (1 / I527.i527Scale M r) ^ (∑ i, (P i).card) =
      (I527.i527Scale M r ^ (∑ i, (P i).card))⁻¹ := by
    rw [div_pow, one_pow, one_div]
  rw [sourceInductionMoment, sourceScaledMoment,
    sourceUnscaledNormalizer_eq_pow_mul_scaled]
  change sourceMonomialMoment M 1 P r / _ = sourceMonomialMoment M (I527.i527Scale M r) P r / _
  rw [sourceMonomialMoment_homogeneous M (I527.i527Scale M r) P r, hinv]
  field_simp

/-- Transport the unscaled I.5.44 conclusion to the actual scaled
monomial asymptotic of Theorem I.5.21. -/
theorem source_scaled_monomial_tendsto_of_unscaled (M : SourceModelData)
    {ι : Type} [Fintype ι] (P : ι → Monomial M.d) (A : ℝ)
    (hσ : ∀ᶠ r : ℝ in atTop, I527.i527Scale M r ≠ 0)
    (hlim : Tendsto
      (fun r => sourceInductionMoment M P r / sourceUnscaledNormalizer M P r)
      atTop (𝓝 A)) :
    Tendsto (fun r => sourceScaledMoment M P r / sourceScaledMassNormalizer M P r)
      atTop (𝓝 A) := by
  apply hlim.congr'
  filter_upwards [hσ] with r hr
  exact source_unscaled_ratio_eq_scaled M P r hr

/-- Printed little-`o` form for the scaled monomial and the mass prefactor. -/
theorem source_scaled_monomial_isLittleO_of_tendsto (M : SourceModelData)
    {ι : Type} [Fintype ι] (P : ι → Monomial M.d) (b A : ℝ)
    (D : Analysis.RVPosData (sourceScaledMassNormalizer M P) b)
    (hlim : Tendsto (fun r => sourceScaledMoment M P r / sourceScaledMassNormalizer M P r)
      atTop (𝓝 A)) :
    (fun r => sourceScaledMoment M P r - A * sourceScaledMassNormalizer M P r) =o[atTop]
      sourceScaledMassNormalizer M P := by
  apply isLittleO_of_tendsto_div A
  · filter_upwards [eventually_ge_atTop D.threshold] with r hr
    exact D.pos_above r hr
  · exact hlim

end PercLib.CriticalLRP.I521
